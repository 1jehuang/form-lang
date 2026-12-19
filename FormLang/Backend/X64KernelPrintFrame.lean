import FormLang.Backend.X64KernelPrintReach

/-!
# Pre-attempt validity for the calling frames and the invoked printer

Use absolute word addresses for the caller. BP = SP + depth after the
checked PUSH / MOV / SUB prologue. The saved BP is there, and the return
word supplied at procedure entry is just above it. The frame below BP starts
uninitialized. The printer's five-word stack window ends exactly at SP:
the caller writes its return at SP-8, then kPuts enters at relative SP=32.
No assumption that this window or any local was initialized before use.

The environment must still provide a live, aligned, private supervisor stack,
a return word on procedure entry and stable readable mapped named data. These
are not inferred from instruction selection. Non-frame loads and stores and
unmodeled callees have no validity theorem here.
-/
namespace FormLang.Backend.KernelPrint.Caller

open FormLang.Runtime.Memory (Attempt Region Valid)

/-- Physical backing and the actual stack register after the prologue.
These are conditions on the stack region, not the pointer or a source row. -/
structure Frame (g : Ram.Grant) (b : Body) (sp : Nat) : Prop where
  live : g.stack.live = true
  token : g.spToken = g.stack.token
  read : g.stack.readable = true
  write : g.stack.writable = true
  floor : 0x12d000 ≤ g.stack.base
  below : g.stack.base+40 ≤ sp
  above : sp+b.depth+16 ≤ g.stack.base+g.stack.size
  ceiling : g.stack.base+g.stack.size ≤ stackTop
  aligned : sp % 8 = 0

variable {g : Ram.Grant} {b : Body} {sp pc : Nat} {image : ByteArray} {rows : List Site.Row}
  {s : Live} {h : Trace} {i : Insn} {e : Attempt} {m : Memory} {r : Site.Row}

theorem Frame.top (f : Frame g b sp) : sp+b.depth ≤ stackTop :=
  Nat.le_trans (Nat.le_add_right _ 16) (Nat.le_trans f.above f.ceiling)

/-- The header saved BP, and the entry ABI supplied the return word. A local
is present only if the current state supplies a value in its own slot. -/
def present (b : Body) (sp : Nat) (s : Live) (p : Nat) : Prop :=
  p = sp+b.depth ∨ p = sp+b.depth+8 ∨
    ∃ k v, Slot b k ∧ s.localWord k = some v ∧ p = sp+b.depth-k

def word (g : Ram.Grant) (ready : Nat → Prop) (p : Nat) (op : Runtime.Memory.Op) : Attempt :=
  let frame := {g.stack with initialized := fun a => ∃ start, ready start ∧ start ≤ a ∧ a < start+8}
  ⟨frame,g.spToken,p,8,8,op⟩

/-- Select the stack events *before* asking for successful execution. The
terminal block performs LEAVE and then RET. Neither changes memory. -/
def accesses (g : Ram.Grant) (b : Body) (sp : Nat) (s : Live) : Action → List Attempt
  | .load _ k => [word g (present b sp s) (sp+b.depth-k) .read]
  | .save _ k => [word g (present b sp s) (sp+b.depth-k) .write]
  | .call _ => [word g (present b sp s) (sp-8) .write]
  | .finish => [word g (present b sp s) (sp+b.depth) .read,
      word g (present b sp s) (sp+b.depth+8) .read]
  | .lea _ | .clobber _ | .branch _ | .jump _ | .store _ => []

def StackAttempt (image : ByteArray) (g : Ram.Grant) (b : Body) (sp : Nat) (e : Attempt) : Prop :=
  ∃ pc s h i, Reach image b sp pc s h ∧ decode image pc = some i ∧ e ∈ accesses g b sp s i.act

private theorem Frame.limit (f : Frame g b sp) : g.stack.base + g.stack.size ≤ 2^64 :=
  Nat.le_trans f.ceiling (by decide)

private theorem Frame.readOK (f : Frame g b sp) {ready p} (aligned : p % 8 = 0)
    (lo : sp ≤ p) (hi : p+8 ≤ sp+b.depth+16) (known : ready p) :
    Valid (2^64) (word g ready p .read) := by
  have below := f.below
  refine ⟨f.live,f.token,f.limit,Nat.zero_lt_succ _,Nat.zero_lt_succ _,aligned,
    show g.stack.base ≤ p by omega,Nat.le_trans hi f.above,f.read,?_⟩
  intro j lt
  exact ⟨p,known,Nat.le_add_right _ _,Nat.add_lt_add_left lt _⟩

private theorem Frame.writeOK (f : Frame g b sp) {ready p} (aligned : p % 8 = 0)
    (lo : sp-8 ≤ p) (hi : p+8 ≤ sp+b.depth+16) :
    Valid (2^64) (word g ready p .write) := by
  have below := f.below
  exact ⟨f.live,f.token,f.limit,Nat.zero_lt_succ _,Nat.zero_lt_succ _,aligned,
    show g.stack.base ≤ p by omega,Nat.le_trans hi f.above,f.write⟩

private theorem depth_aligned (body : b ∈ bodies) : b.depth % 8 = 0 := by
  simp only [bodies,List.mem_cons,List.not_mem_nil,or_false] at body
  rcases body with rfl | rfl | rfl | rfl <;> decide

private theorem Frame.bp (f : Frame g b sp) (body : b ∈ bodies) : (sp+b.depth) % 8 = 0 := by
  simp [Nat.add_mod,f.aligned,depth_aligned body]

private theorem sub_aligned {x k : Nat} (hx : x % 8 = 0) (hk : k % 8 = 0) :
    (x-k) % 8 = 0 :=
  Nat.mod_eq_zero_of_dvd (Nat.dvd_sub (Nat.dvd_of_mod_eq_zero hx) (Nat.dvd_of_mod_eq_zero hk))

private theorem slot_range {k} (slot : Slot b k) (sp : Nat) :
    sp ≤ sp+b.depth-k ∧ sp+b.depth-k+8 ≤ sp+b.depth+16 := by
  obtain ⟨_,hi,_⟩ := slot
  exact ⟨Nat.le_sub_of_add_le (Nat.add_le_add_left hi _),
    Nat.le_trans (Nat.add_le_add_right (Nat.sub_le _ _) _) (Nat.add_le_add_left (by decide) _)⟩

/-- Pre-PUSH: only the outer return is present. The write itself does not
require any initialization at the saved BP address. MOV and SUB are pure. -/
theorem header_write (body : b ∈ bodies) (f : Frame g b sp) :
    Valid (2^64) (word g (fun p => p = sp+b.depth+8) (sp+b.depth) .write) :=
  f.writeOK (f.bp body) (by omega) (by omega)

theorem return_write (f : Frame g b sp) (s : Live) :
    Valid (2^64) (word g (present b sp s) (sp-8) .write) := by
  exact f.writeOK (sub_aligned f.aligned (by decide)) (Nat.le_refl _) (by omega)

/-- Includes the return-address write of *every* direct call. Applies even
when the prefix ends immediately before the selected access. -/
theorem every_stack_attempt (ok : check image rows = true) (body : b ∈ bodies)
    (f : Frame g b sp) (attempt : StackAttempt image g b sp e) : Valid (2^64) e := by
  obtain ⟨pc,state,hist,ins,reach,fetch,access⟩ := attempt
  obtain ⟨_,cert⟩ := verified_body ok body
  have aligned := f.bp body
  cases op : ins.act <;> simp only [op,accesses,List.mem_cons,List.not_mem_nil,or_false] at access
  case load dst k =>
    obtain ⟨slot,v,value⟩ := cert.ready f.top reach fetch op
    obtain ⟨lo,hi⟩ := slot_range slot sp
    subst e
    exact f.readOK (sub_aligned aligned slot.2.2) lo hi (Or.inr (Or.inr ⟨k,v,slot,value,rfl⟩))
  case save src k =>
    obtain ⟨pcs,graph⟩ := cert.graph
    have valid := (graph.instruction (reach.inside graph) fetch).1
    rw [op] at valid
    have slot : Slot b k := of_decide_eq_true valid
    obtain ⟨lo,hi⟩ := slot_range slot sp
    subst e
    exact f.writeOK (sub_aligned aligned slot.2.2) (Nat.le_trans (Nat.sub_le _ _) lo) hi
  case call => subst e; exact return_write f state
  case finish =>
    rcases access with rfl | rfl
    · exact f.readOK aligned (Nat.le_add_right _ _) (Nat.add_le_add_left (by decide) _)
        (Or.inl rfl)
    · exact f.readOK (by simp [aligned])
        (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)) (Nat.le_refl _)
        (Or.inr (Or.inl rfl))
  all_goals contradiction

/-- A single grant for the whole named part of the linked read-only segment.
In particular there is no assumption indexed by a use, LEA or argument. -/
structure Named (g : Ram.Grant) (image : ByteArray) (m : Memory) : Prop where
  live : g.input.live = true
  token : g.diToken = g.input.token
  read : g.input.readable = true
  start : g.input.base ≤ Site.ro
  stop : Site.roEnd ≤ g.input.base+g.input.size
  separate : g.input.base+g.input.size ≤ g.stack.base
  distinct : g.input.token ≠ g.stack.token
  maps : ∀ a, Site.ro ≤ a → a < Site.roEnd → m a = Site.data image a
  initialized : ∀ a, Site.ro ≤ a → a < Site.roEnd → (∃ v, m a = some v) → g.input.initialized a

/-- Restrict the same live stack token to the five words immediately below
SP. The window cannot alias a local variable, saved BP or outer return. -/
def window (g : Ram.Grant) (sp : Nat) : Ram.Grant :=
  {g with stack := {g.stack with base := sp-40, size := 40}}

theorem Frame.window_end (f : Frame g b sp) :
    (window g sp).stack.base + 40 = sp ∧ (window g sp).stack.base + 32 = sp-8 := by
  change sp-40 + 40 = sp ∧ sp-40 + 32 = sp-8
  have room := f.below
  omega

theorem Frame.specialize (f : Frame g b sp) (data : Named g image m)
    (site : Site.accepts image r = true) : Ram.Owns (window g sp) m r.ptr r.bytes.length := by
  simp only [Site.accepts,Bool.and_eq_true,decide_eq_true_eq] at site
  obtain ⟨lo,hi,_⟩ := site.1.2
  have limit := f.limit
  have start : g.stack.base ≤ sp-40 := Nat.le_sub_of_add_le f.below
  have bound : sp ≤ g.stack.base + g.stack.size := Nat.le_trans
    (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)) f.above
  refine ⟨data.live,data.token,data.read,
    Nat.le_trans data.separate (Nat.le_trans (Nat.le_add_right _ _) limit),
    Nat.le_trans data.start lo,Nat.lt_of_lt_of_le hi data.stop,?_,
    f.live,f.token,f.read,f.write,?_,Nat.le_refl _,sub_aligned f.aligned (by decide),
    data.distinct,Or.inl (Nat.le_trans data.separate start)⟩
  · intro addr start stop ok
    exact data.initialized addr (Nat.le_trans lo start) (Nat.lt_of_le_of_lt stop hi) ok
  · change (window g sp).stack.base + 40 ≤ 2^64
    rw [f.window_end.1]
    exact Nat.le_trans bound limit

/-- Construct the print state from the actual reached registers and decoded
return, not from a row. As in fileRun, PC and return are RX-relative. -/
def invoked (s : Live) (bp back cx : Nat) (zf : Bool) : State :=
  ⟨puts,32,bp,s.ax,cx,s.di,zf,back,none,none,none,none,[],[]⟩

/-- The CALL itself writes a valid return. Once inside kPuts obtain the
linked functional contract, exact modeled cost, input-probe lower bound,
and every pre-attempt RAM obligation for both print routines. -/
theorem installed_safe (ok : check image rows = true) (body : b ∈ bodies)
    (f : Frame g b sp) (data : Named g image m)
    (reach : Reach image b sp pc s h) (fetch : decode image pc = some i)
    (call : i.act = .call puts) (cx : Nat) (zf : Bool) :
    let start := invoked s (sp+b.depth) (pc+i.width) cx zf
    Valid (2^64) (word g (present b sp s) (sp-8) .write) ∧
    (window g sp).stack.base + start.sp = sp-8 ∧
    ∃ r ∈ rows, Delivered b pc s h r ∧ r.bytes.length+1 ≤ 43 ∧
      Contract image m start r.bytes ∧
      ∀ e, Ram.Attempted image (window g sp) m start (23*r.bytes.length+14) e → Valid (2^64) e := by
  intro start
  obtain ⟨width,r,mem,site,actual⟩ := every_call ok body f.top reach fetch call
  have len := (Site.checked site m data.maps start).2.1
  have print := Ram.installed_safe site data.maps (f.specialize data site) start
  have entry : Ram.entry start r = start := by
    have back : pc+i.width = r.usePC+9 := by rw [actual.call,width]
    simp only [Ram.entry,start,invoked,actual.value,back]
  rw [entry] at print
  exact ⟨return_write f s,f.window_end.2,r,mem,actual,len,print⟩

/-- There is a real continuation boundary. The post-call projection can
resume there with precisely the volatile results of the nested file run.
Other registers and output are observed in the nested state, not guessed. -/
theorem resume (ok : check image rows = true) (body : b ∈ bodies)
    (f : Frame g b sp) (data : Named g image m)
    (reach : Reach image b sp pc s h) (fetch : decode image pc = some i)
    (call : i.act = .call puts) (cx : Nat) (zf : Bool) :
    ∃ r ∈ rows, Delivered b pc s h r ∧ ∃ t,
      fileRun image m (23*r.bytes.length+14) (invoked s (sp+b.depth) (pc+i.width) cx zf) = some t ∧
      t.pc = pc+i.width ∧ Boundary image b t.pc ∧
      (window g sp).stack.base+t.sp = sp ∧ t.bp = sp+b.depth ∧ t.ax = 0 ∧
      t.port.reverse = r.bytes.flatMap packet ∧ t.reads.length = r.bytes.length+1 ∧
      (∀ rival : Rival s.di, t.reads.length ≤ (rival.reads m).length) ∧
      Reach image b sp t.pc {s with ax := t.ax, di := t.di} ((pc,.call puts)::h) := by
  obtain ⟨_,_,r,mem,delivered,_,contract,_⟩ := installed_safe ok body f data reach fetch call cx zf
  obtain ⟨t,run,back,stack,bp,ax,port,count,best⟩ := contract.1
  change t.pc = pc+i.width at back
  have edge : t.pc ∈ i.edges pc := by simp [Insn.edges,call,back]
  have next := reach.next ⟨t.ax,t.di,fun _ => 0⟩ fetch edge
  rw [call,Live.step] at next
  obtain ⟨_,cert⟩ := verified_body ok body
  obtain ⟨_,graph⟩ := cert.graph
  exact ⟨r,mem,delivered,t,run,back,(graph.boundary (next.inside graph)).1,
    by rw [stack]; exact f.window_end.1,bp,ax,port,count,best,next⟩

/-- Slot identity is enough for disjointness: the actual eight-byte spans
cannot partially overlap. Mathematical subtraction cannot clamp here. -/
theorem slots_disjoint {j k} (x : Slot b j) (y : Slot b k) (ne : j ≠ k) (sp : Nat) :
    sp+b.depth-j+8 ≤ sp+b.depth-k ∨ sp+b.depth-k+8 ≤ sp+b.depth-j := by
  unfold Slot at x y
  omega

/-- A concrete, common model grant, not authority for a live machine. No
choice of stack or mapping depends on the selected pointer or source row. -/
def supervisor (image : ByteArray) : Ram.Grant :=
  ⟨⟨1, Site.ro, 869, true, true, false, false,
      fun a => ∃ byte, Site.data image a = some byte⟩,
    ⟨2, 0x12d000, 262144, true, true, true, false, fun _ => False⟩, 1, 2⟩

theorem named (image : ByteArray) : Named (supervisor image) image (Site.data image) :=
  ⟨rfl,rfl,rfl,Nat.le_refl _,Nat.le_refl _,
   show Site.ro+869 ≤ 0x12d000 by decide,show (1:Nat) ≠ 2 by decide,
   fun _ _ _ => rfl,fun _ _ _ init => init⟩

theorem hasFrame (image : ByteArray) (body : b ∈ bodies) :
    Frame (supervisor image) b 0x16cf00 := by
  have size : b.depth ≤ 176 := by
    simp only [bodies,List.mem_cons,List.not_mem_nil,or_false] at body
    rcases body with rfl | rfl | rfl | rfl <;> decide
  have fits := Nat.add_le_add_right (Nat.add_le_add_left size 0x16cf00) 16
  exact ⟨rfl,rfl,rfl,rfl,Nat.le_refl _,show 0x12d000+40 ≤ (0x16cf00:Nat) by decide,
    Nat.le_trans fits (show 0x16cf00+176+16 ≤ (0x12d000+262144:Nat) by decide),
    show 0x12d000+262144 ≤ stackTop by decide,by decide⟩

/-- Every row has a realized model execution with a safe print invocation.
This witnesses consistency of the stack and data hypotheses and checks the
row itself, not an arbitrary other row at the same use. -/
theorem row_safe (ok : check image rows = true) (row : r ∈ rows) :
    ∃ b ∈ bodies, ∃ pc s h, Reach image b 0x16cf00 pc s h ∧
      decode image pc = some ⟨5,.call puts⟩ ∧ Delivered b pc s h r ∧
      let start := invoked s (0x16cf00+b.depth) (pc+5) 0 false
      Contract image (Site.data image) start r.bytes ∧
      ∀ e, Ram.Attempted image (window (supervisor image) 0x16cf00) (Site.data image)
        start (23*r.bytes.length+14) e → Valid (2^64) e := by
  obtain ⟨b,body,run⟩ := every_row ok row
  have frame := hasFrame image body
  obtain ⟨pc,s,h,reach,fetch,actual⟩ := run _ frame.top
  refine ⟨b,body,pc,s,h,reach,fetch,actual,?_⟩
  intro start
  have checked := (checked_row ok row).1
  have data := named image
  have print := Ram.installed_safe checked data.maps (frame.specialize data checked) start
  have same : Ram.entry start r = start := by
    have back : pc+5 = r.usePC+9 := by rw [actual.call]
    simp only [Ram.entry,start,invoked,actual.value,back]
  rw [same] at print
  exact print

end FormLang.Backend.KernelPrint.Caller
