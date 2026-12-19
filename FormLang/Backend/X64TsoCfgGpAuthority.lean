import FormLang.Backend.X64TsoCfgGpAuthoritySource
import FormLang.RuntimeMemory

/-!
Data RAM authority for allocated GP byte prefixes. A decoded MOV and a
nonempty FIFO each select a possible attempt BEFORE choosing a step. The
one grant is supplied by the caller and must stay valid through all foreign
updates and delayed publications. The model does not install mappings, issue
tokens, establish physical coherence or validate instruction fetches.
-/
namespace FormLang.Backend.X64.TsoCfg.Gp.Alloc.Authority
open Isa Sys.Tso Control.Fence Fenced
open TsoRefine (va)
open Runtime.Memory (Region Attempt Valid)

/-- The token carried via GP is independent of the allocation's current token. -/
structure Grant where
  region : Region
  gpToken : Nat

/-- One stable allocation covers the requested word windows. Initialization
is a conservative lower bound: stores need no old bytes, and the proof never
uses a store or a foreign update to manufacture read authority. -/
def Owns (q : Grant) (g : Nat) (w : Window) : Prop :=
  q.region.live = true ∧ q.gpToken = q.region.token ∧
  q.region.base + q.region.size ≤ W64 ∧ q.region.base ≤ g ∧
  g + 8 * w.reads ≤ q.region.base + q.region.size ∧
  g + 8 * w.writes ≤ q.region.base + q.region.size ∧
  (0 < w.reads → q.region.readable = true) ∧ (0 < w.writes → q.region.writable = true) ∧
  ∀ i < 8 * w.reads, q.region.initialized (g + i)

/-- Executable when the caller supplies decidable byte initialization. This
checks the metadata, not the correspondence of the grant to real hardware. -/
def checkGrant (q : Grant) (g : Nat) (w : Window) [DecidablePred q.region.initialized] : Bool :=
  @decide (Owns q g w) (by unfold Owns; infer_instance)

theorem checkGrant_iff {q g w} [DecidablePred q.region.initialized] :
    checkGrant q g w = true ↔ Owns q g w := by
  unfold checkGrant Owns
  exact decide_eq_true_iff

theorem Owns.fits {q g w} (h : Owns q g w) : w.Fits g := by
  obtain ⟨_,_,limit,_,reads,writes,_⟩ := h
  intro write
  cases write
  · exact Nat.le_trans reads limit
  · exact Nat.le_trans writes limit

/-- Width and natural alignment of the admitted 64-bit MOVs and publications. -/
def word (q : Grant) (write : Bool) (p : Nat) : Attempt :=
  ⟨q.region,q.gpToken,p,8,8,if write then .write else .read⟩

theorem valid_word_iff {q write p} : Valid W64 (word q write p) ↔
    q.region.live = true ∧ q.gpToken = q.region.token ∧
    q.region.base + q.region.size ≤ W64 ∧ p % 8 = 0 ∧
    q.region.base ≤ p ∧ p + 8 ≤ q.region.base + q.region.size ∧
    (if write then q.region.writable = true else
      q.region.readable = true ∧ ∀ i < 8, q.region.initialized (p + i)) := by
  cases write <;> simp [word, Valid]

theorem Owns.valid {q g w p write a} (h : Owns q g w) (aligned : p % 8 = 0)
    (address : p = va g a) (bound : a < w.count write) : Valid W64 (word q write p) := by
  obtain ⟨live,via,limit,base,reads,writes,readable,writable,ready⟩ := h
  subst p
  apply valid_word_iff.mpr
  refine ⟨live,via,limit,aligned,Nat.le_trans base (Nat.le_add_right _ _),?_,?_⟩
  · cases write <;> simp [Window.count] at bound <;> unfold va <;> omega
  · cases write with
    | true => exact writable (Nat.lt_of_le_of_lt (Nat.zero_le a) bound)
    | false =>
      change a < w.reads at bound
      refine ⟨readable (by omega),fun i hi => ?_⟩
      unfold va; rw [Nat.add_assoc]
      exact ready _ (by omega)

/-- Inspect only bytes at the current byte PC and the actual address register.
No permission, success, retirement or next-state test occurs here. The admitted
subset has no other data instructions (`Alloc.Sample.decoded`). -/
def decoded (q : Grant) (bytes : List UInt8) (u : ByteCpu) : Option Attempt :=
  match Fenced.read bytes u.pc with
  | some (.ld _ a,_) => some (word q false (u.regs a))
  | some (.st a _,_) => some (word q true (u.regs a))
  | _ => none

theorem decoded_iff {q bytes u e} : decoded q bytes u = some e ↔
    ∃ write a r n, Fenced.read bytes u.pc = some (mov write a r,n) ∧
      e = word q write (u.regs a) := by
  constructor
  · unfold decoded; split
    · rename_i hit; intro eq; exact ⟨false,_,_,_,hit,(Option.some.inj eq).symm⟩
    · rename_i hit; intro eq; exact ⟨true,_,_,_,hit,(Option.some.inj eq).symm⟩
    · intro eq; contradiction
  · rintro ⟨write,a,r,n,hit,rfl⟩
    unfold decoded; rw [hit]; cases write <;> rfl

/-- Publication is selected from the stored address, not the current scratch
or a new decode. It is possible even at the end of the byte image. -/
def publication (q : Grant) (u : ByteCpu) : Option Attempt :=
  u.buf.head?.map fun e => word q true e.1

def Attempted (q : Grant) (bytes : Nat → List UInt8) (y : ByteMachine) (e : Attempt) : Prop :=
  ∃ j, ∃ hj : j < y.cpus.length,
    decoded q (bytes j) y.cpus[j] = some e ∨ publication q y.cpus[j] = some e

/-- A matching store site and payload in the strictly earlier source prefix,
plus current write authority, for each pending entry, not just the head. -/
def Pending (g : Nat) (q : Grant) (earlier : List Control.Machine) (p v : Nat) : Prop :=
  Stored g earlier p v ∧ Valid W64 (word q true p)

/-- One witness for all CPUs, all candidate attempts and all prefix indices. -/
structure History (g : Nat) (q : Grant) (s : Control.Machine) (bytes : Nat → List UInt8)
    (ss : List Control.Machine) (ys : List ByteMachine) : Prop where
  source : Prefix.Trace SourceStep s ss
  samples : Prefix.Aligned (Sample g bytes) ss ys
  cells : ∀ k y, ys[k]? = some y → Cells (Pending g q (ss.take k)) y
  attempts : ∀ y ∈ ys, ∀ e, Attempted q bytes y e → Valid W64 e

private theorem pending_cells {q g w ss y} (owns : Owns q g w)
    (bounds : ∀ d ∈ ss, ∀ t ∈ d.cpus, InBounds w t) (cells : Cells (Stored g ss) y) :
    Cells (Pending g q ss) y := by
  refine ⟨cells.1,fun u hu => ⟨(cells.2 u hu).1,fun p v queued => ?_⟩⟩
  obtain ⟨span,small,stored⟩ := (cells.2 u hu).2 p v queued
  refine ⟨span,small,stored,?_⟩
  obtain ⟨d,hd,t,ht,b,c,site,addr,_⟩ := stored
  exact owns.valid span.aligned addr (bounds d hd t ht true b c site)

/-- Uniform pre-attempt validity on every finite byte trace, even a prefix
ending at the attempted MOV or before a flush that is never scheduled. -/
theorem certified {q g w s m bytes ys} (images : Images s bytes) (entry : Entry g s m)
    (safe : Safe g s) (confined : Confined w s) (owns : Owns q g w)
    (run : Prefix.Trace (ByteStep bytes)
      (project (compileMachine g (transform (Homes.allocate s)) m)) ys) :
    ∃ ss, History g q s bytes ss ys := by
  obtain ⟨ss,path,pairs,queued⟩ := Alloc.certified images entry safe run
  have bounds := confined ss path
  have cells : ∀ k y, ys[k]? = some y → Cells (Pending g q (ss.take k)) y :=
    fun k y seen => pending_cells owns (fun d hd => bounds d (List.mem_of_mem_take hd))
      (queued k y seen)
  refine ⟨ss,path,pairs,cells,?_⟩
  rintro y hy e ⟨j,hj,fetch | flush⟩
  · obtain ⟨write,a,r,n,hit,rfl⟩ := decoded_iff.mp fetch
    obtain ⟨d,hd,sample⟩ := pairs.right_mem y hy
    have hs : j < d.cpus.length := sample.observations.2.1.symm ▸ hj
    obtain ⟨b,c,origin⟩ := sample.address j hs hj hit
    exact owns.valid origin.span.aligned origin.effective
      (bounds d hd _ (List.getElem_mem hs) write b c origin.source)
  · obtain ⟨k,seen⟩ := List.mem_iff_getElem?.mp hy
    obtain ⟨⟨p,v⟩,head,rfl⟩ := Option.map_eq_some_iff.mp flush
    exact ((cells k y seen).2 _ (List.getElem_mem hj) |>.2 p v
      (List.mem_of_mem_head? head)).2.2.2

/-- Fully checked source specialization. Numeric safety is discharged, not
removed. Byte image admission and the machine entry remain separate obligations. -/
theorem checked {q g w cap s m bytes ys} (images : Images s bytes) (entry : Entry g s m)
    (ok : check w cap s) (owns : Owns q g w) (run : Prefix.Trace (ByteStep bytes)
      (project (compileMachine g (transform (Homes.allocate s)) m)) ys) :
    ∃ ss, History g q s bytes ss ys := by
  obtain ⟨safe,confined⟩ := check_sound entry owns.fits ok
  exact certified images entry safe confined owns run

/-- Direct interface for decidable grants. Both checks run on the source and
entry grant, not on the outcome of the instruction or publication under test. -/
theorem every_attempt {q g w cap s m bytes ys y e} [DecidablePred q.region.initialized]
    (images : Images s bytes) (entry : Entry g s m) (ok : check w cap s)
    (grant : checkGrant q g w) (run : Prefix.Trace (ByteStep bytes)
      (project (compileMachine g (transform (Homes.allocate s)) m)) ys)
    (seen : y ∈ ys) (event : Attempted q bytes y e) : Valid W64 e := by
  obtain ⟨_,h⟩ := checked images entry ok (checkGrant_iff.mp grant) run
  exact h.attempts y seen e event

/-- No successful flush premise. The FIFO head already has provenance and
write authority. Publishing it is one atomic word step with an exact byte frame. -/
theorem History.flush {q g s bytes ss ys k y j p v b} (h : History g q s bytes ss ys)
    (seen : ys[k]? = some y) (hj : j < y.cpus.length) (head : y.cpus[j].buf = (p,v)::b) :
    Stored g (ss.take k) p v ∧ Valid W64 (word q true p) ∧
    ByteLocal (bytes j) y.cpus[j] y.mem {y.cpus[j] with buf := b} (upd y.mem p v) ∧
    byteView (upd y.mem p v) = writeWord (byteView y.mem) p v ∧
    loadWord (byteView (upd y.mem p v)) p = v := by
  obtain ⟨span,small,stored,valid⟩ := ((h.cells k y seen).2 _ (List.getElem_mem hj)).2 p v
    (by rw [head]; exact .head _)
  refine ⟨stored,valid,.flush head,write_word _ _ span.aligned,?_⟩
  rw [load_word span.aligned (by simpa [upd] using small)]; simp [upd]

/-- A matching *transition*, not just a matching static store site. The same
CPU decoded the MOV and appended the source word without changing memory. -/
def Enqueue (g : Nat) (bytes : Nat → List UInt8) (j p v : Nat)
    (d : Control.Machine) (x y : ByteMachine) : Prop :=
  ∃ (hs : j < d.cpus.length) (hx : j < x.cpus.length) (a r n b c : Nat),
    Fenced.read (bytes j) x.cpus[j].pc = some (.st a r,n) ∧
    Origin g (bytes j) d.cpus[j] x.cpus[j] true a r n b c ∧
    p = va g (d.cpus[j].regs b) ∧ v = d.cpus[j].regs c ∧
    ∃ u, Issue (bytes j) x.cpus[j] x.mem u ∧
      u = {x.cpus[j] with pc := x.cpus[j].pc+n,buf := x.cpus[j].buf ++ [(p,v)]} ∧
      y = ⟨x.cpus.set j u,x.mem⟩

theorem Enqueue.attempted {g bytes j p v d x y} (h : Enqueue g bytes j p v d x y)
    (q : Grant) : Attempted q bytes x (word q true p) := by
  obtain ⟨_,hx,a,r,n,_,_,hit,origin,address,_⟩ := h
  exact ⟨j,hx,.inl (decoded_iff.mpr ⟨true,a,r,n,hit,by rw [origin.effective,address]⟩)⟩

private def Queued (cpus : List ByteCpu) (j p v : Nat) : Prop :=
  ∃ hj : j < cpus.length, (p,v) ∈ cpus[j].buf

private theorem local_queue {bytes u m t z p v} (act : ByteLocal bytes u m t z)
    (post : (p,v) ∈ t.buf) : (p,v) ∈ u.buf ∨
      ∃ a r n, Fenced.read bytes u.pc = some (.st a r,n) ∧ z = m ∧ Issue bytes u m t ∧
        (p,v) = (u.regs a,u.regs r % W64) := by
  rcases u with ⟨pc,regs,buf,zf⟩
  cases act with
  | flush head => left; rw [head]; exact .tail _ post
  | issue issue =>
    cases issue with
    | data hit data =>
      cases data with
      | store =>
        rcases List.mem_append.mp post with old | last
        · exact .inl old
        · exact .inr ⟨_,_,_,hit,rfl,.data hit .store,List.mem_singleton.mp last⟩
      | _ => exact .inl post
    | _ => exact .inl post

private theorem earlier {g bytes d x y j p v} (h : Sample g bytes d x)
    (step : ByteStep bytes x y) (post : Queued y.cpus j p v) :
    Queued x.cpus j p v ∨ Enqueue g bytes j p v d x y := by
  rcases step with ⟨i,hi,u,z,act,rfl⟩ | ⟨same,_⟩
  · obtain ⟨hy,post⟩ := post
    have hj : j < x.cpus.length := by simpa using hy
    by_cases eq : i = j
    · subst i
      rw [List.getElem_set_self] at post
      rcases local_queue act post with old | ⟨a,r,n,hit,rfl,issue,eq⟩
      · exact .inl ⟨hj,old⟩
      have hs : j < d.cpus.length := h.observations.2.1.symm ▸ hj
      obtain ⟨b,c,origin,small,retire⟩ := h.store j hs hj hit
      rw [origin.effective,origin.data,Nat.mod_eq_of_lt small] at eq
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      exact .inr ⟨hs,hj,a,r,n,b,c,hit,origin,rfl,rfl,u,issue,(retire u).mp issue,rfl⟩
    · rw [List.getElem_set_ne eq] at post
      exact .inl ⟨hj,post⟩
  · rw [same] at post; exact .inl post

private theorem prior {g bytes x ys ss k y j p v} (run : Prefix.Trace (ByteStep bytes) x ys)
    (pairs : Prefix.Aligned (Sample g bytes) ss ys) (seen : ys[k]? = some y)
    (queued : Queued y.cpus j p v) : Queued x.cpus j p v ∨
    ∃ i < k, ∃ d a b, ss[i]? = some d ∧ ys[i]? = some a ∧ ys[i+1]? = some b ∧
      Enqueue g bytes j p v d a b := by
  induction run generalizing ss k with
  | stop => cases k <;> cases seen; exact .inl queued
  | @next a b bs act tail ih =>
    cases pairs with
    | @cons d _ ds _ h pairs =>
      cases k with
      | zero => cases seen; exact .inl queued
      | succ k =>
        rcases ih pairs seen with old | ⟨i,lt,s,x,z,hs,hx,hz,store⟩
        · rcases earlier h act old with first | appended
          · exact .inl first
          · exact .inr ⟨0,Nat.zero_lt_succ _,d,a,b,rfl,rfl,by cases tail <;> rfl,appended⟩
        · exact .inr ⟨i+1,Nat.succ_lt_succ lt,s,x,z,hs,hx,hz,store⟩

/-- Every pending entry has a prior same-CPU decoded enqueue on this exact
history, even before the head flushes. Equal payloads need not be unique. -/
theorem History.enqueued {q g s bytes ss ys start k y j p v} (h : History g q s bytes ss ys)
    (run : Prefix.Trace (ByteStep bytes) start ys) (seen : ys[k]? = some y)
    (hj : j < y.cpus.length) (queued : (p,v) ∈ y.cpus[j].buf) :
    ∃ i < k, ∃ d a b, ss[i]? = some d ∧ ys[i]? = some a ∧ ys[i+1]? = some b ∧
      Enqueue g bytes j p v d a b := by
  rcases prior run h.samples seen ⟨hj,queued⟩ with ⟨h0,old⟩ | found
  · have first : ys[0]? = some start := by cases run <;> rfl
    have cell := ((h.cells 0 start first).2 _ (List.getElem_mem h0)).2 p v old
    obtain ⟨_,empty,_⟩ := cell.2.2.1
    cases empty
  · exact found

end FormLang.Backend.X64.TsoCfg.Gp.Alloc.Authority
