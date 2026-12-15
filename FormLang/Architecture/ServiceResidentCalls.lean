import FormLang.Architecture.ServiceResidentPagesLoad
import FormLang.Architecture.ServicePilotRecurring

/-! One resident ELF load and repeated uninterrupted normal calls. Only the
one-time choice of vector 129, staging the payload and supplying CALL live-ins
(including its return slot) are trusted ingress writes. The next call uses the
actual raw return, including the A/D-updated table slots. `Execution` uses
checked ELF slices and a stable TSS projection, not a reload of the machine.

As in `ServicePilotNormal`, assume successful supervisor accesses, cold entry
translations, the specified fills, stable descriptors, successful INT delivery
and no interleaving. The return address is a projected target, not execution of
the controller there. Erasure covers the guest arena, saved frame and job token,
not the later supervisor staging wipe. This is neither continuous execution nor a
proof of controller, scheduler, transport or timing behavior. -/
namespace FormLang.Architecture.ServiceResidentCalls
open Backend.X64 Sys.KService Sys.KInvoke
open BootPair (token)
open BootByteWalk (Bytes readLE word)
open Sys.X86Trap (St)
open ServicePilotLoadedRequest (place placed)
open ServicePilotLoadedRun (loadedSt load)
open ServicePilotFrameMachine (Source)
open ServicePilotNormal (Execution guest)
open ServicePilotRetirement (Checks callee Endpoint Completed)
open ServicePilotRecurring (Cleared counter)
open ServicePilotRestoreRaw (raw off)
open Guest.Low.Wrapper (response)

/-- The stack may vary by call. The device, arena and continuation do not. -/
structure Setup where
  sp : Nat
  lo : 0x117020 + 112 ≤ sp
  hi : sp + 8 ≤ 0x11b020
  align : sp % 16 = 8
  scratch : St
  gf : Nat → Nat

abbrev Schedule := Nat → Setup

/-- A concrete legal stack choice, without restricting callers to it. -/
def fixed (scratch : St) (gf : Nat → Nat) : Schedule := fun _ =>
  ⟨0x11b018,by decide,by decide,by decide,scratch,gf⟩

private theorem device : ServicePilotFrame.DeviceAt 0x11b6a0 :=
  ⟨by decide, by decide, by decide⟩

def initial (b : ByteArray) (ram : Bytes) (x : XSt) := (loadedSt b x ram).setM 0x117000 129

/-- `place` takes a base 608 bytes before the physical payload, not the
resident C device symbol. 0x11b6a0 + 608 = 0x11b800 + 256 = 0x11b900.
RDI is input, RSI the word pointer, RDX and RCX the common length. -/
abbrev input (x : XSt) (q : Request) (s : Setup) := place x q 0x11b6a0 s.sp 0x11e713

def expected (q : Request) := (engine q.input q.code).elim .invalid Response.result

/-- Preserve even the caller's original device words outside the staging
window, guest text and every supervisor word at and above 6 MiB. -/
structure Live (b : ByteArray) (ram : Bytes) (x : XSt) : Prop where
  source : Source b x
  peer : x.m.mem (token false + 16) = token true
  vector : x.m.mem 0x117000 = 129
  fit : counter x < W64
  intact : ∀ a, 0x11b020 ≤ a → (a < 0x11b900 ∨ 0x11c100 ≤ a) → x.m.mem a = word (load b ram) a

variable {b : ByteArray} {ram : Bytes} {x y z out : XSt} {s : Setup} {q : Request} {n m : Nat}

private theorem readBound (mem : Bytes) (a k : Nat) : readLE mem a k < 256^k := by
  induction k generalizing a with
  | zero => simp [readLE]
  | succ k ih =>
    rw [readLE,Nat.pow_succ]
    have := ih (a+1)
    have := (mem a).toNat_lt
    omega

theorem boot (pages : ServiceResidentPages.check b) (ram : Bytes) (x : XSt) :
    Live b ram (initial b ram x) := by
  have keep (a : Nat) (ha : a ≠ 0x117000) :
      (initial b ram x).m.mem a = (loadedSt b x ram).m.mem a := ite_eq_right ha
  refine ⟨(ServiceResidentPages.source pages x ram).transport ?_ (keep _ (by decide)),
    ?_, rfl, readBound (load b ram) 0x117018 8, fun a ha _ => keep a (by omega)⟩
  · intro a cell
    have := ServicePilotTableRun.cell_range cell
    exact keep a (by omega)
  · exact (keep _ (by decide)).trans (ServiceResidentPages.peer_word pages x ram)

theorem stage (h : Live b ram x) (s : Setup) (small : q.code.length ≤ 256) :
    ServicePilotNormal.Input b q (input x q s) := by
  have p := placed x q _ _ 0x11e713 device small s.hi
  have lo := s.lo
  have tk : token false = 0x109000 := rfl
  refine ⟨h.source.transport ?_ (p.below _ (by omega)), (p.below _ (by omega)).trans h.peer,
    (p.below _ (by omega)).trans h.vector, ?_, small,p.arg,p.len,p.gas,.inr ⟨_,device,p.ptr⟩,p.payload⟩
  · intro a cell
    have := ServicePilotTableRun.cell_range cell
    exact p.below _ (by omega)
  · constructor <;> rw [p.stack]
    · omega
    · exact s.hi
    · exact s.align

/-- No oracle result, counter update, reset outcome or next heap is an input. -/
structure Round (b : ByteArray) (ram : Bytes) (s : Setup) (x : XSt) (q : Request)
    (y : XSt) (n : Nat) : Prop where
  live : Live b ram x
  run : let c := input x q s
        ∃ u z out k, Execution b q c s.scratch (load b ram) s.gf u z out k ∧
          y = raw out c.m.mem ∧ n = k+3

theorem Round.total (ok : Checks b) (h : Live b ram x) (s : Setup) (small : q.code.length ≤ 256) :
    ∃ y n, Round b ram s x q y n := by
  obtain ⟨u,z,out,k,e⟩ := ServicePilotNormal.execute ok (stage h s small) s.scratch (load b ram) s.gf
  exact ⟨_,_,h,u,z,out,k,e,rfl,rfl⟩

theorem Round.unique (r : Round b ram s x q y n) (t : Round b ram s x q z m) : y = z ∧ n = m := by
  obtain ⟨_,_,_,_,e,rfl,rfl⟩ := r.run
  obtain ⟨_,_,_,_,e',rfl,rfl⟩ := t.run
  obtain ⟨_,_,rfl,rfl⟩ := e.unique e'
  exact ⟨rfl,rfl⟩

theorem Round.placement (r : Round b ram s x q y n) :
    ServicePilotLoadedRequest.Placed x q 0x11b6a0 s.sp 0x11e713 := by
  obtain ⟨_,_,_,_,e,_⟩ := r.run
  exact placed x q _ _ _ device e.start.entry.small s.hi

/-- Protection of the root, peer link and controller words through INT and
handler retirement, before the reset and its counter update. -/
private theorem control {u v : St} {mem : Bytes} {gf : Nat → Nat}
    (p : Endpoint b q (guest b x u) z)
    (e : Completed b q (guest b x u) z v mem gf out) (a : Nat)
    (ok : a = token false + 8 ∨ a = token false + 16 ∨ 0x117000 ≤ a) :
    (callee b mem v z gf).m.mem a = (guest b x u).m.mem a := by
  have tk : token false = 0x109000 := rfl
  have away : ServicePilotDeliveredAD.OffTables a := by
    intro t; cases t <;> simp only [ServicePilotDenied.TableByte,Sys.KBootPages.root] <;> omega
  refine (e.terminal.memory a away (by unfold BootInterrupt.current; omega) (by omega)).trans ?_
  rcases ok with rfl | rfl | hi
  · exact p.root
  · exact p.peer
  · exact p.controller a hi

private theorem erased (r : ServicePilotNormal.Result q x out) : Cleared (raw out x.m.mem) := by
  refine ⟨fun a lo hi => ?_,fun a lo hi => ?_,(off _ _ (by decide)).trans r.dead⟩
  · exact (ServicePilotRestoreRaw.private_byte out _ a (.inl ⟨lo,hi⟩)).trans (r.arena a lo hi)
  · exact (ServicePilotRestoreRaw.private_byte out _ a (.inr (.inl ⟨lo,hi⟩))).trans (r.frame a lo hi)

structure Reused (b : ByteArray) (q : Request) (x y : XSt) : Prop where
  source : Source b y
  peer : y.m.mem (token false + 16) = token true
  vector : y.m.mem 0x117000 = 129
  clean : Cleared y
  count : counter y = (counter x + 1) % W64
  result : ServicePilotNormal.Result q x y

/-- Does not depend on the particular staging function. This also applies
to a controller that has made its own packet, ledger and caller stores. -/
theorem reuse_at {scratch u v : St} {mem : Bytes} {gf : Nat → Nat} (ok : Checks b)
    (a : ServicePilotNormal.Started b q x scratch u) (p : Endpoint b q (guest b x u) z)
    (e : Completed b q (guest b x u) z v mem gf out) : Reused b q x (raw out x.m.mem) := by
  have result := (a.finish e).2
  have keep := ServicePilotRecurring.retained_at ok a.context p e
  have c := a.context
  have vec := (control p e _ (.inr (.inr (by decide)))).trans c.vector
  have clean := erased result
  refine ⟨⟨ServicePilotRestoreRaw.byteTables keep.tables _,?_⟩,?_,?_,clean,?_,
    ⟨result.sp,result.regs,?_,result.canonical,result.answer,clean.arena,clean.frame,clean.token⟩⟩
  · exact (off _ _ (by decide)).trans (keep.root.trans ((control p e _ (.inl rfl)).trans
      (c.root.trans a.job)))
  · exact (off _ _ (by decide)).trans (keep.peer.trans ((control p e _ (.inr (.inl rfl))).trans c.peer))
  · exact (off _ _ (by decide)).trans (keep.vector.trans vec)
  · have inc := keep.counter
    rw [ite_eq_left vec] at inc
    have before := (control p e 0x117018 (.inr (.inr (by decide)))).trans
      ((a.prepared.controller _ (by decide)).trans a.saved.counter)
    exact (off _ _ (by decide)).trans (inc.trans (congrArg (fun v => (v+1)%W64) before))
  · intro addr ha
    have := a.saved.room
    have := a.saved.sp
    exact (off _ _ (by unfold ServicePilotKeptMasked.Masked; omega)).trans (result.above addr ha)

theorem endpoint (r : ServicePilotGuestDecode.Run b q x z n) : Endpoint b q x z :=
  ⟨r.int, r.ready, r.stack, r.cr3, r.preserved _ (by decide), r.preserved _ (by decide),
    fun a ha => r.preserved a (by omega), r.answer, r.canonical⟩

theorem reuse {scratch u : St} {mem : Bytes} {gf : Nat → Nat} (ok : Checks b)
    (e : Execution b q x scratch mem gf u z out n) : Reused b q x (raw out x.m.mem) :=
  reuse_at ok e.start (endpoint e.run) e.exit

structure Returned (b : ByteArray) (ram : Bytes) (s : Setup) (x : XSt) (q : Request)
    (y : XSt) (n : Nat) : Prop where
  live : Live b ram y
  clean : Cleared y
  count : counter y = (counter x + 1) % W64
  answer : response y = expected q
  cost : 3 ≤ n ∧ n ≤ 95*q.code.length+78 ∧ n ≤ 24398
  sp : y.r RSP = s.sp+8
  regs : ∀ k (hk : k < ServicePilotReturn.order.length),
    y.r ServicePilotReturn.order[k] = (input x q s).r ServicePilotReturn.order[k]
  caller : ∀ a, s.sp ≤ a → y.m.mem a = (input x q s).m.mem a
  outside : ∀ a, s.sp < a → (a < 0x11b900 ∨ 0x11b900 + 8*q.code.length ≤ a) → y.m.mem a = x.m.mem a

/-- Carry the *same* hardware-updated table words through the
projection back to physical slots, rather than establishing a cold start. -/
theorem Round.returned (ok : Checks b) (r : Round b ram s x q y n) : Returned b ram s x q y n := by
  obtain ⟨u,z,out,k,e,rfl,rfl⟩ := r.run
  have keep := reuse ok e
  have small := e.start.entry.small
  have p := r.placement
  have lo := s.lo
  have hi := s.hi
  let y := raw out (input x q s).m.mem
  have staged : counter (input x q s) = counter x := p.below _ (by omega)
  have count : counter y = (counter x + 1) % W64 := by
    rw [keep.count,staged]
  have caller (a : Nat) (ha : s.sp ≤ a) : y.m.mem a = (input x q s).m.mem a :=
    keep.result.above a (by rw [p.stack]; exact ha)
  have outside (a : Nat) (ha : s.sp < a) (apart : a < 0x11b900 ∨ 0x11b900 + 8*q.code.length ≤ a) :
      y.m.mem a = x.m.mem a :=
    (caller a (by omega)).trans (p.outside a (by omega) apart)
  refine ⟨⟨keep.source,keep.peer,keep.vector,?_,?_⟩,keep.clean,count,keep.result.answer,⟨by omega,e.cost⟩,
    keep.result.sp.trans (congrArg (· + 8) p.stack),keep.result.regs,caller,outside⟩
  · rw [count]; exact Nat.mod_lt _ (by decide)
  · intro a ha apart
    exact (outside a (by omega) (by omega)).trans (r.live.intact a ha apart)

/-- The reset trace and projected return target belong to the execution
that determined both the native receipt and the next raw memory. -/
theorem Round.witness (r : Round b ram s x q y n) :
    let c := input x q s
    let mem := load b ram
    ∃ u v out k w, Execution b q c s.scratch mem s.gf u v out k ∧
      XSteps Scrub.reset 0 (ServicePilotReset.enter
        (ServicePilotResetHits.prime (callee b mem u v s.gf))) 28 w 11283 ∧
      ServicePilotReturn.finish b w = some (0x11e713,out) ∧ y = raw out c.m.mem ∧ n = k+3 := by
  obtain ⟨u,v,out,k,e,rfl,rfl⟩ := r.run
  obtain ⟨w,path,ret⟩ := e.target
  have p := r.placement
  rw [p.stack,p.ra] at ret
  exact ⟨u,v,out,k,w,e,path,ret,rfl,rfl⟩

/-- The schedule index advances only on a native call. The result list is
read from raw return registers, not from an engine supplied to the trace. -/
inductive History (b : ByteArray) (ram : Bytes) (f : Schedule) :
    Nat → XSt → List Request → List Response → XSt → Nat → Prop where
  | nil {i x} (live : Live b ram x) : History b ram f i x [] [] x 0
  | cons {i x q y n qs rs z m} (step : Round b ram (f i) x q y n)
      (rest : History b ram f (i+1) y qs rs z m) :
      History b ram f i x (q::qs) (response y::rs) z (n+m)

variable {f : Schedule} {i : Nat} {qs : List Request} {rs : List Response}

theorem History.total (ok : Checks b) (f : Schedule) (i : Nat) (h : Live b ram x)
    (small : ∀ q ∈ qs, q.code.length ≤ 256) :
    ∃ y n, History b ram f i x qs (qs.map expected) y n := by
  induction qs generalizing i x with
  | nil => exact ⟨_,_,.nil h⟩
  | cons q qs ih =>
    obtain ⟨size,tail⟩ := List.forall_mem_cons.mp small
    obtain ⟨v,k,r⟩ := Round.total ok h (f i) size
    have post := r.returned ok
    obtain ⟨z,m,t⟩ := ih (i+1) post.live tail
    rw [List.map_cons,← post.answer]
    exact ⟨_,_,.cons r t⟩

theorem History.unique {ts : List Response} (h : History b ram f i x qs rs y n)
    (t : History b ram f i x qs ts z m) : rs = ts ∧ y = z ∧ n = m := by
  induction h generalizing ts z m with
  | nil => cases t; exact ⟨rfl,rfl,rfl⟩
  | cons step _ ih =>
    cases t with
    | cons next tail =>
      obtain ⟨rfl,rfl⟩ := step.unique next
      obtain ⟨rfl,rfl,rfl⟩ := ih tail
      exact ⟨rfl,rfl,rfl⟩

def bytes (qs : List Request) := (qs.map fun q => q.code.length).sum

structure Result (b : ByteArray) (ram : Bytes) (x : XSt) (qs : List Request)
    (rs : List Response) (y : XSt) (n : Nat) : Prop where
  live : Live b ram y
  clean : qs ≠ [] → Cleared y
  count : counter y = (counter x + qs.length) % W64
  answers : rs = qs.map expected
  cost : 3*qs.length ≤ n ∧ n ≤ 95*bytes qs + 78*qs.length ∧ n ≤ 24398*qs.length
  supervisor : ∀ a, 0x600000 ≤ a → y.m.mem a = x.m.mem a

theorem History.result (ok : Checks b) (h : History b ram f i x qs rs y n) :
    Result b ram x qs rs y n := by
  induction h with
  | nil live => exact ⟨live,fun ne => False.elim (ne rfl),(Nat.mod_eq_of_lt live.fit).symm,rfl,
      by simp [bytes],fun _ _ => rfl⟩
  | @cons i x q y n qs rs z m step rest ih =>
    have post := step.returned ok
    refine ⟨ih.live,?_,?_,?_,?_,?_⟩
    · intro _
      by_cases empty : qs = []
      · subst qs; cases rest; exact post.clean
      · exact ih.clean empty
    · rw [ih.count,post.count,Nat.mod_add_mod,List.length_cons]
      exact congrArg (· % W64) (by omega)
    · rw [post.answer,ih.answers,List.map_cons]
    · have := post.cost
      have budget := ih.cost
      simp only [bytes,List.map_cons,List.sum_cons,List.length_cons] at budget ⊢
      omega
    · intro a ha
      exact (ih.live.intact a (by omega) (.inr (by omega))).trans
        (step.live.intact a (by omega) (.inr (by omega))).symm

/-- Select any call in one history. Both boundaries agree exactly with the
adjacent traces. In particular the private pages are clear at every return. -/
theorem History.at_call (ok : Checks b) {as bs : List Request}
    (h : History b ram f i x (as ++ q::bs) rs z n) :
    ∃ prev next us vs a k c,
      History b ram f i x as us prev a ∧ Round b ram (f (i+as.length)) prev q next k ∧
      Returned b ram (f (i+as.length)) prev q next k ∧
      History b ram f (i+as.length+1) next bs vs z c ∧ rs = us ++ response next :: vs ∧ n = a+(k+c) := by
  induction as generalizing i x rs n with
  | nil =>
    cases h with
    | cons step rest => exact ⟨_,_,_,_,_,_,_,.nil step.live,step,step.returned ok,rest,rfl,(Nat.zero_add _).symm⟩
  | cons hd tl ih =>
    cases h with
    | cons step rest =>
      obtain ⟨_,_,_,_,_,_,_,pre,r,p,t,rfl,rfl⟩ := ih rest
      rw [List.length_cons,show i+(tl.length+1) = i+1+tl.length by omega]
      exact ⟨_,_,_,_,_,_,_,.cons step pre,r,p,t,rfl,(Nat.add_assoc _ _ _).symm⟩

/-- Arbitrary bounded guest arguments. This intentionally does not treat
owner, epoch, cancellation or account balance as guest arguments. -/
theorem loaded (pages : ServiceResidentPages.check b) (ok : Checks b)
    (ram : Bytes) (x : XSt) (f : Schedule) (qs : List Request)
    (small : ∀ q ∈ qs, q.code.length ≤ 256) :
    ∃ y n, History b ram f 0 (initial b ram x) qs (qs.map expected) y n ∧
      Result b ram (initial b ram x) qs (qs.map expected) y n := by
  obtain ⟨y,n,h⟩ := History.total ok f 0 (boot pages ram x) small
  exact ⟨y,n,h,h.result ok⟩

#print axioms boot
#print axioms reuse_at
#print axioms reuse
#print axioms Round.witness
#print axioms Round.returned
#print axioms History.unique
#print axioms History.at_call
#print axioms loaded

end FormLang.Architecture.ServiceResidentCalls
