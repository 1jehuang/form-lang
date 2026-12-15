import FormLang.Architecture.ServicePilotRecurring

/-! Finite histories of uninterrupted, bounded pilot invocations. The schedule
chooses only supervisor parameters, not a guest path, return value, time bound
or heap. Between calls the next placement uses the last raw return, including
its updated table words. All instruction and TSS projections refer to a single
loaded byte image. This is not an execution of the admission controller. -/
namespace FormLang.Architecture.ServicePilotHistory
open Backend.X64 Sys.KService Sys.KInvoke
open BootByteWalk (Bytes)
open Sys.X86Trap (St)
open ServicePilotNormal (Execution guest)
open ServicePilotRecurring (Layout Live Cleared input stage reuse counter boot)
open ServicePilotLoadedRequest (initial placed)
open ServicePilotLoadedRun (load)
open ServicePilotRetirement (callee pilot_checks)
open ServicePilotRestoreRaw (raw off)
open ServicePilotWitnessElf (pilot)
open Guest.Low.Wrapper (response)

structure Setup where
  layout : Layout
  scratch : St
  gf : Nat → Nat

abbrev Schedule := Nat → Setup

/-- Only placement is allowed before the next call. No ELF reload, arena
initialization, fresh registers or result oracle at the inductive boundary. -/
def Round (ram : Bytes) (s : Setup) (x : XSt) (q : Request) (y : XSt) (steps : Nat) : Prop :=
  let c := input x q s.layout
  ∃ u z out k, Execution pilot q c s.scratch (load pilot ram) s.gf u z out k ∧
    y = raw out c.m.mem ∧ steps = k+3

variable {ram : Bytes} {s : Setup} {x y z : XSt} {q : Request} {n m : Nat}

theorem Round.total (ram : Bytes) (s : Setup) (h : Live x) (small : q.code.length ≤ 256) :
    ∃ y n, Round ram s x q y n := by
  obtain ⟨u,z,out,k,r⟩ := ServicePilotNormal.execute pilot_checks (stage h s.layout small).1
    s.scratch (load pilot ram) s.gf
  exact ⟨_,_,u,z,out,k,r,rfl,rfl⟩

theorem Round.unique (r : Round ram s x q y n) (t : Round ram s x q z m) : y = z ∧ n = m := by
  obtain ⟨u,v,out,k,e,rfl,rfl⟩ := r
  obtain ⟨u',v',out',k',e',rfl,rfl⟩ := t
  obtain ⟨_,_,rfl,rfl⟩ := e.unique e'
  exact ⟨rfl,rfl⟩

/-- The same decoded user trace, reset-to-RET path and selected caller,
not three independently chosen witnesses. -/
theorem Round.witness (r : Round ram s x q y n) :
    let c := input x q s.layout
    let mem := load pilot ram
    ∃ u v out k w, Execution pilot q c s.scratch mem s.gf u v out k ∧
      ServicePilotLoadedText.Run mem (guest pilot c u) v k ∧
      XSteps Scrub.reset 0 (ServicePilotReset.enter
        (ServicePilotResetHits.prime (callee pilot mem u v s.gf))) 28 w 11283 ∧
      ServicePilotReturn.finish pilot w = some (s.layout.ret,out) ∧
      y = raw out c.m.mem ∧ n = k+3 := by
  obtain ⟨u,v,out,k,e,rfl,rfl⟩ := r
  obtain ⟨w,path,done⟩ := e.target
  have p := placed x q _ _ s.layout.ret s.layout.dev e.start.entry.small s.layout.hi
  rw [p.stack,p.ra] at done
  exact ⟨u,v,out,k,w,e,ServicePilotLoadedText.loaded ram e.run,path,done,rfl,rfl⟩

def expected (q : Request) := (engine q.input q.code).elim .invalid Response.result

structure Returned (s : Setup) (x : XSt) (q : Request) (y : XSt) (n : Nat) : Prop where
  live : Live y
  clean : Cleared y
  count : counter y = (counter x + 1) % W64
  answer : response y = expected q
  cost : n ≤ 95*q.code.length+78 ∧ n ≤ 24398
  sp : y.r RSP = s.layout.sp+8
  device : ∀ a, 0x11b020 ≤ a → y.m.mem a = (input x q s.layout).m.mem a
  outside : ∀ a, 0x11b020 ≤ a →
    (a < s.layout.dt+608 ∨ s.layout.dt+608+8*q.code.length ≤ a) → y.m.mem a = x.m.mem a

theorem Round.returned (r : Round ram s x q y n) : Returned s x q y n := by
  obtain ⟨u,v,out,k,e,rfl,rfl⟩ := r
  have p := placed x q _ _ s.layout.ret s.layout.dev e.start.entry.small s.layout.hi
  obtain ⟨live,clean,count⟩ := reuse e
  have low := s.layout.lo
  have high := s.layout.hi
  have before : counter (input x q s.layout) = counter x := p.below _ (by omega)
  have device (a : Nat) (ha : 0x11b020 ≤ a) :
      (raw out (input x q s.layout).m.mem).m.mem a = (input x q s.layout).m.mem a :=
    (off _ _ (by unfold ServicePilotKeptMasked.Masked; omega)).trans
      (e.result.above a (by rw [p.stack]; omega))
  refine ⟨live,clean,count.trans (congrArg (fun v => (v+1)%W64) before),e.result.answer,
    e.cost,e.result.sp.trans (congrArg (· + 8) p.stack),device,?_⟩
  exact fun a ha ok => (device a ha).trans (p.outside a (by omega) ok)

/-- Index the schedule by admitted call number, not by poll or guest PC.
Each receipt is read from the raw return registers of that very call. -/
inductive History (ram : Bytes) (f : Schedule) :
    Nat → XSt → List Request → List Response → XSt → Nat → Prop where
  | nil (i x) : History ram f i x [] [] x 0
  | cons {i x q y n qs rs z m} (step : Round ram (f i) x q y n)
      (rest : History ram f (i+1) y qs rs z m) :
      History ram f i x (q::qs) (response y::rs) z (n+m)

variable {f : Schedule} {i : Nat} {qs : List Request} {rs : List Response}

theorem History.total (ram : Bytes) (f : Schedule) (i : Nat) (h : Live x)
    (small : ∀ q ∈ qs, q.code.length ≤ 256) :
    ∃ y n, History ram f i x qs (qs.map expected) y n := by
  induction qs generalizing i x with
  | nil => exact ⟨_,_,.nil _ _⟩
  | cons q qs ih =>
    obtain ⟨size,tail⟩ := List.forall_mem_cons.mp small
    obtain ⟨v,k,r⟩ := Round.total ram (f i) h size
    obtain ⟨z,m,t⟩ := ih (i+1) r.returned.live tail
    rw [List.map_cons,← r.returned.answer]
    exact ⟨_,_,.cons r t⟩

theorem History.unique {ts : List Response} (h : History ram f i x qs rs y n)
    (t : History ram f i x qs ts z m) : rs = ts ∧ y = z ∧ n = m := by
  induction h generalizing ts z m with
  | nil => cases t; exact ⟨rfl,rfl,rfl⟩
  | cons step _ ih =>
    cases t with
    | cons next tail =>
      obtain ⟨rfl,rfl⟩ := step.unique next
      obtain ⟨rfl,rfl,rfl⟩ := ih tail
      exact ⟨rfl,rfl,rfl⟩

def bytes (qs : List Request) := (qs.map fun q => q.code.length).sum

structure Result (x : XSt) (qs : List Request) (rs : List Response) (y : XSt) (n : Nat) : Prop where
  live : Live y
  clean : qs ≠ [] → Cleared y
  count : counter y = (counter x + qs.length) % W64
  answers : rs = qs.map expected
  cost : n ≤ 95*bytes qs + 78*qs.length ∧ n ≤ 24398*qs.length

theorem History.result (h : History ram f i x qs rs y n) (live : Live x) (ok : counter x < W64) :
    Result x qs rs y n := by
  induction h with
  | nil => exact ⟨live,fun ne => False.elim (ne rfl),(Nat.mod_eq_of_lt ok).symm,rfl,by simp [bytes]⟩
  | @cons i x q y n qs rs z m step _ ih =>
    have r := step.returned
    have t := ih r.live (by rw [r.count]; exact Nat.mod_lt _ (by decide))
    refine ⟨t.live,?_,?_,?_,?_⟩
    · intro _
      by_cases a : qs = []
      · subst qs; cases ‹History _ _ _ _ [] _ _ _›; exact r.clean
      · exact t.clean a
    · rw [t.count,r.count,Nat.mod_add_mod,List.length_cons]
      exact congrArg (· % W64) (by omega)
    · rw [r.answer,t.answers,List.map_cons]
    · have := r.cost
      have b := t.cost
      simp only [bytes,List.map_cons,List.sum_cons,List.length_cons] at b ⊢
      omega

/-- Cut at any completed invocation. The suffix starts with the actual raw
machine at the cut. It is not free to reload or choose a compatible heap. -/
theorem History.split {as bs : List Request} (h : History ram f i x (as ++ bs) rs y n) :
    ∃ mid us vs k l, History ram f i x as us mid k ∧ History ram f (i+as.length) mid bs vs y l ∧
      rs = us ++ vs ∧ n = k+l := by
  induction as generalizing i x rs n with
  | nil => exact ⟨x,[],rs,0,n,.nil _ _,h,rfl,(Nat.zero_add _).symm⟩
  | cons q as ih =>
    cases h with
    | cons step tail =>
      obtain ⟨mid,us,vs,k,l,a,b,rfl,rfl⟩ := ih tail
      rw [List.length_cons, show i+(as.length+1) = i+1+as.length by omega]
      exact ⟨_,_,_,_,_,.cons step a,b,rfl,(Nat.add_assoc _ _ _).symm⟩

theorem loaded (ram : Bytes) (x : XSt) (f : Schedule) (qs : List Request)
    (small : ∀ q ∈ qs, q.code.length ≤ 256) :
    ∃ y n, History ram f 0 (initial ram x) qs (qs.map expected) y n ∧
      Result (initial ram x) qs (qs.map expected) y n ∧ counter y = qs.length % W64 := by
  obtain ⟨live,zero⟩ := boot ram x
  obtain ⟨y,n,h⟩ := History.total ram f 0 live small
  have r := h.result live (by rw [zero]; decide)
  exact ⟨y,n,h,r,by rw [r.count,zero,Nat.zero_add]⟩

#print axioms Round.witness
#print axioms Round.returned
#print axioms History.total
#print axioms History.unique
#print axioms History.result
#print axioms History.split
#print axioms loaded

end FormLang.Architecture.ServicePilotHistory
