import FormLang.Architecture.ServiceResidentEnrollStep
import FormLang.Architecture.ServiceResidentEnrollSites
import FormLang.Architecture.ServiceResidentEnrollKeep

namespace FormLang.Architecture.ServiceResidentWitnessElf.Enroll
open Backend.X64 Sys.KResident
open ServicePilotWirePoll (Status)

def step (st d : Status) (s : S) : Option S := do
  if stopped s.pc then none else
    let (op,k) ← fetch s.base.m.mem s.pc
    if port s op then some (act st d op k s) else none

def run (st d : Status) : Nat → S → Option S
  | 0, s => some s
  | n+1, s => do run st d n (← step st d s)

variable {st d : Status} {n k : Nat} {s t u : S}

theorem run_add (st d : Status) (n k : Nat) (s : S) :
    run st d (n+k) s = (run st d n s).bind (run st d k) := by
  induction n generalizing s with
  | zero => rw [Nat.zero_add,run]; rfl
  | succ n ih =>
    rw [Nat.succ_add,run,run]
    cases step st d s with
    | none => rfl
    | some t => exact ih t

theorem join (a : run st d n s = some t) (b : run st d k t = some u) :
    run st d (n+k) s = some u := by
  rw [run_add,a]
  exact b

theorem fire {pc w : Nat} {op : Op} (site : fetch s.base.m.mem pc = some (op,w))
    (here : s.pc = pc) (go : ¬stopped pc) (ok : port s op = true)
    (rest : run st d n (act st d op w s) = some t) : run st d (n+1) s = some t := by
  have h : step st d s = some (act st d op w s) := by
    unfold step
    rw [here, ite_eq_right go, site]
    change (if port s op then some (act st d op w s) else none) = _
    exact ite_eq_left ok
  rw [run,h]
  exact rest

/-- A path between cuts that do not depend on AL, the counter, port
selector or incoming flags. Preserve all other registers and live RAM. -/
def point (c : Core) (pc i ax cx dx : Nat) (zf cf : Bool) : S :=
  ⟨c,pc,ax,cx,dx,zf,cf,i⟩

def Path (st d : Status) (n : Nat) (c : Core) (pc i : Nat) (v : Core) (target j : Nat) : Prop :=
  ∀ ax cx dx z f, ∃ a b e g h,
    run st d n (point c pc i ax cx dx z f) = some (point v target j a b e g h)

theorem Path.refl (st d : Status) (c : Core) (pc i : Nat) : Path st d 0 c pc i c pc i :=
  fun ax cx dx z f => ⟨ax,cx,dx,z,f,rfl⟩

theorem Path.then {c v w : Core} {p q r i j l : Nat}
    (a : Path st d n c p i v q j) (b : Path st d k v q j w r l) : Path st d (n+k) c p i w r l := by
  intro ax cx dx z f
  obtain ⟨a1,a2,a3,g,h,x⟩ := a ax cx dx z f
  obtain ⟨_,_,_,_,_,y⟩ := b a1 a2 a3 g h
  exact ⟨_,_,_,_,_,join x y⟩

/-- At a polling failure the mask path has not saved RBP. Later loops
always reload it, including the duplicate return site for a fuel line error. -/
def Field.unwind (field : Field) (c : Core) : Core :=
  if field = .mask then c else {c with bp := c.base.m.mem ((c.sp+0x60)%2^64) % 2^64}

def Field.overhead (field : Field) (error : Bool) : Nat :=
  (if error then (if field.tx then 1 else 0) else 4) + (if field = .mask then 0 else 2)

def Field.refused (field : Field) (st : Status) (i j : Nat) :=
  8*(j-i)-2 + field.overhead (st (j-1) &&& 0x1e != 0)

def Field.errorPC : Field → Nat
  | .mask => 0x11e293 | .fuel => 0x11e387 | _ => 0x11e2f3

def Field.timeoutPC : Field → Nat
  | .mask => 0x11e293 | _ => 0x11e2f3

#print axioms run_add
#print axioms fire
#print axioms Path.then

end FormLang.Architecture.ServiceResidentWitnessElf.Enroll
