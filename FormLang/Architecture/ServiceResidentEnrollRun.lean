import FormLang.Architecture.ServiceResidentEnrollAccess

namespace FormLang.Architecture.ServiceResidentWitnessElf.Enroll
open Backend.X64 Sys.KResident
open ServicePilotWirePoll (Status)

variable {st d : Status} {n k : Nat}

/-- A path between cuts that do not depend on AL, the counter, port
selector or incoming flags. Preserve all other registers and live RAM. -/
def point (c : Core) (pc i ax cx dx : Nat) (zf cf : Bool) : S :=
  ⟨c,pc,ax,cx,dx,zf,cf,i⟩

def Path (st d : Status) (n : Nat) (c : Core) (pc i : Nat) (v : Core) (target j : Nat) : Prop :=
  ∀ ax cx dx z f, ∃ a b e g h,
    Trail st d n (point c pc i ax cx dx z f) (point v target j a b e g h)

theorem Path.refl (st d : Status) (c : Core) (pc i : Nat) : Path st d 0 c pc i c pc i :=
  fun ax cx dx z f => ⟨ax,cx,dx,z,f,rfl⟩

theorem Path.then {c v w : Core} {p q r i j l : Nat}
    (a : Path st d n c p i v q j) (b : Path st d k v q j w r l) : Path st d (n+k) c p i w r l := by
  intro ax cx dx z f
  obtain ⟨a1,a2,a3,g,h,x⟩ := a ax cx dx z f
  obtain ⟨_,_,_,_,_,y⟩ := b a1 a2 a3 g h
  exact ⟨_,_,_,_,_,x.join y⟩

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

#print axioms Path.then

end FormLang.Architecture.ServiceResidentWitnessElf.Enroll
