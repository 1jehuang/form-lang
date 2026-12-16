import FormLang.Architecture.ServiceResidentPacketResult

namespace FormLang.Architecture.ServiceResidentWitnessElf.Packet
open Backend.X64
open Dispatch.Low (touch)
open Scrub.Low (byte)
open Admission (slotLayout outer inner start octet)
open Gate (S)
/-- Live controller fetch beginning at the scheduler return. Neither an
extra transition nor a choice of a tick for the handoff is an input. -/
def advance (s : S) : Option S :=
  if s.pc < 0x11e5ad then Gate.step s else step s

def drive : Nat → S → Option S
  | 0, s => some s
  | n+1, s => (advance s).bind (drive n)

variable {i n k : Nat} {s u t : S}

theorem drive_add (n k : Nat) (s : S) : drive (n+k) s = (drive n s).bind (drive k) := by
  induction n generalizing s with
  | zero => rw [Nat.zero_add,drive]; rfl
  | succ n ih =>
    rw [Nat.succ_add,drive,drive]
    cases advance s with
    | none => rfl
    | some t => exact ih t

theorem guard_drive (a : Gate.Trail n s t) : drive n s = some t := by
  induction n generalizing s with
  | zero => exact congrArg some (show s = t from a)
  | succ n ih =>
    obtain ⟨safe,v,q,p⟩ := a
    rw [drive,advance,ite_eq_left safe.upper,q]
    exact ih p

theorem Trail.drive (a : Trail i n s t) : Packet.drive n s = some t := by
  induction n generalizing s with
  | zero => exact congrArg some (show s = t from a)
  | succ n ih =>
    obtain ⟨safe,v,q,p⟩ := a
    rw [Packet.drive,advance,ite_eq_right (Nat.not_lt_of_le safe.lower),q]
    exact ih p

/-- The final permission and register state come from the last real fetch. -/
theorem Result.chain {z x y : XSt} (p : Result x y i) (a : Gate.Accepted z x i) :
    drive (17 + ticks x i) (Gate.entry z) = some ⟨target x i,y⟩ := by
  rw [drive_add,guard_drive a.path]
  exact p.path.drive

#print axioms drive_add
#print axioms guard_drive
#print axioms Trail.drive
#print axioms Result.chain

end FormLang.Architecture.ServiceResidentWitnessElf.Packet
