import FormLang.Architecture.ServiceResidentPacket
import FormLang.Architecture.ServiceResidentIssueCuts

namespace FormLang.Architecture.ServiceResidentWitnessElf.Issue
open Backend.X64
open Dispatch.Low (touch)
open Scrub.Low (byte)
open Admission (account bankLayout)
open Gate (S)
open Packet (data Code)

def advance (s : S) : Option S :=
  if s.pc < 0x11e63a then Packet.advance s else step s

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
    have lt : s.pc < 0x11e63a := Nat.lt_trans safe.upper (by decide)
    rw [drive,advance,ite_eq_left lt,Packet.advance,ite_eq_left safe.upper,q]
    exact ih p

theorem packet_drive (a : Packet.Trail i n s t) : drive n s = some t := by
  induction n generalizing s with
  | zero => exact congrArg some (show s = t from a)
  | succ n ih =>
    obtain ⟨safe,v,q,p⟩ := a
    rw [drive,advance,ite_eq_left safe.upper,Packet.advance,
      ite_eq_right (Nat.not_lt_of_le safe.lower),q]
    exact ih p

theorem Trail.drive (a : Trail i n s t) : Issue.drive n s = some t := by
  induction n generalizing s with
  | zero => exact congrArg some (show s = t from a)
  | succ n ih =>
    obtain ⟨safe,v,q,p⟩ := a
    have loc := safe.inside
    unfold Inside at loc
    have ge : 0x11e63a ≤ s.pc := by omega
    rw [Issue.drive,advance,ite_eq_right (Nat.not_lt_of_le ge),q]
    exact ih p

/-- The packet's last fetch selects the next PC without a handoff tick. -/
theorem chain {z x y e} (r : Packet.Checked x y e) (g : Gate.Accepted z x e.frame.owner) :
    drive (17 + Packet.charge e.frame) (Gate.entry z) =
      some ⟨if e.frame.decode.isNone then 0x11e805 else 0x11e63a,y⟩ := by
  rw [← r.price,← r.dest,drive_add,guard_drive g.path]
  exact packet_drive r.result.path

#print axioms drive_add
#print axioms guard_drive
#print axioms packet_drive
#print axioms Trail.drive
#print axioms chain

end FormLang.Architecture.ServiceResidentWitnessElf.Issue
