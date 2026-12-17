import FormLang.Architecture.ServiceResidentEchoOutcome
import FormLang.Architecture.ServiceResidentEchoAccept

namespace FormLang.Architecture.ServiceResidentWitnessElf.Echo
open Backend.X64
open Dispatch.Low (touch)
open Packet (Code)
open Scrub.Low (byte)
open Sys.KResident (Entry)
open ServicePilotWirePoll (Status)
open ServiceResident.Raw (Follows)
private theorem immediate (bs : List UInt8) (i : Nat) :
    Traffic.Walk (fun _ => 1) i (Traffic.receive bs) (i+bs.length) true (Traffic.receive bs) := by
  induction bs generalizing i with
  | nil => exact .done i
  | cons b bs ih =>
    rw [List.length_cons, show i+(bs.length+1) = i+1+bs.length by omega]
    exact .move (Traffic.ready (n := 0) (by intro k h; omega) (by simp [Traffic.Ready, Traffic.Op.transmit] <;> decide)
      (by intros; decide)) (ih (i+1))

theorem fastest {c d i r} (src : Follows d r (Traffic.receive (record c fields))) :
    Plan (fun _ => 1) d c fields i r (i+17) (r+17) true 284 := by
  have walk := immediate (record c fields) i
  have len : (record c fields).length = 17 := by
    simp [record, fields, Field.length, Field.size]
  rw [len] at walk
  obtain ⟨n, p⟩ := accept src walk
  have eq : n = 284 := p.time.2.2.2.2.2.2.mpr rfl
  subst n
  exact p

private theorem refused {st : Status} (c : Core) (d : Status) (i r j : Nat)
    (poll : ∀ b, Traffic.Poll st i (.rx b) j false) :
    Plan st d c fields i r j r false (Field.nonce.cost false (Transmit.pulse st i j false)) := by
  have part : Part .nonce st d i r j false [] (Transmit.pulse st i j false) := by
    change Charge .nonce st i (ServiceResident.Raw.window d r 8) j false [] _
    exact Charge.stop (a := d (r+0)) (xs := (ServiceResident.Raw.window d r 8).tail) (poll _)
  exact .stop part (by simp)

theorem failed {st : Status} (c : Core) (d : Status) (i r : Nat) (err : st i &&& 0x1e ≠ 0) :
    Plan st d c fields i r (i+1) r false 9 := by
  have p := refused (st := st) c d i r (i+1) (fun _ =>
    Traffic.errored (n := 0) (by intro k hk; omega) err (by intros; decide))
  simp only [Transmit.pulse, Bool.false_eq_true, ↓reduceIte, Nat.add_sub_cancel,
    Nat.add_sub_cancel_left, err] at p
  exact p

theorem stalled (c : Core) (d : Status) (i r : Nat) :
    Plan (fun _ => 0) d c fields i r (i+1000000) r false 8000004 := by
  have p := refused (st := fun _ => 0) c d i r (i+1000000) (fun _ =>
    Traffic.timeout rfl (by simp [Traffic.Quiet, Traffic.Op.transmit] <;> decide))
  simp only [Transmit.pulse, Bool.false_eq_true, ↓reduceIte, Nat.add_sub_cancel_left] at p
  exact p

#print axioms fastest
#print axioms failed
#print axioms stalled
end FormLang.Architecture.ServiceResidentWitnessElf.Echo
