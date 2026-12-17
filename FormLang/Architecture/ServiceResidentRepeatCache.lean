import FormLang.Architecture.ServiceResidentRefill

namespace FormLang.Architecture.ServiceResidentWitnessElf.Repeat
open Backend.X64
open ServicePilotWirePoll (Status)
open Enroll (S machine)
open Packet (Code)
open Sys.KService (Bank)
open Sys.KResident (Header Batch Entry State play Store play_history)
open Sys.KReady.Progress (Call Round Drain drain_play maskFlag)
open ServicePilotRecurring (counter)
open ServicePilotLiveDecode (bytes)

private theorem pre_push (mem : Nat → Nat) (k l : Nat) (hl : l ≤ 3)
    (p : Nat) (a b c : Bool) :
    X86.pre (X86.upd mem 0x11af88 0x11e550) 0x11af88 k l (p*4096) a b c =
    X86.pre mem 0x11af88 k l (p*4096) a b c := by
  induction l generalizing p a b c with
  | zero => rw [X86.pre, X86.pre]
  | succ l ih =>
    have idx : X86.idx 0x11af88 (l+1) = 0 := by
      have : l = 0 ∨ l = 1 ∨ l = 2 := by omega
      rcases this with rfl | rfl | rfl <;> decide
    have read : X86.upd mem 0x11af88 0x11e550 (p*4096) = mem (p*4096) :=
      by simp [X86.upd, show p*4096 ≠ 0x11af88 by omega]
    rw [X86.pre, X86.pre]
    simp only [idx, Nat.add_zero, read, X86.nextBase, ih (by omega)]

private theorem fill_push (t : X86.MSt) :
    X86.fillPsc {t with mem := X86.upd t.mem 0x11af88 0x11e550} 0x11af88 =
    X86.fillPsc t 0x11af88 := by
  simp only [X86.fillPsc, X86.root, pre_push _ _ 3 (by decide)]
  <;> rfl

variable {ram : BootByteWalk.Bytes} {origin : XSt} {h : Header}
variable {i count : Nat} {bank : Bank} {s y v : S}
variable {u w : Status} {b : Batch} {m j k : Nat}

/-- The fixed projected scheduler cache can be recovered after the CALL. -/
theorem cache (scan : Refill.Scan s u w b j y v) :
    Submit.translated (machine v) (machine v) = Submit.translated (machine y) (machine v) := by
  have eq : X86.fillPsc (Scheduler.arguments .probe (machine v)).m 0x11af88 =
      X86.fillPsc (Scheduler.arguments .probe (machine y)).m 0x11af88 := by
    obtain ⟨c, ax, dx, z, f, _, rfl, rfl⟩ := scan.link
    exact fill_push (Scheduler.arguments .probe (machine (Enroll.point (Submit.saved c) 0x11e541 j ax 0 dx z f))).m
  simp only [Submit.translated, Dispatch.Low.touch, eq]
  obtain ⟨c, ax, dx, z, f, _, rfl, rfl⟩ := scan.link
  rfl

#print axioms cache
end FormLang.Architecture.ServiceResidentWitnessElf.Repeat
