import FormLang.Architecture.ServiceResidentPacket

namespace FormLang.Architecture.ServiceResidentWitnessElf.Issue
open Backend.X64
open Dispatch.Low (touch)
open Scrub.Low (byte)
open Admission (account bankLayout)
open Gate (S)
open Packet (data Code)
open Sys.KResident

/-- The controller uses word-sized comparisons. Establish this on the
actual bank to compare them with the mathematical admission decision. -/
def Words (x : XSt) := ∀ i, i < 16 → fits (account bankLayout x i)

theorem Words.keep {x y} (p : Words x)
    (same : ∀ a, 0x11b800 ≤ a → a < 0x11b900 → y.m.mem a = x.m.mem a) : Words y := by
  intro i hi
  have hold : Admission.Holds (account bankLayout x) x := fun _ _ => rfl
  rw [hold.transport same i hi]
  exact p i hi

theorem Words.frame {x y} (p : Words x) (a : Scheduler.Frame x y) : Words y := by
  apply p.keep
  intro t lo hi
  exact a.keep t (by unfold Scheduler.GP; omega) (by unfold Scheduler.Private; omega)

#print axioms Words.keep
#print axioms Words.frame

end FormLang.Architecture.ServiceResidentWitnessElf.Issue
