import FormLang.Architecture.ServiceResidentIssuePolicy
import FormLang.Architecture.ServiceResidentPacket

namespace FormLang.Architecture.ServiceResidentWitnessElf.Issue
open Backend.X64
open Dispatch.Low (touch)
open Scrub.Low (byte)
open Admission (account bankLayout)
open Gate (S)
open Packet (data Code)
open ServiceResidentStage

/-- Fixed resident word projection, excluding only the two caller spills. -/
def Mirrors (x y : XSt) := ∀ a, a ≠ 0x11af98 → a ≠ 0x11afa0 → y.m.mem a = x.m.mem a

theorem held {x y s} (m : Mirrors x y) (h : Admission.Holds s x) : Admission.Holds s y :=
  h.transport fun a lo _ => m a (by omega) (by omega)

theorem prepared {x y} (m : Mirrors x y) (sp : y.r RSP = x.r RSP) (h : Ready x) : Ready y :=
  h.transport sp fun a hi => m a (by omega) (by omega)

theorem staging {x y i q} (m : Mirrors x y) (cx : y.r 1 = x.r 1) (u : y.r 10 = x.r 10)
    (v : y.r 11 = x.r 11) (h : Paid i q x) : Paid i q y := by
  have keep (a : Nat) (lo : 0x11c100 ≤ a) : byte y a = byte x a := by
    rw [byte, byte, m _ (by unfold cell; omega) (by unfold cell; omega)]
  refine ⟨u.trans h.test, v.trans h.len, cx.trans h.packet, h.slot, h.small, ?_, ?_⟩
  · rw [cx, keep _ (by rw [h.packet]; omega), h.arg]
  · intro j hj
    rw [cx, keep _ (by rw [h.packet]; omega), h.code j hj]

private theorem update {p q : Prime.Mem} {a : Nat} (h : p a = q a) (b w : Nat) :
    X86.upd p b w a = X86.upd q b w a := by
  simp only [X86.upd, h]

theorem same {x y : XSt} {i : Nat}
    (m : y.m.mem = writes (spill x.m.mem i) i (account bankLayout x i) (Admission.choose x i)) :
    Mirrors (Admission.issue x i) y := by
  intro a h k
  have base : spill x.m.mem i a = x.m.mem a := by simp [spill, X86.upd, h, k]
  rw [m]
  change _ = (Admission.debit bankLayout x i (Admission.choose x i)).m.mem a
  rw [← debit]
  cases Admission.choose x i with
  | reject => exact base
  | cancel => exact update base _ _
  | run q => exact update (update base _ _) _ _

#print axioms held
#print axioms prepared
#print axioms staging
#print axioms same

end FormLang.Architecture.ServiceResidentWitnessElf.Issue
