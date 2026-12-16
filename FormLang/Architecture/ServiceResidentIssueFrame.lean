import FormLang.Architecture.ServiceResidentIssueRun

namespace FormLang.Architecture.ServiceResidentWitnessElf.Issue
open Backend.X64
open Dispatch.Low (touch)
open Scrub.Low (byte)
open Admission (account bankLayout)
open Gate (S)
open Packet (data Code)

/-- Keys outside both spills and the selected owner's two ledger words. -/
def Away (i a : Nat) :=
  a ≠ 0x11af98 ∧ a ≠ 0x11afa0 ∧ a ≠ 0x11b800 + 16*i ∧ a ≠ 0x11b808 + 16*i

private theorem preserve {i n s t} (p : Trail i n s t) (observe : S → Nat)
    (same : ∀ (s : S) op k, Permit i s.cpu op → observe (act op k s) = observe s) :
    observe t = observe s := by
  induction n generalizing s with
  | zero => rw [show s = t from p]
  | succ n ih =>
    obtain ⟨ok,u,hu,rest⟩ := p
    rw [ih rest]
    unfold step at hu
    split at hu
    · contradiction
    cases hf : fetch s.cpu.m.mem s.pc with
    | none => rw [hf] at hu; contradiction
    | some pair =>
      obtain ⟨op,k⟩ := pair
      rw [hf] at hu
      change some (act op k s) = some u at hu
      cases hu
      exact same s op k (ok.permit hf)

theorem Trail.keep {i n s t} (p : Trail i n s t) :
    ∀ a, Away i a → t.cpu.m.mem a = s.cpu.m.mem a := by
  intro a ha
  apply preserve p (fun u => u.cpu.m.mem a)
  intro u op k hp
  cases op <;> first | rfl | skip
  all_goals
    simp only [Permit] at hp
    simp only [act, put, XSt.setM, X86.upd, hp, ha.1, ha.2.1, ha.2.2.1, ha.2.2.2]
    <;> rfl

theorem Trail.regs {i n s t} (p : Trail i n s t) :
    ∀ r, r ≠ 0 → r ≠ 1 → r ≠ 2 → r ≠ 6 → r ≠ 7 → r ≠ 8 → r ≠ 9 →
      t.cpu.r r = s.cpu.r r := by
  intro r h0 h1 h2 h6 h7 h8 h9
  apply preserve p (fun u => u.cpu.r r)
  intro u op k _
  cases op <;> simp only [act, get, Packet.readByte, XSt.set, XSt.r, X86.upd,
    h0, h1, h2, h6, h7, h8, h9] <;> rfl

#print axioms Trail.keep
#print axioms Trail.regs

end FormLang.Architecture.ServiceResidentWitnessElf.Issue
