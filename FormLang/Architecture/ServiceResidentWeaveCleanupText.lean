import FormLang.Architecture.ServiceResidentBurst

namespace FormLang.Architecture.ServiceResidentWitnessElf.Weave
open Backend.X64
open ServicePilotLiveDecode (bytes)

variable {x y : XSt}

theorem text (code : ServiceResidentWipe.Scrub.Text (bytes x))
    (low : ∀ p, 0x100000 ≤ p → p < 0x101000 → y.m.mem p = x.m.mem p)
    (high : ∀ p, 0x11e000 ≤ p → p < 0x11f000 → y.m.mem p = x.m.mem p) :
    ServiceResidentWipe.Scrub.Text (bytes y) := by
  have block (a k lo hi : Nat)
      (same : ∀ p, lo ≤ p → p < hi → y.m.mem p = x.m.mem p)
      (inside : ∀ i : Fin k, let p := a + i.val; lo ≤ p - p % 8 ∧ p - p % 8 < hi) :
      ServiceLoader.block (bytes y) a k = ServiceLoader.block (bytes x) a k := by
    unfold ServiceLoader.block
    apply congrArg List.ofFn
    funext i
    change ServicePlatformInitBytes.byte y (a + i.val) = ServicePlatformInitBytes.byte x (a + i.val)
    unfold ServicePlatformInitBytes.byte
    rw [same _ (inside i).1 (inside i).2]
  refine ⟨(block _ _ _ _ low ?_).trans code.route, (block _ _ _ _ low ?_).trans code.entry,
    (block _ _ _ _ high ?_).trans code.wipe⟩
  all_goals intro i; dsimp; omega

theorem ledger {nonce bank} {item : Sys.KResident.Entry} (hi : item.frame.owner < 16)
    (paid : ServiceResident.Debit nonce bank item x)
    (same : ∀ p, 0x11b020 ≤ p → p < 0x800000 → y.m.mem p = x.m.mem p) :
    ServiceResident.Debit nonce bank item y := by
  have held : Admission.Holds bank y := paid.bank.transport fun p lo top =>
    same p (by omega) (by omega)
  exact ⟨held, (held _ hi).trans ((paid.bank _ hi).symm.trans paid.owner),
    by rw [same _ (by decide) (by decide), paid.serial],
    (same _ (by decide) (by decide)).trans paid.boot⟩

#print axioms text
#print axioms ledger
end FormLang.Architecture.ServiceResidentWitnessElf.Weave
