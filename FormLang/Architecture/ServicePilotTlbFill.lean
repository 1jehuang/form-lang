import FormLang.Architecture.ServicePilotXlateChain

/-!
Generic cache-fill lemma: a supervisor read that misses the TLB and walks to an
identity-mapped supervisor leaf leaves the TLB in a state where
`Backend.X64.Dispatch.Low.Hit` holds for that address. This is the step that
turns a page-walk fact into the `Hit` premises used by the pilot handler proofs
(`ServicePilotEarlyPath.Pre.vec`, `BootInterrupt.Context`).
-/

namespace FormLang.Architecture.ServicePilotTlbFill
open X86

/-- After a read miss on `va` whose walk yields an identity-mapped supervisor
leaf allowed for the current mode, the filled TLB hits `va` for reads. -/
theorem fill_hit (s : MSt) (va : Nat) (lo : va < KBASE)
    (miss : hitOk s va false = false) (L : Leaf)
    (hw : (walkFrom s va).1 = some L) (hu : L.u = false)
    (al : L.frame % 4096 = 0) (lt : L.frame < 2^52)
    (ident : L.frame + va % 4096 = va)
    (ok : allowed s false L.w L.u L.pk = true) :
    Backend.X64.Dispatch.Low.Hit { s with tlb := (xlate s va false).2.1 } va false := by
  have klo : ¬ KBASE ≤ va := by omega
  have none1 : s.tlb (pcid s) (vpn va) = none ∧ s.tlb GTAG (vpn va) = none := by
    simp only [hitOk, look] at miss
    split at miss
    · simp at miss
    · rename_i h
      cases h1 : s.tlb (pcid s) (vpn va) with
      | some f => simp [h1] at h
      | none => simp [h1] at h ⊢; exact h
  obtain ⟨efr, eu⟩ := ServicePilotXlateChain.enc_facts L
    (false || dBit ((walkFrom s va).2.2 L.addr)) al lt hu
  refine ⟨lo, X86.enc L (false || dBit ((walkFrom s va).2.2 L.addr)), ?_, rfl, ?_, ?_⟩
  · simp only [xlate, klo, ite_false, miss, Bool.false_eq_true, xmiss, hw, ok, ite_true, look]
    have pe : ∀ t : Nat → Nat → Option Nat, pcid { s with tlb := t } = pcid s := fun _ => rfl
    simp only [pe]
    cases hg : L.g
    · simp
    · have pq : pcid s < 4096 := Nat.mod_lt _ (by decide)
      have : pcid s ≠ GTAG := by unfold GTAG; omega
      simp [this, none1.1]
  · simp only [Bool.false_or] at *
    rw [eu]
    simp only [allowed, hu] at ok ⊢
    simpa using ok
  · simp only [Bool.false_or] at efr ⊢; rw [efr]; exact ident

end FormLang.Architecture.ServicePilotTlbFill
