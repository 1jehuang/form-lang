import FormLang.Architecture.ServicePilotActiveOnly

namespace FormLang.Architecture.ServicePilotTickTag
open Backend.X64 X86
open ServicePilotWitnessElf (pilot)
open BootCacheWalk (Ready)
open ServicePilotTlbKeep (step_cr3)

private theorem translate {s : MSt} (h : Ready pilot .a s) (va : Nat) (wr : Bool) :
    ∀ tag : Nat, tag ≠ pcid s → (xlate s va wr).2.1 tag = s.tlb tag := by
  intro tag ne
  unfold xlate
  split
  · rfl
  split
  · rfl
  exact ServicePilotActiveOnly.xmiss_inactive h.live h.psc va wr tag ne

private theorem load (s : MSt) (rd ra : Nat)
    (tr : ∀ tag : Nat, tag ≠ pcid s → (xlate s (s.reg ra) false).2.1 tag = s.tlb tag) :
    (step (.ld rd ra) s).1.cr3 = s.cr3 ∧ ∀ tag : Nat, tag ≠ pcid s →
      (step (.ld rd ra) s).1.tlb tag = s.tlb tag := by
  refine ⟨step_cr3 (i := .ld rd ra) trivial s, ?_⟩
  simp only [step]
  generalize xlate s (s.reg ra) false = r at tr ⊢
  rcases r with ⟨_ | _, tl, cost, mem⟩ <;> exact tr

private theorem store (s : MSt) (ra rs : Nat)
    (tr : ∀ tag : Nat, tag ≠ pcid s → (xlate s (s.reg ra) true).2.1 tag = s.tlb tag) :
    (step (.st ra rs) s).1.cr3 = s.cr3 ∧ ∀ tag : Nat, tag ≠ pcid s →
      (step (.st ra rs) s).1.tlb tag = s.tlb tag := by
  refine ⟨step_cr3 (i := .st ra rs) trivial s, ?_⟩
  simp only [step]
  generalize xlate s (s.reg ra) true = r at tr ⊢
  rcases r with ⟨_ | _, tl, cost, mem⟩ <;> exact tr

/-- Even faulting accesses preserve the root and every inactive translation tag. -/
theorem control {x : XSt} (h : Ready pilot .a x.m) (i : XInstr) :
    (exec1 i x).m.cr3 = x.m.cr3 ∧ ∀ tag : Nat, tag ≠ pcid x.m →
      (exec1 i x).m.tlb tag = x.m.tlb tag := by
  cases i with
  | ld rd ra => exact load x.m rd ra (translate h (x.r ra) false)
  | st ra rs => exact store x.m ra rs (translate h (x.r ra) true)
  | push r =>
    let y := x.set RSP (x.r RSP - 8)
    exact store y.m RSP r (translate h (y.r RSP) true)
  | pop r => exact load x.m r RSP (translate h (x.r RSP) false)
  | cmovb => simp only [exec1]; split <;> exact ⟨rfl, fun _ _ => rfl⟩
  | ldz k rd ra =>
    have tr := translate h (x.r ra) false
    simp only [exec1, subLd]
    generalize xlate x.m (x.r ra) false = r at tr ⊢
    rcases r with ⟨_ | _, tl, cost, mem⟩ <;> exact ⟨rfl, tr⟩
  | stn k ra rs =>
    have tr := translate h (x.r ra) true
    simp only [exec1, subSt]
    generalize xlate x.m (x.r ra) true = r at tr ⊢
    rcases r with ⟨_ | _, tl, cost, mem⟩ <;> exact ⟨rfl, tr⟩
  | _ => exact ⟨rfl, fun _ _ => rfl⟩

end FormLang.Architecture.ServicePilotTickTag
