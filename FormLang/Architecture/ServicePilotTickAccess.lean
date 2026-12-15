import FormLang.Architecture.ServicePilotTickPages
import FormLang.Architecture.ServicePilotTickUser
import FormLang.Architecture.ServicePilotInvokeSafety

namespace FormLang.Architecture.ServicePilotTickAccess
open Backend.X64 Sys.KBootPages ServicePilotInvokeSafety
open ServicePilotWitnessElf (pilot pilot_pages)

private theorem pending {q g y pc len op x} (c : Checked q g y pc len op)
    (a : ServicePilotTickUser.Agrees y x) : attempt x op = attempt y op := by
  cases op <;> try rfl
  all_goals try contradiction
  case ld d r =>
    obtain ⟨_, read⟩ := c
    rw [attempt, attempt, a.regs r (by rw [read.site.2]; decide)]
  all_goals rw [attempt, attempt, a.regs RSP (by decide)]

/-- Ownership includes the stack frame, but the next virtual page after data
has no present leaf in the checked image. -/
private theorem gap {v p : Nat} (lo : 0x202000 ≤ v) (hi : v < 0x203000)
    (w : Walk pilot (jobCR3 pilot .a / 4096) .read v p) : False := by
  have cert := pilot_pages
  simp only [accept, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at cert
  have tab := checked cert.1 .a
  have a : entry pilot 259 0 = 260*4096+7 := tab 0 (by decide) 0 (by decide)
  have b : entry pilot 260 0 = 261*4096+7 := tab 1 (by decide) 0 (by decide)
  have c : entry pilot 261 1 = 262*4096+7 := tab 2 (by decide) 1 (by decide)
  have d : entry pilot 262 2 = 0 := tab 3 (by decide) 2 (by decide)
  rw [cert.2 .a (by simp), Nat.mul_div_cancel _ (by decide)] at w
  simp [Walk, show index v 39 = 0 by unfold index; omega,
    show index v 30 = 0 by unfold index; omega, show index v 21 = 1 by unfold index; omega,
    show index v 12 = 2 by unfold index; omega, root, a, b, c, d, pfn, permit] at w

private theorem stack {x y : XSt} {wr v} (h : BootCacheWalk.Ready pilot .a x.m)
    (empty : x.m.tlb = fun _ _ => none) (key : x.m.pkru = 0)
    (s : ServicePilotInvokeStack.Slot y wr v) : Private x wr v 8 := by
  refine ⟨rfl, s.aligned.1, _, s.aligned.2, ?_⟩
  intro i hi
  have b := s.bytes i hi
  have bounds := s.virtual
  refine ⟨b.own, b.isolated, ?_⟩
  rw [ServicePilotTickPages.stack h empty key (by omega) (by omega)]
  simp only [Guest.Low.Wrapper.stackPA, Guest.Low.Wrapper.pageVA, root]
  exact congrArg some (by omega)

theorem transfer {q g y pc len op x} (c : Checked q g y pc len op)
    (a : ServicePilotTickUser.Agrees y x) (h : BootCacheWalk.Ready pilot .a x.m)
    (empty : x.m.tlb = fun _ _ => none) (key : x.m.pkru = 0) :
    attempt x op = attempt y op ∧ ∀ {wr v width}, attempt x op = some (wr,v,width) →
      Private x wr v width := by
  have eq := pending c a
  refine ⟨eq, ?_⟩
  intro wr v width hit
  rw [eq] at hit
  cases op <;> try contradiction
  case push => cases hit; exact stack h empty key c.access
  case pop => cases hit; exact stack h empty key c.access
  case ret => cases hit; exact stack h empty key c.access
  case ld =>
    cases hit
    obtain ⟨j, r⟩ := c
    have bound : 8*j+7 < 4096 := by
      have last := r.bytes 7 (by decide)
      have own := last.own.1
      simp only [privateByte, root] at own
      have walk := (last.image _).mpr rfl
      rw [r.address] at walk
      apply Nat.lt_of_not_ge
      intro bad
      exact gap (by omega) (by omega) walk
    refine ⟨rfl, r.aligned.1, _, r.aligned.2, ?_⟩
    intro i hi
    have b := r.bytes i hi
    refine ⟨b.own.1, b.own.2, ?_⟩
    rw [r.address, ServicePilotTickPages.data h empty key (by omega) (by omega)]
    exact congrArg some (by omega)

#print axioms transfer
end FormLang.Architecture.ServicePilotTickAccess
