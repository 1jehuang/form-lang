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

/-- Each queried byte maps to the same physical byte as in the original
run. Only the actual word-start translation contributes the next TLB. -/
structure Target (y x : XSt) (wr : Bool) (v width : Nat) : Prop where
  safe : Private x wr v width
  low : v < X86.KBASE
  paired : ∀ i < 8, (X86.xlate x.m (v+i) wr).1 = (X86.xlate y.m (v+i) wr).1
  cache : ServicePilotTickPages.Valid (X86.xlate x.m v wr).2.1

variable {y x : XSt} {wr : Bool} {v width : Nat}

theorem Target.both (t : Target y x wr v width) :
    ∃ p, privateByte .a p ∧ (X86.xlate y.m v wr).1 = some p ∧ (X86.xlate x.m v wr).1 = some p := by
  obtain ⟨p, -, tr⟩ := t.safe.translated
  obtain ⟨own, -, hit⟩ := tr 0 (by decide)
  exact ⟨p, own, (t.paired 0 (by decide)).symm.trans hit, hit⟩

private theorem target (s : Private y wr v width) (lo : v < X86.KBASE)
    (matchBytes : ∀ i < 8, (X86.xlate x.m (v+i) wr).1 = (X86.xlate y.m (v+i) wr).1 ∧
      ServicePilotTickPages.Valid (X86.xlate x.m (v+i) wr).2.1) : Target y x wr v width := by
  refine ⟨⟨s.quad, s.aligned, ?_⟩, lo, fun i hi => (matchBytes i hi).1,
    (matchBytes 0 (by decide)).2⟩
  obtain ⟨p, aligned, tr⟩ := s.translated
  refine ⟨p, aligned, ?_⟩
  intro i hi
  rw [(matchBytes i hi).1]
  exact tr i hi

open ServicePilotTickPages (Valid stack_cached data_cached)

private theorem stack (s : Private y wr v 8) (h : BootCacheWalk.Ready pilot .a x.m)
    (ok : Valid x.m.tlb) (key : x.m.pkru = 0)
    (slot : ServicePilotInvokeStack.Slot y wr v) : Target y x wr v 8 := by
  have bounds := slot.virtual
  apply target s (by unfold X86.KBASE; omega)
  intro i hi
  obtain ⟨hit, cache⟩ := stack_cached h ok key (v := v+i) (by omega) (by omega) wr
  refine ⟨?_, cache⟩
  rw [hit, (slot.bytes i hi).live]
  simp only [Guest.Low.Wrapper.stackPA, Guest.Low.Wrapper.pageVA, root]
  exact congrArg some (by omega)

theorem cached {q g pc len op} (c : Checked q g y pc len op)
    (a : ServicePilotTickUser.Agrees y x) (h : BootCacheWalk.Ready pilot .a x.m)
    (ok : Valid x.m.tlb) (key : x.m.pkru = 0) :
    attempt x op = attempt y op ∧ ∀ {wr v width}, attempt y op = some (wr,v,width) →
      Target y x wr v width := by
  refine ⟨pending c a, ?_⟩
  intro wr v width hit
  have s := c.safe hit
  cases op <;> try contradiction
  case push => cases hit; exact stack s h ok key c.access
  case pop => cases hit; exact stack s h ok key c.access
  case ret => cases hit; exact stack s h ok key c.access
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
    apply target s (by rw [r.address]; unfold X86.KBASE; omega)
    intro i hi
    rw [show (X86.xlate y.m _ false).1 = _ from congrArg Prod.fst (r.bytes i hi).live,
      r.address]
    obtain ⟨tr, cache⟩ := data_cached h ok key (v := 0x201000+8*j+i) (by omega) (by omega) false
    exact ⟨tr.trans (congrArg some (by omega)), cache⟩

theorem transfer {q g y pc len op x} (c : Checked q g y pc len op)
    (a : ServicePilotTickUser.Agrees y x) (h : BootCacheWalk.Ready pilot .a x.m)
    (empty : x.m.tlb = fun _ _ => none) (key : x.m.pkru = 0) :
    attempt x op = attempt y op ∧ ∀ {wr v width}, attempt x op = some (wr,v,width) →
      Private x wr v width := by
  obtain ⟨eq, tr⟩ := cached c a h (by rw [empty]; exact ServicePilotTickPages.cold) key
  exact ⟨eq, fun hit => (tr (eq.symm.trans hit)).safe⟩

#print axioms cached
#print axioms transfer
end FormLang.Architecture.ServicePilotTickAccess
