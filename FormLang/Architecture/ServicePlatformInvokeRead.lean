import FormLang.Architecture.ServicePlatformInvokeStep
import FormLang.Backend.X64GuestAccess

namespace FormLang.Architecture.ServicePlatformInvokeRead
open Backend.X64 BootByteWalk ServicePlatformInvokeStep
open Guest.Low.Wrapper (stackPA pageVA stack_translate)
open Placement (dataPA frame_bytes)

theorem load {x m b q d a j} (h : Live x m) (input : PairedService.Input b .a q)
    (r : Guest.Access.Read b .a q 10 x d a j) : Effect (.ld d a) x m := by
  have small : 24 + 8*j < 4096 := by have := input.len; have := r.index; omega
  have rd := (ServicePlatformShimData.read h.tables .a (24 + 8*j) h.root h.cpl h.pk
    small (by omega)).1
  rw [← Nat.add_assoc, ← r.address, ← Nat.add_assoc, h.marks.data] at rd
  have same := set_eq (exec1 (.ld d a) x) d
    ((h.words (dataPA .a + 24 + 8*j) (by unfold dataPA; omega)).trans
      (r.word.trans r.result.symm))
  refine ⟨m, ?_, ?_, fun _ _ => rfl⟩
  · simp [act, rd, same]
  · have tr := r.translation
    unfold XSt.r at tr
    simp only [exec1, x86, X86.step, tr]
    exact ⟨h.tables, h.marks, h.text, h.root, h.cpl, h.pk, h.hit, h.words⟩

theorem pop {x m r} (h : Live x m) (nr : r ≠ RSP) (lo : 0x204fc8 ≤ x.r RSP)
    (hi : x.r RSP < 0x204ff8) (al : x.r RSP % 8 = 0) : Effect (.pop r) x m := by
  have bound : x.r RSP < 0x205000 := by omega
  have rd := ServicePlatformInvokeStack.read h.tables h.root h.cpl h.pk lo bound al h.marks.stack
  have tr := stack_translate (v := x.m.reg RSP) h.hit ((frame_bytes _).mpr ⟨lo,bound⟩) false
  have same : (exec1 (.pop r) x).set r (word m (stackPA .a (x.r RSP))) = exec1 (.pop r) x := by
    apply set_eq
    rw [h.words _ (by unfold stackPA pageVA; omega)]
    simp [exec1, x86, X86.step, tr, XSt.set, XSt.r, X86.upd, nr]
  refine ⟨m, ?_, ?_, fun _ _ => rfl⟩
  · simp [act, guard, nr, rd, same]
  · simp only [exec1, x86, X86.step, tr]
    exact ⟨h.tables, h.marks, h.text, h.root, h.cpl, h.pk, h.hit, h.words⟩

#print axioms load
#print axioms pop
end FormLang.Architecture.ServicePlatformInvokeRead
