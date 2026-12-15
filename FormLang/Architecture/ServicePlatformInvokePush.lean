import FormLang.Architecture.ServicePlatformInvokeStep

namespace FormLang.Architecture.ServicePlatformInvokePush
open Backend.X64 Guest.Low.Wrapper ServicePlatformInvokeStep
open BootByteWalk hiding put
open ServicePlatformFirstWrites (put readback off)

private theorem words {x m} {t : Sys.KBootPages.Tenant} (h : Live x m t) (a v : Nat) (aligned : a % 8 = 0)
    (small : v < W) (p : Nat) (hp : p % 8 = 0) :
    word (put m a v) p = X86.upd x.m.mem a v p := by
  by_cases eq : p = a
  · subst p
    rw [readback, Nat.mod_eq_of_lt small]
    simp [X86.upd]
  have frame (j n : Nat) (sep : j+n ≤ a ∨ a+8 ≤ j) :
      readLE (put m a v) j n = readLE m j n := by
    induction n generalizing j with
    | zero => rfl
    | succ n ih =>
      rw [readLE, readLE.eq_2 m j n, off m a v j (by omega), ih _ (by omega)]
  simp only [X86.upd, eq, ite_false]
  rw [← h.words p hp, word, frame p 8 (by omega)]
  rfl

theorem push {x m r} {t : Sys.KBootPages.Tenant} (h : Live x m t) (nr : r ≠ RSP) (small : x.r r < W)
    (lo : 0x204fc8 ≤ x.r RSP - 8) (hi : x.r RSP - 8 < 0x204ff8)
    (al : (x.r RSP - 8)%8 = 0) : Effect (.push r) x m t := by
  let a := stackPA t (x.r RSP - 8)
  have addr : a = (Sys.KBootPages.root t + 5) * 4096 + (x.r RSP - 8 - 0x204000) := rfl
  have keep : Keeps m (put m a (x.r r)) t := by
    intro j sep
    unfold Guest.Shim.slotPA at sep
    exact off m a _ j (by omega)
  refine ⟨put m a (x.r r), ?_, ?_, keep⟩
  · have wr := ServicePlatformInvokeStack.write_at t h.tables h.root h.cpl h.pk lo (by omega) al
      h.marks.tagged (x.r r)
    simp [act, guard, nr, show 8 ≤ x.r RSP by omega, wr, a]
  let s := x.set RSP (x.r RSP - 8)
  have eq : s.m.reg RSP = x.r RSP - 8 := by change s.r RSP = _; simp [s]
  have val : s.m.reg r = x.r r := by change s.r r = _; simp [s, nr]
  have tr := stack_translate (m := s.m) (v := x.r RSP - 8) h.hit
    ((Placement.frame_bytes _).mpr ⟨lo, by omega⟩) true
  rw [show exec1 (.push r) x = x86 (.st RSP r) s from rfl]
  simp only [x86, X86.step, eq, tr, val]
  refine ⟨h.tables.write a _ (by cases t <;> simp [Sys.KBootPages.root] at addr <;> omega),
    h.marks.put_at a _ (by omega), ?_,
    h.root, h.cpl, h.pk, h.hit, words h a _ (by omega) small⟩
  intro j low high
  rw [keep j (by unfold Guest.Shim.slotPA; omega), h.text j low high]

#print axioms push
end FormLang.Architecture.ServicePlatformInvokePush
