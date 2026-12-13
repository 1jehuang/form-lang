import FormLang.Backend.X64DispatchLow

/-! Sequential stack operations on low, identity-translated addresses.
Only the slots actually accessed need permitted cached translations. -/
namespace FormLang.Backend.X64.Dispatch.Low
open Isa

/-- The translation context survives even when a pop changes R15. -/
structure Stable (t v : XSt) : Prop where
  tlb : v.m.tlb = t.m.tlb
  cr3 : v.m.cr3 = t.m.cr3
  cpl : v.m.cpl = t.m.cpl
  smap : v.m.smap = t.m.smap
  ac : v.m.ac = t.m.ac
  pkru : v.m.pkru = t.m.pkru

theorem Stable.hit {t v : XSt} (p : Stable t v) {a w} (h : Hit t.m a w) :
    Hit v.m a w := by
  simpa only [Hit, X86.pcid, X86.allowed, p.tlb, p.cr3, p.cpl, p.smap, p.ac, p.pkru] using h

theorem Stable.trans {t u v : XSt} (p : Stable t u) (q : Stable u v) : Stable t v :=
  ⟨q.tlb.trans p.tlb, q.cr3.trans p.cr3, q.cpl.trans p.cpl,
   q.smap.trans p.smap, q.ac.trans p.ac, q.pkru.trans p.pkru⟩

private theorem pushSlot {r : Nat} {t : XSt} (hr : r ≠ RSP) (h : Hit t.m (t.r RSP - 8) true) :
    let u := exec1 (.push r) t
    u.r RSP = t.r RSP - 8 ∧ (∀ q, q ≠ RSP → u.r q = t.r q) ∧
    u.m.mem = X86.upd t.m.mem (t.r RSP - 8) (t.r r) ∧ Stable t u := by
  let s := t.set RSP (t.r RSP - 8)
  have eq : s.m.reg RSP = t.r RSP - 8 := by change s.r RSP = _; simp [s]
  have val : s.m.reg r = t.r r := by change s.r r = _; simp [s, hr]
  have tr := translate (m := s.m) (a := t.r RSP - 8) (w := true) h
  rw [show exec1 (.push r) t = x86 (.st RSP r) s from rfl]
  simp only [x86, X86.step, eq, tr, val]
  refine ⟨eq, ?_, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
  intro q hq
  change s.r q = _
  simp [s, hq]

private theorem popSlot {r : Nat} {t : XSt} (hr : r ≠ RSP) (h : Hit t.m (t.r RSP) false) :
    let u := exec1 (.pop r) t
    u.r RSP = t.r RSP + 8 ∧ u.r r = t.m.mem (t.r RSP) ∧
    (∀ q, q ≠ RSP → q ≠ r → u.r q = t.r q) ∧ u.m.mem = t.m.mem ∧ Stable t u := by
  have tr := translate (m := t.m) (a := t.m.reg RSP) (w := false) h
  simp only [exec1, x86, X86.step, tr]
  refine ⟨?_, ?_, ?_, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
  · simp
  · simp [XSt.set, XSt.r, X86.upd, hr]
  · intro q hq hn
    simp [XSt.set, XSt.r, X86.upd, hq, hn]

private theorem nextSlot (sp k : Nat) : sp - 8 - 8 * k = sp - 8 * (k + 1) := by omega

/-- Pushing a register list: `rsp` drops by `8 * |L|`, the `k`-th pushed register is at
`rsp - 8 (k+1)`, other registers and memory outside the pushed area are unchanged. -/
theorem pushes : ∀ (L : List Nat) (t : XSt), (∀ r ∈ L, r ≠ RSP) →
    8 * L.length ≤ t.r RSP →
    (∀ k, k < L.length → Hit t.m (t.r RSP - 8 * (k + 1)) true) →
    let t' := execL (L.map .push) t
    (∀ q, t'.r q = if q = RSP then t.r RSP - 8 * L.length else t.r q) ∧
    (∀ k (hk : k < L.length), t'.m.mem (t.r RSP - 8 * (k + 1)) = t.r L[k]) ∧
    (∀ p, p < t.r RSP - 8 * L.length ∨ t.r RSP ≤ p →
      t'.m.mem p = t.m.mem p) ∧ Stable t t'
  | [], t, _, _, _ => by simp [execL]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  | r :: L, t, hL, hs, hits => by
    intro t'
    have hr : r ≠ RSP := hL r (by simp)
    simp only [List.length_cons] at hs
    have e : execL ((r :: L).map .push) t = execL (L.map .push) (exec1 (.push r) t) := rfl
    obtain ⟨r4, rq, hm, st⟩ := pushSlot (t := t) hr (hits 0 (by simp))
    obtain ⟨i1, i2, i3, st'⟩ := pushes L (exec1 (.push r) t) (fun q hq => hL q (by simp [hq]))
      (by rw [r4]; omega) (by
        intro k hk
        rw [r4, nextSlot]
        exact st.hit (hits (k+1) (by simpa)))
    simp only [t', e]
    refine ⟨?_, ?_, ?_, st.trans st'⟩
    · intro q; rw [i1, r4]; split
      · exact nextSlot _ _
      · rename_i hq; exact rq q hq
    · intro k hk
      cases k with
      | zero =>
        rw [i3 _ (by rw [r4]; omega), hm]; simp [X86.upd]
      | succ k =>
        have := i2 k (by simpa using hk)
        rw [r4, rq _ (hL _ (by simp))] at this
        rw [nextSlot] at this
        simpa using this
    · intro p hp'
      simp only [List.length_cons] at hp'
      rw [i3 _ (by rw [r4]; omega), hm, X86.upd, ite_eq_right (by omega)]

/-- Popping a duplicate-free register list. -/
theorem pops : ∀ (L : List Nat) (t : XSt), (∀ r ∈ L, r ≠ RSP) → L.Nodup →
    (∀ k, k < L.length → Hit t.m (t.r RSP + 8 * k) false) →
    let t' := execL (L.map .pop) t
    t'.r RSP = t.r RSP + 8 * L.length ∧
    (∀ k (hk : k < L.length), t'.r L[k] = t.m.mem (t.r RSP + 8 * k)) ∧
    (∀ q, q ≠ RSP → q ∉ L → t'.r q = t.r q) ∧ t'.m.mem = t.m.mem ∧ Stable t t'
  | [], t, _, _, _ => by simp [execL]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  | r :: L, t, hL, hnd, hs => by
    intro t'
    have hr : r ≠ RSP := hL r (by simp)
    have e : execL ((r :: L).map .pop) t = execL (L.map .pop) (exec1 (.pop r) t) := rfl
    obtain ⟨r4, rr, rq, hm, st⟩ := popSlot (t := t) hr (hs 0 (by simp))
    have hnd' := List.nodup_cons.mp hnd
    obtain ⟨i1, i2, i3, i4, st'⟩ := pops L (exec1 (.pop r) t) (fun q hq => hL q (by simp [hq]))
      hnd'.2 (by
        intro k hk
        rw [r4, show t.r RSP + 8 + 8 * k = t.r RSP + 8 * (k + 1) by omega]
        exact st.hit (hs (k+1) (by simpa)))
    simp only [t', e]
    refine ⟨by rw [i1, r4, List.length_cons]; omega, ?_, ?_, by rw [i4, hm], st.trans st'⟩
    · intro k hk
      cases k with
      | zero => simp only [List.getElem_cons_zero]; rw [i3 r hr hnd'.1, rr]; simp
      | succ k =>
        simp only [List.getElem_cons_succ]
        rw [i2 k (by simpa using hk), hm, r4]; exact congrArg _ (by omega)
    · intro q h1 h2
      simp at h2
      rw [i3 q h1 h2.2, rq q h1 h2.1]

end FormLang.Backend.X64.Dispatch.Low
