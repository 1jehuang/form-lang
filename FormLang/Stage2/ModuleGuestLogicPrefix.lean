import FormLang.Stage2.ModuleGuestLogicScript
import FormLang.Stage2.ModuleGuestLogicFrame

/-! Execute `proof_space` and `prefix`. In particular a bare `use` at the
end or a longer identifier starting with those three letters is a tactic,
not a lookup. The saved proof pointer starts after leading whitespace. -/
namespace FormLang.Stage2.ModuleGuest.Expansion
open ProofJobs ProofSource SelfHost SelfHost.Stage1

structure Slice (s : St) (r : Fin 23) (xs : Cells) : Prop where
  data : At s.mem (s.regs r) xs
  lo : 8500000 ≤ s.regs r
  stop : s.regs r + xs.length = s.regs R.stop

variable {s t : St} {xs ys : Cells} {c : Nat}

private structure Spaces (s t : St) (xs : Cells) : Prop where
  run : Run B.proof_space s B.prefix t
  mem : t.mem = s.mem
  regs : ∀ i, i ≠ R.p → t.regs i = s.regs i
  slice : Slice t R.p (strip xs)

private theorem spaces (src : Slice s R.p xs) (ne : strip xs ≠ []) : ∃ t, Spaces s t xs := by
  induction xs generalizing s with
  | nil => exact False.elim (ne rfl)
  | cons c xs ih =>
    obtain ⟨hd,tl⟩ := At_cons.mp src.data
    have stop := src.stop
    rw [List.length_cons] at stop
    have live : ¬ s.regs R.p ≥ s.regs R.stop := by omega
    by_cases small : c ≤ 32
    · have eq : strip (c :: xs) = strip xs := by simp [strip,space,small]
      let u := setReg s R.p (s.regs R.p + 1)
      have step : Run B.proof_space s B.proof_space u :=
        .no (decide_eq_false live) (.no (decide_eq_false
          (show ¬ s.mem (s.regs R.p) > 32 by omega)) (.assign (.jump .refl)))
      have rest : Slice u R.p xs := ⟨tl,Nat.le.step src.lo,
        by change s.regs R.p + 1 + xs.length = s.regs R.stop; omega⟩
      obtain ⟨t,h⟩ := ih rest (by rwa [eq] at ne)
      exact ⟨t,step.trans h.run,h.mem,fun i k => (h.regs i k).trans (ite_eq_right k),
        by rw [eq]; exact h.slice⟩
    · have eq : strip (c :: xs) = c :: xs := by simp [strip,space,small]
      exact ⟨s,.no (decide_eq_false live) (.yes (decide_eq_true
        (show s.mem (s.regs R.p) > 32 by omega)) .refl),rfl,fun _ _ => rfl,by rwa [eq]⟩

private theorem found (src : Slice s R.p xs) (len : s.regs R.p + 3 < s.regs R.stop)
    (u : s.mem (s.regs R.p) = 117) (a : s.mem (s.regs R.p + 1) = 115)
    (e : s.mem (s.regs R.p + 2) = 101) (sep : s.mem (s.regs R.p + 3) ≤ 32) : HasUse xs := by
  have stop := src.stop
  have data := src.data
  match xs with
  | [] | [_] | [_,_] | [_,_,_] => simp at stop; omega
  | x :: y :: z :: c :: cs =>
    simp only [At_cons] at data
    obtain ⟨hx,hy,hz,hc,_⟩ := data
    change s.mem (s.regs R.p + 2) = z at hz
    change s.mem (s.regs R.p + 3) = c at hc
    exact ⟨c,cs,by rw [←hx,←hy,←hz,u,a,e],by rwa [←hc]⟩

private theorem miss (src : Slice s R.p xs) (no : ¬HasUse xs) :
    Run B.prefix s B.goal (setReg s R.proof (s.regs R.p)) := by
  refine .assign ?_
  by_cases short : s.regs R.p + 3 ≥ s.regs R.stop
  · exact .yes (decide_eq_true short) .refl
  refine .no (decide_eq_false short) ?_
  by_cases u : s.mem (s.regs R.p) ≠ 117
  · exact .yes (decide_eq_true u) .refl
  refine .no (decide_eq_false u) ?_
  by_cases a : s.mem (s.regs R.p + 1) ≠ 115
  · exact .yes (decide_eq_true a) .refl
  refine .no (decide_eq_false a) ?_
  by_cases e : s.mem (s.regs R.p + 2) ≠ 101
  · exact .yes (decide_eq_true e) .refl
  have big : s.mem (s.regs R.p + 3) > 32 := Nat.lt_of_not_ge fun small =>
    no (found src (Nat.lt_of_not_ge short) (Decidable.not_not.mp u)
      (Decidable.not_not.mp a) (Decidable.not_not.mp e) small)
  exact .no (decide_eq_false e) (.yes (decide_eq_true big) .refl)

theorem end_uses (src : Slice s R.p xs) (eq : strip xs = ys) (ne : ys ≠ []) (no : ¬HasUse ys) :
    ∃ t, Run B.proof_space s B.goal t ∧ Emit s t [] ∧ t.regs R.uses = s.regs R.uses ∧
      Slice t R.proof ys := by
  subst ys
  obtain ⟨u,h⟩ := spaces src ne
  let t := setReg u R.proof (u.regs R.p)
  have fixed : Fixed s t := by
    constructor <;> exact h.regs _ (by decide)
  exact ⟨t,h.run.trans (miss h.slice no),⟨fixed,Wrote.nil h.mem,h.regs _ (by decide)⟩,
    h.regs _ (by decide),h.slice.data,h.slice.lo,h.slice.stop⟩

structure Ready (s t : St) (xs : Cells) : Prop where
  run : Run B.proof_space s B.name_space t
  mem : t.mem = s.mem
  fixed : Fixed s t
  out : t.regs R.out = s.regs R.out
  uses : t.regs R.uses = s.regs R.uses
  cut : t.regs R.cut = s.regs R.cut
  arg : t.regs R.arg = 1
  slice : Slice t R.p xs

theorem begin_use (src : Slice s R.p xs) (eq : strip xs = 117 :: 115 :: 101 :: c :: ys)
    (small : c ≤ 32) : ∃ t, Ready s t (c :: ys) := by
  obtain ⟨u,h⟩ := spaces src (by rw [eq]; simp)
  have data := h.slice.data
  have stop := h.slice.stop
  rw [eq] at data stop
  simp only [List.length_cons] at stop
  obtain ⟨hu,data⟩ := At_cons.mp data
  obtain ⟨ha,data⟩ := At_cons.mp data
  obtain ⟨he,rest⟩ := At_cons.mp data
  have sep : ¬u.mem (u.regs R.p + 3) > 32 := by rw [(At_cons.mp rest).1]; omega
  have room : ¬u.regs R.p + 3 ≥ u.regs R.stop := by omega
  let t := setReg (setReg (setReg u R.proof (u.regs R.p)) R.p (u.regs R.p + 3)) R.arg 1
  have hit : Run B.prefix u B.name_space t :=
    .assign (.no (decide_eq_false room) (.no (decide_eq_false (not_not_intro hu))
      (.no (decide_eq_false (not_not_intro ha)) (.no (decide_eq_false (not_not_intro he))
        (.no (decide_eq_false sep) (.assign (.assign (.jump .refl))))))))
  refine ⟨t,h.run.trans hit,h.mem,?_,h.regs _ (by decide),h.regs _ (by decide),
    h.regs _ (by decide),rfl,rest,Nat.le_trans h.slice.lo (Nat.le_add_right _ _),?_⟩
  · constructor <;> exact h.regs _ (by decide)
  · change u.regs R.p + 3 + (c :: ys).length = u.regs R.stop
    rw [List.length_cons]; omega

end FormLang.Stage2.ModuleGuest.Expansion
