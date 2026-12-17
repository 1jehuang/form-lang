import FormLang.Stage2.SimdGuestSafetyPatch

/-! Every reachable vector operation passes real source guards before
using its fields as indices. A multiword operation revisits `validate`
only after advancing both the source pointer and the old PC. -/
namespace FormLang.Stage2.SimdGuest.Safety

variable {s : St} {base : Nat}

private theorem validate {s : St} (loop : Loop s) (floor : base ≤ s.regs R.pc)
    (room : s.regs R.rv + s.regs R.width ≤ s.regs R.end) (kind : Kind s)
    (i : s.regs R.i < s.regs R.width) (width : s.regs R.width ≤ 26) (out : Emits base) :
    Guard B.validate s := by
  have src := loop.src
  have pc := loop.pc
  have rv := loop.rv
  have table := loop.1.table_hi
  refine .check (by simd_bounds) ?_
  intro hit
  have active : Active base s := ⟨loop,floor,Nat.le_of_not_lt (of_decide_eq_false hit)⟩
  iterate 6 refine .skip (by simd_bounds) ?_
  refine .assign (by simd_bounds) (.branch (l := .patch) ⟨trivial,trivial⟩
    (fun _ => patch ⟨active,room⟩ out kind) ?_)
  intro miss
  have ne : s.regs R.i + 1 ≠ s.regs R.width := of_decide_eq_false miss
  let t := setReg s R.i (s.regs R.i + 1)
  let u := advanceOld t
  have now : Active base t := active
  obtain ⟨next,larger⟩ := now.advance
  let a := 8900000 + (s.regs R.pc + 1)
  have low : a < 8950000 := by unfold a; omega
  refine .assign (by simd_bounds) (.assign (by simd_bounds) (.store (by simd_bounds)
    (.jump (l := .validate) ?_)))
  have more : s.regs R.i + 1 < s.regs R.width := by omega
  exact validate (s := store u a 0) (next.put (.inl low)) larger room kind more width out
termination_by s.regs R.width - s.regs R.i
decreasing_by
  change s.regs R.width - (s.regs R.i + 1) < _
  omega

private theorem span (h : Active base s) (out : Emits base) (kind : Kind s)
    (pos : 0 < s.regs R.width) (width : s.regs R.width ≤ 26) : Guard B.span s := by
  have := h.1.rv
  refine .check (by simd_bounds) ?_
  intro hit
  have room : s.regs R.rv + s.regs R.width ≤ s.regs R.end :=
    Nat.le_of_not_lt (of_decide_eq_false hit)
  exact .assign trivial (.label (validate h.1 h.2.1 room kind pos width out))

private theorem initial (h : Active base s) (out : Emits base) (op : s.regs R.op = 16) :
    Guard B.init_width s := by
  have := h.1.1.groups
  iterate 3 refine .skip ⟨trivial,trivial⟩ ?_
  refine .assign (by simd_bounds) (.label (span h out (.inl op) ?_ ?_))
  · change 0 < 10 + s.regs R.n; omega
  · change 10 + s.regs R.n ≤ 26; omega

private theorem unit (h : Active base s) (out : Emits base) (one : s.regs R.width = 1)
    (kind : Kind s) : Guard B.span s := span h out kind (by omega) (by omega)

private theorem vector_width (h : Active base s) (out : Emits base) (one : s.regs R.width = 1) :
    Guard B.vector_width s := by
  have groups := h.1.1.groups
  refine .branch (l := .init_width) ⟨trivial,trivial⟩
    (fun hit => initial h out (of_decide_eq_true hit)) (fun _ => ?_)
  refine .check ⟨trivial,trivial⟩ (fun lower => .check ⟨trivial,trivial⟩ (fun upper =>
    .check ⟨trivial,trivial⟩ (fun dest => ?_)))
  have lo : 17 ≤ s.regs R.op := Nat.le_of_not_lt (of_decide_eq_false lower)
  have hi : s.regs R.op ≤ 29 := Nat.le_of_not_lt (of_decide_eq_false upper)
  have d : s.regs R.d < s.regs R.n := Nat.lt_of_not_ge (of_decide_eq_false dest)
  refine .branch (l := .binary) ⟨trivial,trivial⟩ ?_ ?_
  · intro _
    refine .check ⟨trivial,trivial⟩ (fun right => .label (.check ⟨trivial,trivial⟩ (fun left =>
      .jump (l := .span) (unit h out one ?_))))
    have a : s.regs R.a < s.regs R.n := Nat.lt_of_not_ge (of_decide_eq_false left)
    have b : s.regs R.b < s.regs R.n := Nat.lt_of_not_ge (of_decide_eq_false right)
    exact .inr ⟨lo,hi,by omega,by omega,fun _ => by omega,fun _ => by omega⟩
  intro notBinary
  have lt : s.regs R.op < 22 := Nat.lt_of_not_ge (of_decide_eq_false notBinary)
  refine .skip ⟨trivial,trivial⟩ (.branch (l := .unary) ⟨trivial,trivial⟩ ?_ ?_)
  · intro _
    refine .check ⟨trivial,trivial⟩ (fun left => .jump (l := .span) (unit h out one ?_))
    have a : s.regs R.a < s.regs R.n := Nat.lt_of_not_ge (of_decide_eq_false left)
    exact .inr ⟨lo,hi,by omega,by omega,fun _ => by omega,fun _ => by omega⟩
  intro notUnary
  have ge : 19 ≤ s.regs R.op := Nat.le_of_not_lt (of_decide_eq_false notUnary)
  refine .check ⟨trivial,trivial⟩ ?_
  intro home
  have a : s.regs R.a ≤ 26 := Nat.le_of_not_lt (of_decide_eq_false home)
  have kind : Kind s := .inr ⟨lo,hi,by omega,by omega,fun _ => by omega,fun _ => by omega⟩
  exact .branch (l := .span) ⟨trivial,trivial⟩ (fun _ => unit h out one kind)
    (fun _ => .assign trivial (.jump (l := .span)
      (span h out kind (show 0 < 8 by decide) (show 8 ≤ 26 by decide))))

theorem vector (h : Active base s) (out : Emits base) : Guard B.vector s := by
  have := h.1.plan
  refine .check (by simd_bounds) ?_
  intro hit
  have more : s.regs R.plan + 4 ≤ s.regs R.image := Nat.le_of_not_lt (of_decide_eq_false hit)
  iterate 5 refine .assign (by simd_bounds) ?_
  exact .assign trivial (vector_width (h.read_plan more) out rfl)

end FormLang.Stage2.SimdGuest.Safety
