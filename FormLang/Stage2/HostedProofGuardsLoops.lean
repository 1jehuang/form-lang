import FormLang.Stage2.HostedProofGuardsRun

/-! The two post-tested loops in `proofs.form`. The word-count checks
supply nonempty input for the *first* iteration. Each following test uses
the number of cells remaining, not a termination oracle. -/
namespace FormLang.Stage2.HostedProof.Guards
open SelfHost ProofDriver ProofJobs
open SelfHost.Stage1 (At_cons)

variable {s : St} {w : Cells}

/-! ## `action`: only the opcode contributes to the commit count -/

private def actionPC (pairs : Nat) : Code := if pairs = 0 then B.end_actions else B.action

private theorem visit {op : Nat} (read : s.mem (s.regs R.p) = op)
    (safe : s.regs R.p < 33554432) (count : s.regs R.n ≤ s.regs R.p) :
    ∃ t, Run B.action.tail s B.operand t [] ∧ Same s t ∧
      t.regs R.p = s.regs R.p ∧ t.regs R.n = bump op (s.regs R.n) := by
  by_cases skip : op < 7
  · exact ⟨s,Run.yes (l := .operand) (decide_eq_true (read ▸ skip : s.mem (s.regs R.p) < 7))
      ⟨trivial,safe⟩ trivial Run.refl,.refl,rfl,(ite_eq_left skip).symm⟩
  · have miss : ¬s.mem (s.regs R.p) < 7 := by rw [read]; exact skip
    refine ⟨setReg s R.n (s.regs R.n + 1),Run.no (decide_eq_false miss) ⟨trivial,safe⟩ trivial
      (Run.assign ⟨trivial,trivial,?_⟩ (Run.label Run.refl)),.scratch (.inl rfl),rfl,
      (ite_eq_right skip).symm⟩
    change s.regs R.n + 1 < 2^64
    omega

private theorem operand {pairs : Nat} {P : Prop}
    (stop : s.regs R.p + 2 + 2 * pairs = s.regs R.src + s.regs R.words)
    (room : s.regs R.src + s.regs R.words ≤ 33554432)
    (next : Tested (actionPC pairs) B.end_actions.tail (setReg s R.p (s.regs R.p + 2)) P) :
    Tested B.operand B.end_actions.tail s P := by
  refine Tested.assign (.inr (.inl rfl)) ⟨trivial,trivial,?_⟩ rfl ?_
  · change s.regs R.p + 2 < 2^64; omega
  have safe : s.regs R.src + s.regs R.words < 2^64 := by omega
  refine Tested.via ?_ .refl next
  unfold actionPC
  split
  · have miss : ¬s.regs R.p + 2 < s.regs R.src + s.regs R.words := by omega
    exact Run.no (decide_eq_false miss) trivial ⟨trivial,trivial,safe⟩ Run.refl
  · have hit : s.regs R.p + 2 < s.regs R.src + s.regs R.words := by omega
    exact Run.yes (l := .action) (decide_eq_true hit) trivial ⟨trivial,trivial,safe⟩ Run.refl

private theorem actions (pairs : Nat) (len : w.length = 2 * pairs)
    (here : At s.mem (s.regs R.p) w)
    (stop : s.regs R.p + w.length = s.regs R.src + s.regs R.words)
    (room : s.regs R.src + s.regs R.words ≤ 33554432) (count : s.regs R.n ≤ s.regs R.p) :
    Tested (actionPC pairs) B.end_actions.tail s (Counted w (s.regs R.n) (s.regs R.count)) := by
  induction pairs generalizing s w with
  | zero =>
    have empty : w = [] := List.length_eq_zero_iff.mp len
    rw [empty,counted_nil]
    exact Tested.last (miss_ne rfl rfl) trivial trivial Run.refl
  | succ pairs ih =>
    obtain _ | ⟨op, _ | ⟨arg,tail⟩⟩ := w
    · simp at len
    · simp only [List.length_cons,List.length_nil] at len; omega
    simp only [List.length_cons] at len stop
    obtain ⟨read,_,data⟩ := (At_cons.trans (and_congr_right fun _ => At_cons)).mp here
    have safe : s.regs R.p < 33554432 := by omega
    rw [counted_pair]
    refine Tested.branch (miss_gt read rfl) ⟨trivial,safe⟩ trivial fun _ => ?_
    obtain ⟨t,step,keep,pos,n⟩ := visit read safe count
    refine Tested.via step keep ?_
    have src := keep.reg R.src (by decide) (by decide) (by decide)
    have words := keep.reg R.words (by decide) (by decide) (by decide)
    rw [← n,← keep.reg R.count (by decide) (by decide) (by decide)]
    refine operand (pairs := pairs) (by omega) (by omega) (ih (by omega) ?_ ?_ ?_ ?_)
    · change At t.mem (t.regs R.p + 2) tail
      rw [keep.mem,pos]; exact data
    · change t.regs R.p + 2 + tail.length = t.regs R.src + t.regs R.words; omega
    · change t.regs R.src + t.regs R.words ≤ 33554432; omega
    · change t.regs R.n ≤ t.regs R.p + 2
      unfold bump at n; split at n <;> omega

theorem begin_actions {pairs : Nat} (here : At s.mem (s.regs R.src) w)
    (words : s.regs R.words = w.length) (lo : 3 ≤ w.length)
    (len : pairs + pairs + 1 = w.length) (room : s.regs R.src + s.regs R.words ≤ 33554432) :
    Tested B.begin_actions B.end_actions.tail s (scan w.tail = some (s.regs R.count)) := by
  have nonempty : actionPC pairs = B.action := ite_eq_right (by omega)
  rw [counted_start]
  refine Tested.assign (.inr (.inl rfl)) ⟨trivial,trivial,?_⟩ rfl ?_
  · change s.regs R.src + 1 < 2^64; omega
  refine Tested.assign (.inl rfl) trivial rfl ?_
  refine Tested.via (Run.label Run.refl) .refl ?_
  change Tested B.action B.end_actions.tail (setReg (setReg s R.p (s.regs R.src + 1)) R.n 0) _
  rw [← nonempty]
  refine actions pairs (by rw [List.length_tail]; omega) ?_ ?_ room (Nat.zero_le _)
  · cases w with
    | nil => contradiction
    | cons _ _ => exact (At_cons.mp here).2
  · change s.regs R.src + 1 + w.tail.length = s.regs R.src + s.regs R.words
    rw [List.length_tail]; omega

/-! ## `compare`: equality of the entire reported ISA and the caller's image -/

private def comparePC (xs : Cells) : Code :=
  if xs = [] then B.record_affine else B.compare

private theorem compareLoop {xs ys : Cells} (len : xs.length = ys.length)
    (left : At s.mem (s.regs R.src + 3 + s.regs R.p) xs)
    (right : At s.mem (s.regs R.image + s.regs R.p) ys)
    (stop : s.regs R.p + xs.length = s.regs R.size)
    (source : s.regs R.src + 3 + s.regs R.size ≤ 33554432)
    (image : s.regs R.image + s.regs R.size ≤ 16777216) :
    Tested (comparePC xs) B.record_affine s (xs = ys) := by
  induction xs generalizing s ys with
  | nil =>
    have empty : ys = [] := List.length_eq_zero_iff.mp len.symm
    exact ⟨s,.refl,.inl ⟨empty.symm,Run.refl⟩⟩
  | cons x xs ih =>
    cases ys with
    | nil => contradiction
    | cons y ys =>
      obtain ⟨xread,xrest⟩ := At_cons.mp left
      obtain ⟨yread,yrest⟩ := At_cons.mp right
      simp only [List.length_cons,Nat.succ.injEq] at len stop
      rw [List.cons.injEq]
      have a : s.regs R.src + 3 < 2^64 := by omega
      have b : s.regs R.src + 3 + s.regs R.p < 33554432 := by omega
      have c : s.regs R.image + s.regs R.p < 33554432 := by omega
      have d : s.regs R.src + 3 + s.regs R.p < 2^64 := by omega
      have e : s.regs R.image + s.regs R.p < 2^64 := by omega
      refine Tested.branch (miss_ne xread yread)
        ⟨⟨⟨trivial,trivial,a⟩,trivial,d⟩,b⟩ ⟨⟨trivial,trivial,e⟩,c⟩ fun _ => ?_
      have small : s.regs R.p + 1 < 2^64 := by omega
      refine Tested.assign (.inr (.inl rfl)) ⟨trivial,trivial,small⟩ rfl ?_
      refine Tested.via (q := comparePC xs) ?_ .refl (ih len xrest yrest ?_ source image)
      · unfold comparePC
        split
        · rename_i empty
          rw [empty,List.length_nil] at stop
          have done : ¬s.regs R.p + 1 < s.regs R.size := by omega
          exact Run.no (decide_eq_false done) trivial trivial Run.refl
        · rename_i more
          have := List.length_pos_iff.mpr more
          have hit : s.regs R.p + 1 < s.regs R.size := by omega
          exact Run.yes (l := .compare) (decide_eq_true hit) trivial trivial Run.refl
      · change s.regs R.p + 1 + xs.length = s.regs R.size; omega

theorem begin_compare {image : Cells} (copy : At s.mem (s.regs R.src + 3) w)
    (orig : At s.mem (s.regs R.image) image) (len : w.length = image.length)
    (nonempty : 0 < image.length) (size : s.regs R.size = image.length)
    (source : s.regs R.src + 3 + s.regs R.size ≤ 33554432)
    (room : s.regs R.image + s.regs R.size ≤ 16777216) :
    Tested B.begin_compare B.record_affine s (w = image) := by
  refine Tested.assign (.inr (.inl rfl)) trivial rfl ?_
  refine Tested.via (Run.label Run.refl) .refl ?_
  have first : comparePC w = B.compare := ite_eq_right (List.ne_nil_of_length_pos (by omega))
  change Tested B.compare B.record_affine (setReg s R.p 0) _
  rw [← first]
  refine compareLoop len copy orig ?_ source room
  change 0 + w.length = s.regs R.size
  omega

end FormLang.Stage2.HostedProof.Guards
