import FormLang.Stage2.ProofDriverCall

/-! Guard conditions in branch order. This layer uses the caller's `guardFrame`
verbatim, including `scan` on opcode-operand pairs, not a parser correctness
hypothesis. The extent tests precede every use of the reported slice. -/
namespace FormLang.Stage2.HostedProof.Guards
open SelfHost ProofDriver ProofJobs

variable {big : Bool} {j : Job} {image w : Cells} {declared : Nat}

theorem logic_iff (term : j.kind ≠ 3) (affine : j.kind ≠ 5) :
    guardFrame big image j declared w = true ↔
      let x := w[0]?.getD 0
      let g := w[1]?.getD 0
      8 ≤ w.length ∧ w.length ≤ 1024578 ∧ 0 < x ∧ x ≤ 8192 ∧
        524290 + x + x + x ≤ g ∧ g ≤ 524288 + w.length - 3 := by
  simp only [guardFrame,extent,term,affine,ite_false,Bool.and_eq_true,decide_eq_true_eq,and_assoc]

theorem term_iff (kind : j.kind = 3) :
    guardFrame big image j declared w = true ↔
      let x := w[0]?.getD 0
      declared = j.names.length ∧ 3 ≤ w.length ∧ w.length ≤ 1048577 ∧ x ≤ 524288 ∧
        x ≤ budget big ∧ x + x + 1 = w.length ∧ scan w.tail = some j.names.length := by
  simp only [guardFrame,extent,kind,ite_true,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨lo,hi⟩,eq,rest⟩; exact ⟨eq,lo,hi,rest⟩
  · rintro ⟨eq,lo,hi,rest⟩; exact ⟨⟨lo,hi⟩,eq,rest⟩

theorem affine_iff (kind : j.kind = 5) :
    guardFrame big image j declared w = true ↔
      let x := w[0]?.getD 0
      let y := w[1]?.getD 0
      3 ≤ w.length ∧ w.length ≤ 3 + image.length + 2 * j.text.length ∧
      0 < x ∧ x ≤ 131072 ∧ 4 * x = image.length ∧ 0 < y ∧ y ≤ j.text.length ∧
      w.length = 3 + image.length + 2 * y ∧ w[2]?.getD 0 ≤ 26 ∧
      (w.drop 3).take image.length = image := by
  simp only [guardFrame,extent,kind,show (5 : Nat) ≠ 3 by decide,ite_true,ite_false,
    Bool.and_eq_true,decide_eq_true_eq,and_assoc]

/-- `n` is the number of commits already visited. An invalid opcode
cannot be repaired by any later commit or by the reported count. -/
def Counted (ops : Cells) (n total : Nat) : Prop :=
  ∃ k, scan ops = some k ∧ n + k = total

def bump (op n : Nat) := if op < 7 then n else n + 1

theorem counted_start {n : Nat} : scan w = some n ↔ Counted w 0 n := by simp [Counted]

theorem counted_nil {n total : Nat} : Counted [] n total ↔ n = total := by
  simp [Counted,scan]

theorem counted_pair {op arg n total : Nat} :
    Counted (op :: arg :: w) n total ↔ op ≤ 8 ∧ Counted w (bump op n) total := by
  by_cases bad : op > 8
  · simp [Counted,scan,bad,Nat.not_le_of_lt bad]
  simp only [Counted,scan,bad,ite_false,Option.map_eq_some_iff,
    Nat.le_of_not_gt bad,true_and,bump]
  constructor
  · rintro ⟨_,⟨k,hit,rfl⟩,eq⟩
    exact ⟨k,hit,by split <;> split at eq <;> omega⟩
  · rintro ⟨k,hit,eq⟩
    exact ⟨_,⟨k,hit,rfl⟩,by split <;> split at eq <;> omega⟩

variable {m : RAM} {a i : Nat}

theorem cell (here : At m a w) (lt : i < w.length) : m (a+i) = w[i]?.getD 0 := by
  rw [List.getElem?_eq_getElem lt]; exact here i lt

/-- The ISA loop reads the entire snapshot, starting just after the
three-word affine header. No term cells are part of the comparison. -/
theorem isa_cells (here : At m a w) {size : Nat} :
    At m (a + 3) ((w.drop 3).take size) := by
  intro k hk
  simp only [List.length_take,List.length_drop] at hk
  rw [Nat.add_assoc,List.getElem_take,List.getElem_drop]
  exact here _ (by omega)

end FormLang.Stage2.HostedProof.Guards
