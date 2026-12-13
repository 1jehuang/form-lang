import FormLang.Stage2.NativeBranch
import FormLang.Stage2.NativeBranchBounds
import FormLang.Stage2.NativeConstant

/-! The index checks and table reads of NativeBranch's runtime second pass.
The table is absolute: its base payload position cancels in the difference.
The caller validates the sign bit before entering these blocks. -/
namespace FormLang.Stage2.SysReloc
open Isa SelfHost SelfHost.Stage1 NativeBranch
open Backend.Rv64 (rvLen start tgt)

/-- Table invariant, including the reserved address of the ECALL. -/
def Table (C : List Instr) (payload : Nat) (s : MSt) : Prop :=
  ∀ k, k ≤ C.length → s.mem (s.regs 11 + k) = payload + start C k

theorem table_of_layout {C : List Instr} {payload : Nat} {s : MSt}
    (h : At s.mem (s.regs 11) ((Backend.Rv64.Reloc.layout C).toList.map (payload + ·))) :
    Table C payload s := by
  intro k hk
  have look := Backend.Rv64.Reloc.lookup C k hk
  have eq : ((Backend.Rv64.Reloc.layout C).toList.map (payload + ·))[k]? =
      some (payload + start C k) := by simp [look]
  obtain ⟨lt,val⟩ := List.getElem?_eq_some_iff.mp eq
  exact (h k lt).trans val

def Valid (s : MSt) := (s.regs 5 = 0 ∧ s.regs 6 ≤ s.regs 10) ∨
  (s.regs 5 = 1 ∧ s.regs 6 ≠ 0 ∧ s.regs 6 ≤ s.regs 13)

def target (s : MSt) := if s.regs 5 = 0 then s.regs 13 + s.regs 6 else s.regs 13 - s.regs 6

private def reject : Stmt := .seq (.basic (.li 12 1)) (.basic (.li 10 0))
private def indexStmt : Stmt := .ifz 5
  (.seq (.basic (.sub 8 6 10)) (.ifz 8 (.basic (.add 15 13 6)) reject))
  (.seq (.basic (.sub 8 6 13)) (.ifz 8 (.ifz 6 reject (.basic (.sub 15 13 6))) reject))

private theorem index_code : Sys.gen targetIndex = indexStmt := rfl

/-- Invalid magnitudes cannot reach the table-load block. The status is
nonzero and the remaining-record count is forced to zero. -/
theorem rejected (s : MSt) (sign : s.regs 5 ≤ 1) (bad : ¬Valid s) :
    Runs (Sys.gen targetIndex) s fun v => v.mem = s.mem ∧ v.regs 12 = 1 ∧
      v.regs 10 = 0 ∧ v.regs 14 = s.regs 14 ∧ v.regs 15 = s.regs 15 := by
  rw [index_code]; apply Runs.lf rfl
  unfold Valid at bad
  by_cases zero : s.regs 5 = 0
  · simp [indexStmt,reject,lrun,execB,upd,zero,show s.regs 6 - s.regs 10 ≠ 0 by omega]
  by_cases mag : s.regs 6 = 0
  · simp [indexStmt,reject,lrun,execB,upd,zero,mag]
  · simp [indexStmt,reject,lrun,execB,upd,zero,show s.regs 6 - s.regs 13 ≠ 0 by omega]

private theorem index_ok (s : MSt) (ok : Valid s) :
    Runs (Sys.gen targetIndex) s fun v => v.mem = s.mem ∧ v.regs 15 = target s ∧
      ∀ j, j ≠ 8 → j ≠ 15 → v.regs j = s.regs j := by
  rw [index_code]; apply Runs.lf rfl
  rcases ok with ⟨sg,le⟩ | ⟨sg,nz,le⟩
  · simp [indexStmt,lrun,execB,upd,sg,Nat.sub_eq_zero_of_le le,target]
    intro j a b; simp [a,b]
  · simp [indexStmt,lrun,execB,upd,sg,nz,Nat.sub_eq_zero_of_le le,target]
    intro j a b; simp [a,b]

private theorem pair (s : MSt) :
    Runs (Sys.gen readPair) s fun t => t.mem = s.mem ∧
      t.regs 14 = s.mem (s.regs 11 + s.regs 13) ∧ t.regs 15 = s.mem (s.regs 11 + s.regs 15) ∧
      ∀ j, j ≠ 14 → j ≠ 15 → t.regs j = s.regs j := by
  apply Runs.lf rfl
  refine ⟨rfl,rfl,rfl,?_⟩
  intro j a b
  have code : Sys.gen readPair = .seq (.seq (.seq (.basic (.add 14 11 13))
      (.basic (.ld 14 14))) (.basic (.add 15 11 15))) (.basic (.ld 15 15)) := rfl
  simp [code,lrun,execB,upd,a,b]

/-- The two actual generated blocks leave the runtime status at zero, and
load the exact two positions used by the reference displacement function.
`pc + remaining = length` counts the current record in the remaining suffix. -/
theorem resolved (C : List Instr) (payload : Nat) (s : MSt) (table : Table C payload s)
    (pc : s.regs 13 < C.length) (remaining : s.regs 13 + s.regs 10 = C.length)
    (ready : s.regs 12 = 0) (ok : Valid s) :
    ∃ v t c d, Eval (Sys.gen targetIndex) s v c ∧ v.regs 12 = 0 ∧
      Eval (Sys.gen readPair) v t d ∧ t.mem = s.mem ∧
      t.regs 14 = payload + start C (s.regs 13) ∧
      t.regs 15 = payload + start C (target s) ∧
      tgt C (s.regs 13) (decInt (s.regs 5) (s.regs 6)) =
        .ok ((t.regs 15 : Int) - t.regs 14) ∧
      ∀ j, j ≠ 8 → j ≠ 14 → j ≠ 15 → t.regs j = s.regs j := by
  obtain ⟨v,c,idx,mem,pos,frame⟩ := index_ok s ok
  obtain ⟨t,d,run,eq,src,dst,same⟩ := pair v
  have bound : target s ≤ C.length := by unfold Valid at ok; unfold target; split <;> omega
  have addr : (s.regs 13 : Int) + decInt (s.regs 5) (s.regs 6) = target s := by
    unfold Valid at ok; unfold decInt target; split <;> omega
  rw [mem,frame 11 (by decide) (by decide),frame 13 (by decide) (by decide),table _ (Nat.le_of_lt pc)] at src
  rw [mem,frame 11 (by decide) (by decide),pos,table _ bound] at dst
  refine ⟨v,t,c,d,idx,(frame 12 (by decide) (by decide)).trans ready,run,eq.trans mem,src,dst,?_,
    fun j a b e => (same j b e).trans (frame j a e)⟩
  simp [tgt,addr,src,dst]
  rw [ite_eq_right (by omega)]
  congr 1; omega

/-- For canonical signs, the loaded count and PC check agrees with the
reference target domain. A jump to exactly the ECALL slot is permitted. -/
theorem valid_iff (s : MSt) (d : Int) (off : encInt d = (s.regs 5,s.regs 6)) :
    Valid s ↔ 0 ≤ (s.regs 13 : Int) + d ∧
      (s.regs 13 : Int) + d ≤ ↑(s.regs 13 + s.regs 10) := by
  rw [← target_guard _ _ _ (by omega),off]
  have sign : s.regs 5 ≤ 1 := by
    rw [← (Prod.mk.inj (show ((encInt d).1,(encInt d).2) = _ from off)).1]
    unfold encInt; split <;> simp
  unfold Valid; dsimp only; split <;> omega

/-- Capacity for a checked first pass. The terminal ECALL occupies a separate
word, so a table entry is one past the last payload word at the end. -/
theorem width_bound (i : Instr) : rvLen i ≤ 8 := by
  cases i with
  | bz | jmp => exact (by decide : 1 ≤ 8)
  | basic b =>
    rw [rvLen]
    cases e : Backend.Rv64.lowerB b with
    | error => exact Nat.zero_le _
    | ok xs =>
      change xs.length ≤ 8
      cases b with
      | li d n =>
        obtain ⟨_,hn,rfl⟩ := Backend.Rv64.lowerB_li e
        exact (NativeConstant.liS_length _ n hn).2
      | add => rw [(Backend.Rv64.lowerB_add e).2.2.2]; simp
      | sub => rw [(Backend.Rv64.lowerB_sub e).2.2.2]; simp
      | ld => rw [(Backend.Rv64.lowerB_ld e).2.2]; simp
      | st => rw [(Backend.Rv64.lowerB_st e).2.2]; simp
      | fence => cases e; decide
      | ldw | stw => cases e

theorem capacity (C : List Instr) (k : Nat) : start C k ≤ 8 * min k C.length := by
  have bound (xs : List Instr) : (xs.map rvLen).sum ≤ 8 * xs.length := by
    induction xs with
    | nil => exact Nat.le_refl _
    | cons i xs ih =>
      have := width_bound i
      rw [List.map_cons,List.sum_cons,List.length_cons]; omega
  simpa only [start,List.length_take] using bound (C.take k)

end FormLang.Stage2.SysReloc
