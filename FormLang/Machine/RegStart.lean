import FormLang.Machine.ObjectAbi

namespace FormLang.Machine.RegStart
open FormLang.Machine.Obj FormLang.Isa FormLang.Machine.Proc FormLang.Machine.StackBytes

private structure Frame (c : Call) (i : Nat) (t : HW) : Prop where
  sp : t.r 4 = cell c.sp 6 i
  regs : ∀ r, r ≠ 4 → t.r r = c.caller.r r
  saves : ∀ j, i ≤ j → j < 6 → readLE t.mem (cell c.sp 6 j) 8 = c.caller.r (keep j)
  data : Data c 6 c.caller.mem t.mem
  ret : readLE t.mem c.sp 8 = c.address

private theorem start (c : Call) : Frame c 6 c.caller :=
  ⟨(top c.sp 6).symm, fun _ _ => rfl, fun _ a b => False.elim (by omega),
    fun _ _ => rfl, rfl⟩

private theorem step {c : Call} {t : HW} (i : Nat) (hi : i < 6)
    (hr : keep i ≠ 4) (f : Frame c (i+1) t) : Frame c i (exec t (.push (keep i))) := by
  have addr : t.r 4 - 8 = cell c.sp 6 i := by
    rw [f.sp, cell, Nat.mul_add, UInt64.ofNat_add, ← UInt64.add_assoc]
    exact UInt64.add_sub_cancel _ _
  have mem : (exec t (.push (keep i))).mem =
      writeLE t.mem (cell c.sp 6 i) (c.caller.r (keep i)) 8 := by
    change writeLE t.mem (t.r 4 - 8) (t.r (keep i)) 8 = _
    rw [addr, f.regs _ hr]
  refine ⟨addr, ?_, ?_, ?_, ?_⟩
  · intro r ne
    simpa only [exec, HW.push, HW.set, put, ite_eq_right ne] using f.regs r ne
  · intro j le lt
    rw [mem, read_update _ _ _ (by decide : 6 ≤ 27) (Nat.le_of_lt hi) (Nat.le_of_lt lt)]
    split
    · subst j; rfl
    · exact f.saves j (by omega) lt
  · rw [mem]; exact f.data.slot hi _
  · rw [mem, read_return _ _ _ (by decide : 6 ≤ 27) hi, f.ret]

private theorem frame (c : Call) : Frame c 0 (linear c.caller (saved.map Uop.push)) := by
  have f := start c
  have f := step 5 (by decide) (by decide) f
  have f := step 4 (by decide) (by decide) f
  have f := step 3 (by decide) (by decide) f
  have f := step 2 (by decide) (by decide) f
  have f := step 1 (by decide) (by decide) f
  exact step 0 (by decide) (by decide) f

private theorem finish (c : Call) {h : Homes} (ok : Valid h) {t : HW} (f : Frame c 0 t) :
    RegRel c h (inputs (.regs h) c) (t.set 15 c.gp) := by
  refine ⟨?_, rfl, ?_, fun i => f.saves i (Nat.zero_le i), f.data, f.ret⟩
  · change t.r 4 = _
    rw [f.sp, cell, show UInt64.ofNat (8*0) = 0 by rfl, UInt64.add_zero]
    rfl
  · intro i hi
    have bounds := hi
    simp [Obj.used] at bounds
    have ne : h i ≠ 15 := by omega
    simp only [HW.set, put, ite_eq_right ne, f.regs _ bounds.2, inputs]
    split
    · rw [ok.abi i hi ‹i < 6›]
    · rfl

theorem correct (c : Call) {h : Homes} (ok : Valid h) :
    RegRel c h (inputs (.regs h) c) (linear c.caller (prologue c (.regs h))) :=
  finish c ok (frame c)

/-- The argument-base variant pushes exactly the same preserved registers.
The pushes have not touched RDX when the base is finally sampled. -/
def runtimeLead := saved.map Uop.push ++ [.mov 15 2]

theorem argument (c : Call) (h : Homes) (gp : c.caller.r 2 = c.gp) :
    linear c.caller runtimeLead = linear c.caller (prologue c (.regs h)) := by
  let t := linear c.caller (saved.map Uop.push)
  change t.set 15 (t.r 2) = t.set 15 c.gp
  have r : t.r 2 = c.gp := ((frame c).regs 2 (by decide)).trans gp
  rw [r]

end FormLang.Machine.RegStart
