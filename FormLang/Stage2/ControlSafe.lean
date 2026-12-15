import FormLang.Stage2.ScanSafe

/-! Safe execution of the two control-flow cases of Stage 1. -/
namespace FormLang.Stage2.StageSafe
open Isa SelfHost SelfHost.Stage1 SafeLink

private theorem push_iff (k ra rb : Nat) (s : MSt) :
    OK (push k ra rb) s ↔ 0x1200 ≤ s.regs 8 ∧ s.regs 8 + 3 ≤ Resource.memoryEnd := by
  simp [push, OK, SafeAt, li, stI, addI, lrun, execB, Resource.memoryEnd]
  omega

theorem push_ok (k ra rb : Nat) (s : MSt) (room : s.regs 8 + 3 ≤ Resource.memoryEnd)
    (base : 0x1200 ≤ s.regs 8) : OK (push k ra rb) s := (push_iff k ra rb s).mpr ⟨base, room⟩

private theorem push_sp (k ra rb : Nat) (s : MSt) :
    (lrun (push k ra rb) s).regs 8 = s.regs 8 + 3 := rfl

private theorem push_ns (k ra rb : Nat) (s : MSt) :
    (lrun (push k ra rb) s).regs 15 = s.regs 15 := rfl

private def header : Stmt :=
  li 5 1 ⨾ addI 17 11 5 ⨾ ldI 13 17 ⨾ li 5 2 ⨾ addI 14 11 5 ⨾ li 4 0 ⨾ addI 1 14 4

private theorem first_scan (a : Stmt) (s : MSt)
    (input : At s.mem (s.regs 11 + 2) (ser a))
    (room : s.regs 11 + 2 + (ser a).length ≤ Resource.memoryEnd)
    (size : (compile a).length ≤ Resource.memoryEnd) (srcBase : 0x1200 ≤ s.regs 11) :
    ∃ t, (∀ {k u}, Run k t u → Run (header ⨾ scan ⨾ k) s u) ∧
      t.regs 1 = s.regs 11 + 2 + (ser a).length ∧ t.regs 2 = (compile a).length ∧
      t.mem = s.mem ∧ t.regs 8 = s.regs 8 ∧ t.regs 9 = s.regs 9 := by
  have ok : OK header s := by
    unfold Resource.memoryEnd at room
    simp [header, li, addI, ldI, OK, SafeAt, lrun, execB, Resource.memoryEnd]
    omega
  obtain ⟨t,run,pos,len,mem,regs⟩ := scan_safe a (lrun header s) input room size
    (Nat.le_trans srcBase (Nat.le_add_right _ 2))
  exact ⟨t,fun h => .seq (.lf rfl ok) (.seq run h),pos,len,mem,regs 8 (by decide),regs 9 (by decide)⟩

private def saveSizes := li 4 0 ⨾ addI 15 2 4 ⨾ addI 16 1 4

theorem cIfz_safe (r : Nat) (a b : Stmt) (s : MSt)
    (input : At s.mem (s.regs 11) (ser (.ifz r a b)))
    (room : s.regs 11 + (ser (.ifz r a b)).length ≤ Resource.memoryEnd)
    (out : s.regs 9 + 4 ≤ Resource.memoryEnd) (stack : s.regs 8 + 9 ≤ Resource.memoryEnd)
    (size : (compile (.ifz r a b)).length ≤ Resource.memoryEnd)
    (srcBase : 0x1200 ≤ s.regs 11) (dstBase : 0x1200 ≤ s.regs 9) (spBase : 0x1200 ≤ s.regs 8) :
    ∃ t, Run cIfz s t := by
  simp only [ser, At_append, At_cons, List.length_cons, List.length_append] at input room
  simp only [compile, List.length_append, List.length_cons, List.length_nil] at size
  obtain ⟨t,first,pos,len,mem,sp,op⟩ := first_scan a s input.1.2.2 (by omega) (by omega) srcBase
  have ok : OK saveSizes t := by
    simp [saveSizes, OK, li, addI, SafeAt, lrun, execB, len, pos]
    unfold Resource.memoryEnd at room size
    omega
  have next : At t.mem (t.regs 1) (ser b) := by
    rw [mem]; exact At_eq input.2 (by omega)
  obtain ⟨u,run,_,sz,_,regs⟩ := scan_safe b (lrun saveSizes t) next
    (show t.regs 1 + (ser b).length ≤ Resource.memoryEnd by omega) (by omega)
    (show 0x1200 ≤ t.regs 1 by omega)
  have sp' : u.regs 8 = t.regs 8 := regs 8 (by decide)
  have op' : u.regs 9 = t.regs 9 := regs 9 (by decide)
  have ns : u.regs 15 = t.regs 2 := regs 15 (by decide)
  unfold cIfz
  refine ⟨_, first (.seq (.lf rfl ok) (.seq run (.lf rfl ?_)))⟩
  unfold Resource.memoryEnd at out stack size
  simp [OK, SafeAt, emitW, push_iff, push_sp, push_ns, li, stI, addI, lrun, execB,
    Resource.memoryEnd, sp', op', ns, sp, op, len, sz]
  omega

theorem cWhile_safe (r : Nat) (a : Stmt) (s : MSt)
    (input : At s.mem (s.regs 11) (ser (.whilenz r a)))
    (room : s.regs 11 + (ser (.whilenz r a)).length ≤ Resource.memoryEnd)
    (out : s.regs 9 + 4 ≤ Resource.memoryEnd) (stack : s.regs 8 + 9 ≤ Resource.memoryEnd)
    (size : (compile (.whilenz r a)).length ≤ Resource.memoryEnd)
    (srcBase : 0x1200 ≤ s.regs 11) (dstBase : 0x1200 ≤ s.regs 9) (spBase : 0x1200 ≤ s.regs 8) :
    ∃ t, Run cWhile s t := by
  simp only [ser, At_cons, List.length_cons] at input room
  simp only [compile, List.length_append, List.length_cons, List.length_nil] at size
  obtain ⟨t,first,_,len,_,sp,op⟩ := first_scan a s input.2.2 (by omega) (by omega) srcBase
  unfold cWhile
  refine ⟨_, first (.lf rfl ?_)⟩
  unfold Resource.memoryEnd at out stack size
  simp [OK, SafeAt, emitW, push_iff, push_sp, li, stI, addI, lrun, execB,
    Resource.memoryEnd, sp, op, len]
  omega

end FormLang.Stage2.StageSafe
