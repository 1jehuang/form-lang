import FormLang.Machine.Ports
import FormLang.Machine.PhysicalFetch

/-! REPE SCASQ does not update flags when RCX is zero. Trace ZF from
SHR all the way through the slot store, three argument loads and CALL.
Thus even an empty prefix scan at these sites returns exactly zero. -/
namespace FormLang.Machine.PrefixFlag
open Proc

def shift (n : Nat) (d : Word) : Stmt := .binary n .shr (.slot n) (.lit d)
def invoke (q j n l : Nat) : Stmt := .call q [.slot j,.slot n,.slot l]

def Zero (t : CPU) : Prop := (t.r .si).toNat = 0 → t.zf = true

theorem shifted {c pc fall n d} (v : verify c pc (shift n d) = some fall)
    (pos : (d.toUInt8.toUInt64 &&& 63) ≠ 0) {t u : CPU}
    (h : run c (lower (shift n d)).cost pc t = some (fall,u)) :
    let w := (Val.slot n).get t.f >>> (d.toUInt8.toUInt64 &&& 63)
    (Val.slot n).get u.f = w ∧ u.zf = (w == 0) := by
  rw [check_sound v] at h
  simp only [shift, lower, Block.run, Op.code, List.cons_append, List.nil_append, sweep,
    ↓operand_exec, Option.bind_some, ↓put_exec, Ins.exec, CPU.set, Val.get, eq_self, ite_true,
    reduceCtorEq, ite_false, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
  cases h.2
  exact ⟨Frame.read_write_slot _ _ _,by simp only [beq_iff_eq, ite_eq_right pos, Val.get]⟩

theorem passed {c pc fall q j n l} (v : verify c pc (invoke q j n l) = some fall)
    {t u : CPU} (h : run c (lower (invoke q j n l)).cost pc t = some (q,u)) :
    u.r .si = (Val.slot n).get t.f ∧ u.zf = t.zf := by
  rw [check_sound v] at h
  simp only [invoke, lower, Block.run, prepare, args, sweep, operand_exec,
    Option.bind_some, Option.map_some, Ctrl.exec, Option.some.injEq, Prod.mk.injEq] at h
  cases h.2
  exact ⟨rfl,rfl⟩

theorem tracked {c pc mid fall q j n l d} (a : verify c pc (shift n d) = some mid)
    (b : verify c mid (invoke q j n l) = some fall) (pos : (d.toUInt8.toUInt64 &&& 63) ≠ 0)
    {t u w : CPU} (r : run c (lower (shift n d)).cost pc t = some (mid,u))
    (s : run c (lower (invoke q j n l)).cost mid u = some (q,w)) : Zero w := by
  obtain ⟨x,f⟩ := shifted a pos r
  obtain ⟨y,g⟩ := passed b s
  intro z
  have e : w.r .si = 0 := UInt64.toNat_inj.mp z
  rw [g, f, ← x, ← y, e]; rfl

theorem complete (t : CPU) (h : Zero t) :
    (RawMemory.body t .kPrefix).f = t.f ∧
    RawMemory.First t.f.mem (t.r .di) (t.r .dx) (t.r .si).toNat
      ((RawMemory.body t .kPrefix).r .ax).toNat := by
  by_cases z : (t.r .si).toNat = 0
  · refine ⟨rfl,?_⟩
    rw [StringABI.prefix_zero t z,h z,ite_eq_left rfl,UInt64.sub_zero,z]
    simp [RawMemory.First]
  exact RawMemory.prefix_result t (Nat.pos_of_ne_zero z)

theorem moved {c pc fall q} {x y z : Val} (v : verify c pc (.call q [x,y,z]) = some fall)
    {t u : CPU} (h : run c (lower (.call q [x,y,z])).cost pc t = some (q,u)) :
    u.r .si = y.get t.f ∧ u.zf = t.zf := by
  rw [check_sound v] at h
  simp only [lower, Block.run, prepare, args, sweep, operand_exec,
    Option.bind_some, Option.map_some, Ctrl.exec, Option.some.injEq, Prod.mk.injEq] at h
  cases h.2
  exact ⟨rfl,rfl⟩

end FormLang.Machine.PrefixFlag
