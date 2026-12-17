import FormLang.Stage2.HostPortGuestPrologue

/-! Induct over the REP count rather than evaluating a concrete memory.
Every iteration performs a successful translated qword access and
leaves all earlier guest homes and the three saved registers untouched. -/
namespace FormLang.Stage2.HostPort.Invoke
open Artifact (Bytes)
open LinuxExec (State bank returnIP)
open LinuxSeed (verify imageBase)
open Deep (Cell)

variable {bs : Bytes} {w : Window} {x y : State} {start i : Nat} {d : Deep w 248}

private theorem Clearing.write (h : Clearing d x start y i) (ok : verify bs = true) (lt : i < 27) :
    ∃ z, Steps bs w.env 0x337 y (if i+1 = 27 then 0x33a else 0x337) z 1 ∧
      Clearing d x start z (i+1) := by
  let a := bank (w.sp-256) i
  let c := y.reg .rcx - 1
  let v := y.reg .rdi + 8
  let m := d.window.put y.mem a (y.reg .rax).toNat
  let z := {(y.set .rcx c).set .rdi v with mem := m}
  have loc : Cell w a := d.home (by omega)
  have cnt := h.count
  have le : (1 : UInt64) ≤ y.reg .rcx := by change 1 ≤ (y.reg .rcx).toNat; omega
  have nz : y.reg .rcx ≠ 0 := by
    intro bad; rw [bad] at le; exact (by decide : ¬(1 : UInt64) ≤ 0) le
  have count : c.toNat = 27-(i+1) := by
    unfold c
    rw [UInt64.toNat_sub_of_le _ _ le,cnt]
    change 27-i-1 = _; omega
  have advance : v.toNat = bank (w.sp-256) (i+1) := by
    have := w.canonical
    unfold v
    rw [UInt64.toNat_add,h.di,Nat.mod_eq_of_lt]
    · unfold bank; change _ + 8 = _; omega
    · unfold bank; change _ + 8 < _; omega
  have room := d.space
  have below : a+8 ≤ w.sp-32 := by unfold a bank; omega
  refine ⟨z,?_,h.sp,h.bp,h.base,h.limit,h.df,h.addr,h.keep12,h.keep13,
    h.saved.put loc below _,h.zero,count,advance,?_⟩
  · apply one (op := .fill) (len := 3) ok rfl
    have done : c = 0 ↔ i+1 = 27 := by rw [← UInt64.toNat_inj,count]; change _ = 0 ↔ _; omega
    simp only [tick,fill,ite_eq_right nz,h.di,h.df,Bool.false_eq_true,ite_false]
    rw [d.store loc]
    change some (if c = 0 then 0x33a else 0x337,z) = _
    simp only [done]
  · intro r hr
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hr) with earlier | rfl
    · exact (d.other loc (d.home (by omega)) (.inr (by unfold a bank; omega)) y.mem _).trans
        (h.cleared r earlier)
    · exact (d.read_put loc y.mem (y.reg .rax)).trans (congrArg UInt64.toNat h.zero)

theorem Clearing.clear (h : Clearing d x start y 0) (ok : verify bs = true) :
    ∃ z, Steps bs w.env 0x337 y 0x33a z 27 ∧ Clearing d x start z 27 := by
  suffices ∀ i, i ≤ 27 → ∃ z, Steps bs w.env 0x337 y (if i = 27 then 0x33a else 0x337) z i ∧
      Clearing d x start z i from this 27 (by decide)
  intro i hi
  induction i with
  | zero => exact ⟨_,.refl,h⟩
  | succ i ih =>
    obtain ⟨a,run,prev⟩ := ih (by omega)
    rw [ite_eq_right (by omega : i ≠ 27)] at run
    obtain ⟨z,last,post⟩ := prev.write ok (by omega)
    exact ⟨z,run.trans last,post⟩

/-- The concrete ABI and additional facts required to *leave* this call.
The value in the pushed slot is not postulated. -/
structure Entered {w : Window} (d : Deep w 248) (x a : State) : Prop extends LinuxExec.Entry d.window a where
  fresh : ∀ r, r ≤ 26 → (LinuxExec.view d.window a).regs r = 0
  saved : Saved d x a.mem
  keep12 : a.reg .r12 = x.reg .r12
  keep13 : a.reg .r13 = x.reg .r13

theorem Clearing.enter (h : Clearing d x start y 27) (ok : verify bs = true) :
    ∃ a, Steps bs w.env 0x33a y start a 1 ∧ Entered d x a := by
  let ptr := UInt64.ofNat (imageBase + returnIP)
  let a := pushed d y (w.sp-256) ptr
  have room := d.space
  refine ⟨a,?_,⟨pushed_sp d d.slot _ _,h.bp,h.base,h.limit,h.df,d.read_put d.slot _ ptr⟩,?_,
    h.saved.put d.slot (by omega) _,h.keep12,h.keep13⟩
  · apply one (op := .callB) (len := 2) ok rfl
    rw [tick,do_push d d.slot h.sp]
    simp only [Bind.bind,Option.bind,h.addr,guard,Nat.le_add_right,ite_true,Pure.pure,
      Nat.add_sub_cancel_left]
    rfl
  · intro r hr
    exact (d.other d.slot (d.home hr) (.inl (by unfold bank; omega)) y.mem _).trans
      (h.cleared r (by omega))

end FormLang.Stage2.HostPort.Invoke
