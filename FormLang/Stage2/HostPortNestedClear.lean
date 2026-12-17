import FormLang.Stage2.HostPortNestedBranch

/-! Execute the host REP STOSQ loop. There is one checked translated
store per home. No guest-register substitution is used. -/
namespace FormLang.Stage2.HostPort.Nested
open Artifact (Bytes)
open LinuxExec (State bank)
open LinuxSeed (verify)

variable {bs : Bytes} {w : Window} {x y : State} {start i : Nat} {d : Deep w 248}

private theorem Clearing.write (h : Clearing d x start y i) (ok : verify bs = true) (lt : i < 27) :
    ∃ z, Invoke.Steps bs w.env 0x337 y (if i+1 = 27 then 0x33a else 0x337) z 1 ∧
      Clearing d x start z (i+1) := by
  let a := bank (w.sp-256) i
  let c := y.reg .rcx - 1
  let v := y.reg .rdi + 8
  let z := {(y.set .rcx c).set .rdi v with mem := d.window.put y.mem a (y.reg .rax).toNat}
  have loc : Deep.Cell w a := d.home (by omega)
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
  · apply Invoke.one (op := .fill) (len := 3) ok rfl
    have done : c = 0 ↔ i+1 = 27 := by rw [← UInt64.toNat_inj,count]; change _ = 0 ↔ _; omega
    simp only [Invoke.tick,Invoke.fill,ite_eq_right nz,h.di,h.df,Bool.false_eq_true,ite_false]
    rw [d.store loc]
    change some (if c = 0 then 0x33a else 0x337,z) = _
    simp only [done]
  · intro r hr
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hr) with earlier | rfl
    · exact (d.other loc (d.home (by omega)) (.inr (by unfold a bank; omega)) y.mem _).trans
        (h.cleared r earlier)
    · exact (d.read_put loc y.mem (y.reg .rax)).trans (congrArg UInt64.toNat h.zero)

/-- Starting at any iteration, finish exactly the remaining stores. The
last decrement causes fallthrough to CALL, without a zero-count tick. -/
theorem Clearing.clear (h : Clearing d x start y i) (ok : verify bs = true) (le : i ≤ 27) :
    ∃ z, Invoke.Steps bs w.env (if i = 27 then 0x33a else 0x337) y 0x33a z (27-i) ∧
      Clearing d x start z 27 := by
  induction remaining : 27-i generalizing i y with
  | zero =>
    have : i = 27 := by omega
    subst i; exact ⟨_,.refl,h⟩
  | succ n ih =>
    have lt : i < 27 := by omega
    obtain ⟨u,first,next⟩ := h.write ok lt
    obtain ⟨z,rest,done⟩ := ih next lt (by omega)
    rw [ite_eq_right (Nat.ne_of_lt lt),Nat.add_comm n 1]
    exact ⟨z,first.trans rest,done⟩

end FormLang.Stage2.HostPort.Nested
