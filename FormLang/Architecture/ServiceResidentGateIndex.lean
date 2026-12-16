import FormLang.Architecture.ServiceResidentGateStates

namespace FormLang.Architecture.ServiceResidentWitnessElf.Gate
open Backend.X64
open Dispatch.Low (Hit Stable touch)
open Sys.KReady.X64 (addr view)
open Sys.Kernel (CUR)

private theorem overwrite (s : XSt) (a b : Nat) :
    (s.set 9 a).set 9 b = s.set 9 b := by
  have h : X86.upd (X86.upd s.m.reg 9 a) 9 b = X86.upd s.m.reg 9 b := by
    funext i
    by_cases hi : i = 9 <;> simp [X86.upd, hi]
  simp only [XSt.set, h]

theorem align {x : XSt} (t : Text x.m.mem) :
    Trail 3 ⟨0x11e570,ranged x⟩ (branch (Aligned x) 0x11e57d (checked x)) := by
  let c := (ranged x).set 9 (row x)
  have a := Gate.fire (x := ranged x) (at_11e570 t) (by decide) (by decide) trivial
  have b := Gate.fire (x := c) (at_11e573 t) (by decide) (by decide) trivial
  let r := row x % 2^32 % 4
  change Trail 1 ⟨0x11e573,c⟩ ⟨0x11e577,{ c.set 9 r with cf := false, zf := decide (r = 0) }⟩ at b
  simp only [r, c, aligned, overwrite] at b
  have d := Gate.fire (x := checked x) (at_11e577 t) (by decide) (by decide) trivial
  change Trail 1 _ ⟨if decide (row x % 4 = 0) then 0x11e57d else 0x11e77c, checked x⟩ at d
  simp only [decide_eq_true_eq] at d
  exact (a.join b).join d

private theorem jumpBit {x : XSt} (t : Text x.m.mem) :
    Trail 1 ⟨0x11e588,chosen x⟩ (branch (Selected x) 0x11e58e (chosen x)) := by
  have d := Gate.fire (x := chosen x) (at_11e588 t) (by decide) (by decide) trivial
  change Trail 1 ⟨0x11e588,chosen x⟩ (branch (Selected x) 0x11e58e (chosen x)) at d
  exact d

private theorem testStep {m : XSt} (t : Text m.m.mem) (v i : Nat)
    (r2 : m.r 2 = v % 2^16) (r5 : m.r 5 = i) (lt : i < 16) :
    Trail 1 ⟨0x11e585,m⟩ ⟨0x11e588,{ m with cf := v.testBit i }⟩ := by
  have c := Gate.fire (x := m) (at_11e585 t) (by decide) (by decide) trivial
  change Trail 1 _ ⟨0x11e588,{ m with cf := (m.r 2).testBit (m.r 5 % 32) }⟩ at c
  rw [r2, r5, selected _ i lt] at c
  exact c

private theorem divideStep {s : XSt} (t : Text s.m.mem) (v i : Nat)
    (r5 : s.r 5 = v) (eq : v / 4 = i) :
    Trail 1 ⟨0x11e57d,s⟩ ⟨0x11e581,{ s.set 5 i with cf := v.testBit 1, zf := decide (i = 0) }⟩ := by
  have a := Gate.fire (x := s) (at_11e57d t) (by decide) (by decide) trivial
  change Trail 1 _ ⟨0x11e581,{ s.set 5 (s.r 5 / 4) with
    cf := (s.r 5).testBit 1, zf := decide (s.r 5 / 4 = 0) }⟩ at a
  rw [r5, eq] at a
  exact a

private theorem maskStep {s : XSt} (t : Text s.m.mem) (v : Nat) (r : s.r 13 = v) :
    Trail 1 ⟨0x11e581,s⟩ ⟨0x11e585,s.set 2 (v % 2^16)⟩ := by
  subst v
  exact Gate.fire (x := s) (at_11e581 t) (by decide) (by decide) trivial

private theorem prepareBit {s : XSt} (t : Text s.m.mem) (v i : Nat)
    (r5 : s.r 5 = v) (eq : v / 4 = i) (lt : i < 16) :
    Trail 3 ⟨0x11e57d,s⟩ ⟨0x11e588,{ (s.set 5 i).set 2 (s.r 13 % 2^16) with
      cf := (s.r 13).testBit i, zf := decide (i = 0) }⟩ := by
  let q := { s.set 5 i with cf := v.testBit 1, zf := decide (i = 0) }
  let m := q.set 2 (s.r 13 % 2^16)
  have a := divideStep (s := s) t v i r5 eq
  have b := maskStep (s := q) t (s.r 13) rfl
  have c := testStep (m := m) t (s.r 13) i rfl rfl lt
  exact (a.join b).join c

private theorem reg5 (x : XSt) : (checked x).r 5 = offset (row x) := by
  let v := (touch (tested x) (addr CUR)).set 0 (row x)
  change ((v.set 5 (offset (row x))).set 9 (row x % 4)).r 5 = _
  simp only [set_r, show ¬(5 : Nat) = 9 by decide, ite_false, ite_true]

private theorem reg13 (x : XSt) : (checked x).r 13 = x.r 13 := rfl

theorem bit {x : XSt} (t : Text x.m.mem) (ok : InTable x) :
    Trail 4 ⟨0x11e57d,checked x⟩ (branch (Selected x) 0x11e58e (chosen x)) := by
  have eq := (indexed ok.1 ok.2).1
  have lt := (indexed ok.1 ok.2).2.1
  rw [eq] at lt
  have h := prepareBit (s := checked x) t (offset (row x)) (Scheduler.owner x) (reg5 x) eq lt
  rw [reg13 x] at h
  exact h.join (jumpBit (x := x) t)

#print axioms align
#print axioms bit

end FormLang.Architecture.ServiceResidentWitnessElf.Gate
