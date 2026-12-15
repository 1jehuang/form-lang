import FormLang.Stage2.SafeLink

namespace FormLang.Stage2.FrontArithmetic
open Isa Front SelfHost SelfHost.Stage1
open SafeLink

private theorem emit_ok (vs : List Nat) (s : MSt) (one : s.regs 8 = 1) (lo : 0x1200 ≤ s.regs 2)
    (room : s.regs 2 + vs.length < Resource.memoryEnd) : OK (emitL vs) s := by
  induction vs generalizing s with
  | nil => exact True.intro
  | cons v vs ih =>
    simp only [List.length_cons, Resource.memoryEnd] at room
    rw [emitL, OK]
    constructor
    · simp [Front.emitW, OK, li, stI, addI, SafeAt, Resource.memoryEnd, lrun, execB, one]
      omega
    · apply ih
      · exact one
      · change _ ≤ s.regs 2 + s.regs 8; omega
      simp [Front.emitW, li, stI, addI, Resource.memoryEnd, lrun, execB, one]
      omega

private theorem chain_ok (ks : List Kw) (s : MSt) (one : s.regs 8 = 1) (lo : 0x1200 ≤ s.regs 2)
    (bound : s.regs 3 < 2^32) (room : s.regs 2 + 5 < Resource.memoryEnd) :
    OK (kwChain ks) s := by
  induction ks generalizing s with
  | nil => exact True.intro
  | cons k ks ih =>
    rw [kwChain, OK, OK]
    constructor
    · have code : k.code < 128 := by cases k <;> decide
      simp [eqTest, OK, li, subI, addI, SafeAt, lrun, execB]
      omega
    · split
      · rw [kwCode, OK]
        refine ⟨emit_ok _ _ one lo ?_, True.intro, True.intro⟩
        have len : k.tmpl.length ≤ 5 := by cases k <;> decide
        exact Nat.lt_of_le_of_lt (Nat.add_le_add_left len _) room
      · exact ih _ one lo bound room

-- A pending numeral can advance the output by one word plus one padding word.
private theorem flush_ok (s : MSt) (one : s.regs 8 = 1) (lo : 0x1200 ≤ s.regs 2) (pad : s.regs 7 ≤ 1)
    (bound : s.regs 3 < 2^32) (room : s.regs 2 + 8 < Resource.memoryEnd) :
    OK (.seq flush (kwChain allKw)) s := by
  unfold Resource.memoryEnd at room
  rw [OK]
  constructor
  · simp [flush, numEmit, OK, li, stI, addI, subI, SafeAt, Resource.memoryEnd, lrun, execB, one]
    omega
  · apply chain_ok
    all_goals
      by_cases h : s.regs 5 = 0 <;> by_cases k : s.regs 6 - 1 = 0 <;>
        simp [flush, numEmit, lrun, li, stI, addI, subI, execB, h, one, k, Resource.memoryEnd] <;> omega

theorem body_ok {a x s} (rep : Front.Rep a x s) (bound : s.regs 3 < 2^32)
    (room : s.regs 2 + 8 < Resource.memoryEnd)
    (digit : isDigit (s.regs 3) = true → a.getD 0 * 10 + (s.regs 3 - 48) < 2^64) :
    SafeLink.OK Front.body s := by
  rw [Front.body, OK, OK]
  constructor
  · simp [digTest, OK, li, subI, addI, SafeAt, lrun, execB]
    omega
  · split
    next h =>
      have hd := digit (by
        simp [digTest, li, subI, addI, lrun, execB] at h
        simp [isDigit]; omega)
      simp [Front.digit, digTest, OK, li, subI, addI, SafeAt, lrun, execB, rep.v]
      omega
    next =>
      have lo : 0x1200 ≤ s.regs 2 := by rw [rep.q]; unfold IN; omega
      exact flush_ok _ rep.one lo (Nat.le_trans (Nat.le_of_eq rep.z) rep.zle) bound room

end FormLang.Stage2.FrontArithmetic
