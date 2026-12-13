import FormLang.Stage2.SafeLink

namespace FormLang.Stage2.FrontArithmetic
open Isa Front SelfHost SelfHost.Stage1
open SafeLink
open Backend.Rv64 (Safe)

private theorem emit_ok (vs : List Nat) (s : MSt) (one : s.regs 8 = 1)
    (room : s.regs 2 + vs.length < Resource.memoryEnd) : OK (emitL vs) s := by
  induction vs generalizing s with
  | nil => exact True.intro
  | cons v vs ih =>
    simp only [List.length_cons, Resource.memoryEnd] at room
    rw [emitL, OK]
    constructor
    · simp [Front.emitW, OK, li, stI, addI, Safe, Resource.memoryEnd, lrun, execB, one]
      omega
    · apply ih
      · exact one
      simp [Front.emitW, li, stI, addI, Resource.memoryEnd, lrun, execB, one]
      omega

private theorem chain_ok (ks : List Kw) (s : MSt) (one : s.regs 8 = 1)
    (bound : s.regs 3 < 2^32) (room : s.regs 2 + 5 < Resource.memoryEnd) :
    OK (kwChain ks) s := by
  induction ks generalizing s with
  | nil => exact True.intro
  | cons k ks ih =>
    rw [kwChain, OK, OK]
    constructor
    · have code : k.code < 128 := by cases k <;> decide
      simp [eqTest, OK, li, subI, addI, Safe, lrun, execB]
      omega
    · split
      · rw [kwCode, OK]
        refine ⟨emit_ok _ _ one ?_, True.intro, True.intro⟩
        have len : k.tmpl.length ≤ 5 := by cases k <;> decide
        exact Nat.lt_of_le_of_lt (Nat.add_le_add_left len _) room
      · exact ih _ one bound room

-- A pending numeral can advance the output by one word plus one padding word.
private theorem flush_ok (s : MSt) (one : s.regs 8 = 1) (pad : s.regs 7 ≤ 1)
    (bound : s.regs 3 < 2^32) (room : s.regs 2 + 8 < Resource.memoryEnd) :
    OK (.seq flush (kwChain allKw)) s := by
  unfold Resource.memoryEnd at room
  rw [OK]
  constructor
  · simp [flush, numEmit, OK, li, stI, addI, subI, Safe, Resource.memoryEnd, lrun, execB, one]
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
  · simp [digTest, OK, li, subI, addI, Safe, lrun, execB]
    omega
  · split
    next h =>
      have hd := digit (by
        simp [digTest, li, subI, addI, lrun, execB] at h
        simp [isDigit]; omega)
      simp [Front.digit, digTest, OK, li, subI, addI, Safe, lrun, execB, rep.v]
      omega
    next => exact flush_ok _ rep.one (Nat.le_trans (Nat.le_of_eq rep.z) rep.zle) bound room

end FormLang.Stage2.FrontArithmetic
