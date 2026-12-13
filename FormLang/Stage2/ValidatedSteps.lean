import FormLang.Stage2.ValidatedProgram
import FormLang.Stage2.ValidatedTokens

/-! Register representation and one-token simulation for the Sys validator. -/
namespace FormLang.Stage2.Validated
open Isa Front SelfHost SelfHost.Stage1 Program

/-- Register file representation of the token automaton. -/
def Rep (s : MSt) (q : Q) : Prop :=
  let r := s.regs
  match q with
  | .bad => r 23 ≠ 0
  | .args n m => r 23 = 0 ∧ r 6 = n ∧ r 7 = m ∧ m ≤ 3
  | .header n => r 23 = 0 ∧ r 6 = n ∧ r 7 = 4
  | .raw n k => r 23 = 0 ∧ r 6 = n ∧ r 7 = 5 ∧ r 12 = k+1
  | .one n k op => r 23 = 0 ∧ r 6 = n ∧ r 7 = 6 ∧ r 12 = k+1 ∧ r 17 = op
  | .two n k op a => r 23 = 0 ∧ r 6 = n ∧ r 7 = 7 ∧ r 12 = k+1 ∧ r 17 = op ∧ r 18 = a
  | .three n k op a b => r 23 = 0 ∧ r 6 = n ∧ r 7 = 8 ∧ r 12 = k+1 ∧ r 17 = op ∧ r 18 = a ∧ r 19 = b

theorem Rep.status {s q} (h : Rep s q) : s.regs 23 = 0 ↔ q ≠ .bad := by
  cases q <;> simp [Rep] at h ⊢ <;> simp [h]

theorem Rep.frame {s t : MSt} {q} (h : Rep s q)
    (h6 : t.regs 6 = s.regs 6) (h7 : t.regs 7 = s.regs 7) (h12 : t.regs 12 = s.regs 12)
    (h17 : t.regs 17 = s.regs 17) (h18 : t.regs 18 = s.regs 18) (h19 : t.regs 19 = s.regs 19)
    (h23 : t.regs 23 = s.regs 23) : Rep t q := by
  cases q <;> simpa [Rep,h6,h7,h12,h17,h18,h19,h23] using h

def Same (s t : MSt) : Prop := t.mem = s.mem ∧ t.regs 1 = s.regs 1 ∧ t.regs 2 = s.regs 2 ∧
  t.regs 3 = s.regs 3 ∧ t.regs 4 = s.regs 4 ∧ t.regs 5 = s.regs 5 ∧ t.regs 8 = s.regs 8

private theorem record_run (s : MSt) : lrun record.stmt s =
    ⟨upd s.regs 23 (if PrefixCheck.canonical (s.regs 17) (s.regs 18) (s.regs 19) (s.regs 20)
      then 0 else 1), s.mem⟩ := by
  unfold record; dsimp only; exact SysCanonical.check_run s

attribute [local simp] Program.seq branch Program.li add sub fail nop lrun execB Same

private theorem last_spec (s : MSt) (n k op a b : Nat) (h : Rep s (.three n k op a b))
    (z : s.regs 2 = 0) (o : s.regs 8 = 1) :
    let t := lrun last.stmt s
    Same s t ∧ Rep t (number (s.regs 4) (.three n k op a b)) := by
  simp [Rep] at h
  cases k <;> cases e : PrefixCheck.canonical op a b (s.regs 4) <;>
    simp [last,Program.copy,record_run,number,Rep,h,z,o,e,startRaw]

theorem numeric_spec (s : MSt) (q : Q) (h : Rep s q) (ok : q ≠ .bad)
    (z : s.regs 2 = 0) (o : s.regs 8 = 1) :
    let t := lrun numeric.stmt s
    Same s t ∧ Rep t (number (s.regs 4) q) := by
  cases q with
  | bad => contradiction
  | args n m =>
    simp [Rep] at h
    match m with
    | 0 | 1 | 2 | 3 => simp [numeric,h,o,Rep,number]
    | _+4 => omega
  | header n =>
    simp [Rep] at h
    cases e : s.regs 4 <;> simp [numeric,header,Program.copy,h,o,z,e,Rep,number,startRaw]
  | raw n k | one n k _ | two n k _ _ =>
    simp [Rep] at h
    simp [numeric,field,Program.copy,h,o,z,Rep,number]
  | three n k op a b =>
    let t := lrun (Program.seq (Program.li 9 3) (Program.seq (sub 9 7 9)
      (Program.seq (sub 9 9 8) (Program.seq (sub 9 9 8) (Program.seq (sub 9 9 8) (sub 9 9 8)))))).stmt s
    have ht : Rep t (.three n k op a b) := h.frame rfl rfl rfl rfl rfl rfl rfl
    have hl := last_spec t n k op a b ht z o
    simp [Rep] at h
    simpa [numeric,h,o,t] using hl

private theorem keyword_spec (s : MSt) (q : Q) (k : Kw) (h : Rep s q) (ok : q ≠ .bad) (o : s.regs 8 = 1) :
    let t := lrun (keyword k).stmt s
    Same s t ∧ Rep t (key k q) := by
  cases q with
  | args n m =>
    simp [Rep] at h
    cases m with
    | zero =>
      cases n with
      | zero => simp [keyword,h,Rep,key]
      | succ n => cases k <;> simp [keyword,h,Rep,key,takeKw,beginKw,Kw.k,o]
    | succ m => simp [keyword,h,Rep,key]
  | bad => contradiction
  | _ => simp [Rep] at h; simp [keyword,h,Rep,key]

def applyKey (q : Q) : Option Kw → Q
  | none => q
  | some k => key k q

theorem chain_spec (s : MSt) (q : Q) (ks : List Kw) (h : Rep s q) (ok : q ≠ .bad) (o : s.regs 8 = 1) :
    let t := lrun (chain ks).stmt s
    Same s t ∧ Rep t (applyKey q (ks.find? (·.code = s.regs 3))) := by
  induction ks generalizing s with
  | nil => simpa [chain,applyKey,Stmt.skip] using h
  | cons k ks ih =>
    let t := lrun (Program.eqTest k.code).stmt s
    have ht : Rep t q := h.frame rfl rfl rfl rfl rfl rfl rfl
    have z : t.regs 9 = 0 ↔ k.code = s.regs 3 := by simp [t,Program.eqTest]; omega
    change Same s (if t.regs 9 = 0 then _ else _) ∧ Rep (if t.regs 9 = 0 then _ else _) _
    simp only [z,List.find?_cons]
    by_cases he : k.code = s.regs 3
    · simp only [ite_eq_left he,decide_eq_true he]; exact keyword_spec t q k ht ok o
    · simp only [he,ite_false,decide_false]; exact ih t ht o

private theorem free_record : LoopFree record.stmt = true := by
  unfold record; dsimp only; exact SysCanonical.check_free

private theorem free_chain (ks : List Kw) : LoopFree (chain ks).stmt = true := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    have kw : LoopFree (takeKw k).stmt = true := by cases k <;> rfl
    simp [chain,Program.eqTest,keyword,LoopFree,kw,ih]

theorem free_flush : LoopFree Program.flush.stmt = true := by
  simp [Program.flush,numeric,header,field,Program.copy,last,LoopFree,free_record,Stmt.skip]

theorem free_character : LoopFree character.stmt = true := by
  simp [character,digitTest,checkedDigit,Program.digit,LoopFree,free_flush,free_chain,Stmt.skip]

end FormLang.Stage2.Validated
