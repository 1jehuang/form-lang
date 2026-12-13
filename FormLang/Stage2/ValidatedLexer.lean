import FormLang.Stage2.ValidatedSteps

/-! Character-level simulation. A decimal prefix that exceeds the word
bound cannot be repaired by later digits or separators. Other non-keyword
characters are whitespace, exactly as in `Front.lexGo`. -/
namespace FormLang.Stage2.Validated
open Isa Front SelfHost SelfHost.Stage1 Program

def Fits (ts : List Tok) := ∀ n, Tok.num n ∈ ts → n < 2^64

def Good (q : Q) (acc : Option Nat) (cs : List Nat) :=
  accept q (lexGo cs acc) ∧ Fits (lexGo cs acc)

private theorem overflow (cs : List Nat) (v : Nat) (large : 2^64 ≤ v) : ¬ Fits (lexGo cs (some v)) := by
  induction cs generalizing v with
  | nil => intro h; exact Nat.not_lt.mpr large (h v (by simp [lexGo]))
  | cons c cs ih =>
    rw [lexGo]; split
    · apply ih; simp; omega
    · intro h; exact Nat.not_lt.mpr large (h v (by simp))

def pending (q : Q) : Option Nat → Q
  | none => q
  | some n => number n q

structure Data (s : MSt) (q : Q) (acc : Option Nat) : Prop where
  rep : Rep s q
  zero : s.regs 2 = 0
  one : s.regs 8 = 1
  value : s.regs 4 = acc.getD 0
  flag : s.regs 5 = if acc.isSome then 1 else 0
  small : acc.getD 0 < 2^64

theorem Data.frame {s t q a} (d : Data s q a) (h : Same s t) (r : Q) (p : Rep t r) : Data t r a := by
  obtain ⟨_,_,z,_,v,f,o⟩ := h
  exact ⟨p,z.trans d.zero,o.trans d.one,v.trans d.value,f.trans d.flag,d.small⟩

private theorem good_sep (c : Nat) (cs : List Nat) (q : Q) (a : Option Nat)
    (nd : ¬ isDigit c) (small : a.getD 0 < 2^64) :
    Good q a (c::cs) ↔ Good (applyKey (pending q a) (kwOf c)) none cs := by
  cases a <;> cases e : kwOf c <;>
    simp [Good,lexGo,nd,e,accept,Fits,pending,applyKey] at small ⊢ <;> grind

attribute [local simp] Program.seq branch Program.li add sub fail nop lrun execB

theorem flush_spec (s : MSt) (q : Q) (a : Option Nat) (d : Data s q a) (ok : q ≠ .bad) :
    let t := lrun Program.flush.stmt s
    t.mem = s.mem ∧ t.regs 1 = s.regs 1 ∧ t.regs 3 = s.regs 3 ∧ Data t (pending q a) none := by
  let t := if s.regs 5 = 0 then s else lrun numeric.stmt s
  have mid : Same s t ∧ Rep t (pending q a) := by
    cases a with
    | none => simp [t,d.flag,pending,Same,d.rep]
    | some n =>
      have h := numeric_spec s q d.rep ok d.zero d.one
      simpa [t,d.flag,pending,d.value] using h
  obtain ⟨⟨hm,hp,hz,hc,_,_,ho⟩,rep⟩ := mid
  have eq : lrun Program.flush.stmt s = lrun (Program.seq (Program.li 4 0) (Program.li 5 0)).stmt t := by
    simp [Program.flush,t,Stmt.skip]
  dsimp only
  rw [eq]
  exact ⟨hm,hp,hc,rep.frame rfl rfl rfl rfl rfl rfl rfl,hz.trans d.zero,ho.trans d.one,rfl,rfl,by decide⟩

def CharPost (s t : MSt) (q : Q) (a : Option Nat) (cs : List Nat) :=
  t.mem = s.mem ∧ t.regs 1 = s.regs 1 ∧ ∃ r b,
    Data t r b ∧ (Good q a (s.regs 3 :: cs) ↔ Good r b cs)

private theorem separator (s : MSt) (q : Q) (a : Option Nat) (cs : List Nat)
    (d : Data s q a) (ok : q ≠ .bad) (nd : ¬ isDigit (s.regs 3)) :
    CharPost s (lrun (Program.seq Program.flush (branch 23 (chain allKw) nop)).stmt s) q a cs := by
  have h := flush_spec s q a d ok
  dsimp only at h
  simp only [Program.seq,branch,nop,Stmt.skip,lrun]
  generalize lrun Program.flush.stmt s = t at h ⊢
  obtain ⟨hm,hp,hc,dt⟩ := h
  by_cases ht : pending q a = .bad
  · rw [ite_eq_right (mt dt.rep.status.mp (fun ne => ne ht))]
    refine ⟨hm,hp,_,_,dt,?_⟩
    rw [good_sep _ _ _ _ nd d.small,ht]
    cases kwOf (s.regs 3) <;> simp [applyKey,key,Good]
  · rw [ite_eq_left (dt.rep.status.mpr ht)]
    obtain ⟨fr,rep⟩ := chain_spec t _ allKw dt.rep ht dt.one
    have hw : t.regs 3 = s.regs 3 := hc
    refine ⟨fr.1.trans hm,fr.2.1.trans hp,_,_,dt.frame fr _ rep,?_⟩
    rw [good_sep _ _ _ _ nd d.small,hw]; rfl

private theorem decimal (s : MSt) (q : Q) (a : Option Nat) (cs : List Nat)
    (d : Data s q a) (hd : isDigit (s.regs 3)) :
    CharPost s (lrun checkedDigit.stmt s) q a cs := by
  let v := a.getD 0 * 10 + (s.regs 3 - 48)
  let u := lrun (Program.seq (Program.li 9 53) (Program.seq (sub 9 3 9)
    (Program.seq (branch 9 (Program.li 9 1844674407370955161) (Program.li 9 1844674407370955160)) (sub 9 4 9)))).stmt s
  have test : u.regs 9 = 0 ↔ v < 2^64 := by
    simp [u,v]; split <;> simp [d.value] <;> simp [isDigit] at hd <;> omega
  have eq : lrun checkedDigit.stmt s = if u.regs 9 = 0 then lrun Program.digit.stmt u else lrun fail.stmt u := rfl
  rw [eq]
  have fr : Same s u ∧ Rep u q := by
    simp [u,Same]; split <;> simp <;> exact d.rep.frame rfl rfl rfl rfl rfl rfl rfl
  generalize u = t at fr test ⊢
  have dt := d.frame fr.1 q fr.2
  obtain ⟨hm,hp,_,hc,_⟩ := fr.1
  by_cases small : v < 2^64
  · rw [ite_eq_left (test.mpr small)]
    refine ⟨hm,hp,q,some v,⟨dt.rep.frame rfl rfl rfl rfl rfl rfl rfl,dt.zero,dt.one,?_,rfl,small⟩,?_⟩
    · simp [Program.digit,dt.value,hc,v]; omega
    · simp [Good,lexGo,hd,v]
  · rw [ite_eq_right (mt test.mp small)]
    exact ⟨hm,hp,.bad,a,⟨by exact Nat.one_ne_zero,dt.zero,dt.one,dt.value,dt.flag,d.small⟩,
      by simp [Good,lexGo,hd,overflow cs v (Nat.le_of_not_lt small),show a.getD 0 * 10 + (s.regs 3 - 48) = v from rfl]⟩

theorem character_spec (s : MSt) (q : Q) (a : Option Nat) (cs : List Nat)
    (d : Data s q a) (ok : q ≠ .bad) : CharPost s (lrun character.stmt s) q a cs := by
  let t := lrun digitTest.stmt s
  have dt : Data t q a := ⟨d.rep.frame rfl rfl rfl rfl rfl rfl rfl,d.zero,d.one,d.value,d.flag,d.small⟩
  have test : t.regs 9 = 0 ↔ isDigit (s.regs 3) := by simp [t,digitTest,isDigit]; omega
  change CharPost s (if t.regs 9 = 0 then lrun checkedDigit.stmt t else
    lrun (Program.seq Program.flush (branch 23 (chain allKw) nop)).stmt t) q a cs
  by_cases hd : isDigit (s.regs 3)
  · rw [ite_eq_left (test.mpr hd)]; exact decimal t q a cs dt hd
  · rw [ite_eq_right (mt test.mp hd)]; exact separator t q a cs dt ok hd
end FormLang.Stage2.Validated
