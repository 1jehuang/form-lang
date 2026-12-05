import FormLang.Front.Syntax
import FormLang.Stage1.Scan

/-!
# Front end, part 2: the lexer+parser as a machine program, proven against the
reference parser

`front` is a form-lang program (`Stmt`, so it runs on the ISA through
`compile_correct`). It reads the program text, one character per word, from
`TXT` (terminated by a `0` word) and writes the serialized program `ser s` to
`SelfHost.IN`, exactly where a stage 1 compiler (`CompilerSpec`) reads it.

It is one streaming loop with no stack: prefix syntax makes the parse a
token-by-token translation (`charStep`/`tokStep` from `Front.Syntax`), and
`Syntax.fin_lex_parse` shows that translation is `ser ∘ parse`.

Main theorem `front_correct`: if `parse cs = some s` then `front` terminates and
leaves `ser s` at `IN`. `front_then_compile` chains it with any verified stage 1
compiler: text in, machine image of `compile s` out.

Registers: `P=1 Q=2 C=3 V=4 H=5 K=6 Z=7 ONE=8`, scratch `9 10 11`.
-/

set_option linter.deprecated false

namespace FormLang.Front
open Isa SelfHost SelfHost.Stage1

def TXT : Nat := 0x80000

/-! ## The program -/

/-- Append one output word. -/
def emitW (v : Nat) : Stmt := li 9 v ⨾ stI 2 9 ⨾ addI 2 2 8
def emitL : List Nat → Stmt
  | [] => .skip
  | v :: vs => emitW v ⨾ emitL vs

def kwCode (k : Kw) : Stmt := emitL k.tmpl ⨾ li 6 k.k ⨾ li 7 k.z
/-- `r9 := (n - c) + (c - n)`, zero iff `c = n`. -/
def eqTest (n : Nat) : Stmt := li 9 n ⨾ subI 10 3 9 ⨾ subI 9 9 3 ⨾ addI 9 9 10
def kwChain : List Kw → Stmt
  | [] => .skip
  | k :: ks => eqTest k.code ⨾ .ifz 9 (kwCode k) (kwChain ks)

/-- Emit the pending numeral `V`, then pad if it was the last operand. -/
def numEmit : Stmt :=
  stI 2 4 ⨾ addI 2 2 8 ⨾ li 9 0 ⨾ stI 2 9 ⨾ subI 6 6 8 ⨾ .ifz 6 (addI 2 2 7 ⨾ li 7 0) .skip
def flush : Stmt := .ifz 5 .skip numEmit ⨾ li 4 0 ⨾ li 5 0
/-- `V := 10 V + (C - '0')`, using adds only. -/
def digit : Stmt :=
  addI 10 4 4 ⨾ addI 11 10 10 ⨾ addI 11 11 11 ⨾ addI 11 11 10 ⨾ li 10 48 ⨾ subI 10 3 10 ⨾
  addI 4 11 10 ⨾ li 5 1
/-- `r9 := (48 - C) + (C - 57)`, zero iff `C` is a digit. -/
def digTest : Stmt := li 9 48 ⨾ subI 9 9 3 ⨾ li 10 57 ⨾ subI 10 3 10 ⨾ addI 9 9 10
def body : Stmt := digTest ⨾ .ifz 9 digit (flush ⨾ kwChain allKw)

/-- **The front end.** -/
def front : Stmt :=
  li 1 TXT ⨾ li 2 IN ⨾ li 8 1 ⨾ li 4 0 ⨾ li 5 0 ⨾ li 6 0 ⨾ li 7 0 ⨾ ldI 3 1 ⨾
  .whilenz 3 (body ⨾ addI 1 1 8 ⨾ ldI 3 1) ⨾ body

/-! ## Representation of the transducer state -/

structure Rep (acc : Option Nat) (x : X) (st : MSt) : Prop where
  v : st.regs 4 = acc.getD 0
  h : st.regs 5 = if acc.isSome then 1 else 0
  k : st.regs 6 = x.K
  z : st.regs 7 = x.Z
  zle : x.Z ≤ 1
  one : st.regs 8 = 1
  q : st.regs 2 = IN + x.out.length
  out : At st.mem IN x.out

/-- Frame: the text pointer and everything below `IN` are untouched. -/
def Fr (st st' : MSt) : Prop :=
  st'.regs 1 = st.regs 1 ∧ st'.regs 3 = st.regs 3 ∧ ∀ a < IN, st'.mem a = st.mem a

theorem Fr.trans {a b c : MSt} (h1 : Fr a b) (h2 : Fr b c) : Fr a c :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, fun x hx => (h2.2.2 x hx).trans (h1.2.2 x hx)⟩

theorem LF_emitL : ∀ vs, LoopFree (emitL vs) = true
  | [] => rfl
  | _ :: vs => by simp [emitL, emitW, LoopFree, li, stI, addI, LF_emitL vs]

theorem emitL_spec : ∀ (vs : List Nat) (st : MSt), st.regs 8 = 1 →
    let st' := lrun (emitL vs) st
    st'.regs 2 = st.regs 2 + vs.length ∧ (∀ r, r ≠ 2 → r ≠ 9 → st'.regs r = st.regs r) ∧
    At st'.mem (st.regs 2) vs ∧ ∀ a < st.regs 2, st'.mem a = st.mem a
  | [], st, _ => by simp [emitL, lrun]
  | v :: vs, st, h8 => by
    intro st'
    obtain ⟨h2, hr, hat, hm⟩ := emitL_spec vs (lrun (emitW v) st) (by simp [emitW, lrun, li, stI, addI, execB, h8])
    have e : st' = lrun (emitL vs) (lrun (emitW v) st) := rfl
    have w2 : (lrun (emitW v) st).regs 2 = st.regs 2 + 1 := by
      simp [emitW, lrun, li, stI, addI, execB, h8]
    have wm : (lrun (emitW v) st).mem = upd st.mem (st.regs 2) v := by
      simp [emitW, lrun, li, stI, addI, execB]
    refine ⟨by rw [e, h2, w2]; simp; omega, fun r a b => ?_, ?_, fun a ha => ?_⟩
    · rw [e, hr r a b]; simp [emitW, lrun, li, stI, addI, execB, a, b]
    · rw [e, At_cons]; refine ⟨?_, by rw [← w2]; exact hat⟩
      rw [hm _ (by omega), wm]; simp
    · rw [e, hm _ (by omega), wm]; simp; omega

theorem At_app_frame {m m' : Nat → Nat} {a : Nat} {xs ys : List Nat} (h : At m a xs)
    (hm : ∀ k < a + xs.length, m' k = m k) (hy : At m' (a + xs.length) ys) : At m' a (xs ++ ys) :=
  At_append.2 ⟨At_frame h fun k _ hk => hm k hk, hy⟩

/-! ## Pieces -/

theorem kwCode_spec (k : Kw) (x : X) (st : MSt) (hr : Rep none x st) :
    Rep none (tokStep x (.kw k)) (lrun (kwCode k) st) ∧ Fr st (lrun (kwCode k) st) := by
  obtain ⟨h2, hr', hat, hm⟩ := emitL_spec k.tmpl st hr.one
  have zle : k.z ≤ 1 := by cases k <;> decide
  have e : lrun (kwCode k) st = execB (.li 7 k.z) (execB (.li 6 k.k) (lrun (emitL k.tmpl) st)) := rfl
  rw [e]
  refine ⟨⟨?_, ?_, ?_, ?_, zle, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · simp [execB, hr' 4 (by decide) (by decide), hr.v]
  · simp [execB, hr' 5 (by decide) (by decide), hr.h]
  · simp [execB, tokStep]
  · simp [execB, tokStep]
  · simp [execB, hr' 8 (by decide) (by decide), hr.one]
  · simp [execB, tokStep]; rw [h2, hr.q]; omega
  · rw [hr.q] at hm hat
    simpa [execB, tokStep] using At_app_frame hr.out hm hat
  · simp [execB, hr' 1 (by decide) (by decide)]
  · simp [execB, hr' 3 (by decide) (by decide)]
  · intro a ha; simp [execB]; exact hm a (by rw [hr.q]; omega)

theorem kwChain_spec (c : Nat) : ∀ (ks : List Kw) (x : X) (st : MSt), Rep none x st → st.regs 3 = c →
    Rep none (match ks.find? (·.code = c) with | some k => tokStep x (.kw k) | none => x)
      (lrun (kwChain ks) st) ∧ Fr st (lrun (kwChain ks) st)
  | [], x, st, hr, _ => by simp [kwChain, lrun, Fr]; exact hr
  | k :: ks, x, st, hr, hc => by
    let st1 := lrun (eqTest k.code) st
    have e1 : (lrun (kwChain (k :: ks)) st) =
        if st1.regs 9 = 0 then lrun (kwCode k) st1 else lrun (kwChain ks) st1 := rfl
    have r9 : st1.regs 9 = 0 ↔ k.code = c := by
      simp [st1, eqTest, lrun, li, subI, addI, execB, hc]; omega
    have hr1 : Rep none x st1 :=
      ⟨by simp [st1, eqTest, lrun, li, subI, addI, execB, hr.v],
       by simp [st1, eqTest, lrun, li, subI, addI, execB, hr.h],
       by simp [st1, eqTest, lrun, li, subI, addI, execB, hr.k],
       by simp [st1, eqTest, lrun, li, subI, addI, execB, hr.z], hr.zle,
       by simp [st1, eqTest, lrun, li, subI, addI, execB, hr.one],
       by simp [st1, eqTest, lrun, li, subI, addI, execB, hr.q],
       by simpa [st1, eqTest, lrun, li, subI, addI, execB] using hr.out⟩
    have f1 : Fr st st1 := by simp [Fr, st1, eqTest, lrun, li, subI, addI, execB]
    have hc1 : st1.regs 3 = c := by simp [st1, eqTest, lrun, li, subI, addI, execB, hc]
    rw [e1]
    by_cases h : k.code = c
    · have := kwCode_spec k x st1 hr1
      simp only [List.find?_cons, h, decide_true, r9.2 h, if_true]
      exact ⟨this.1, f1.trans this.2⟩
    · have := kwChain_spec c ks x st1 hr1 hc1
      have : ¬ st1.regs 9 = 0 := fun e => h (r9.1 e)
      simp only [List.find?_cons, h, decide_false, this, if_false]
      exact ⟨(kwChain_spec c ks x st1 hr1 hc1).1, f1.trans (kwChain_spec c ks x st1 hr1 hc1).2⟩

def flushX (acc : Option Nat) (x : X) : X :=
  match acc with | some v => tokStep x (.num v) | none => x

theorem flush_spec (acc : Option Nat) (x : X) (st : MSt) (hr : Rep acc x st) :
    Rep none (flushX acc x) (lrun flush st) ∧ Fr st (lrun flush st) := by
  cases acc with
  | none =>
    have h5 := hr.h; simp at h5
    have e : lrun flush st = execB (.li 5 0) (execB (.li 4 0) st) := by simp [flush, lrun, h5, li]
    rw [e]
    exact ⟨⟨by simp [execB], by simp [execB], by simp [execB, hr.k, flushX], by simp [execB, hr.z, flushX], hr.zle,
      by simp [execB, hr.one], by simp [execB, hr.q, flushX], by simpa [execB, flushX] using hr.out⟩, by simp [Fr, execB]⟩
  | some v =>
    have h5 := hr.h; simp at h5
    have hv := hr.v; simp at hv
    have hq := hr.q
    have hat := hr.out
    have hz := hr.zle
    have hm1 : At (upd st.mem (IN + x.out.length) v) IN (x.out ++ [v]) := At_snoc hat v
    have hm2 : At (upd (upd st.mem (IN + x.out.length) v) (IN + x.out.length + 1) 0) IN (x.out ++ [v]) :=
      At_upd_out hm1 (by simp; omega)
    have hm3 : At (upd (upd st.mem (IN + x.out.length) v) (IN + x.out.length + 1) 0) IN (x.out ++ [v] ++ [0]) := by
      have := At_snoc hm1 0; simpa [Nat.add_assoc] using this
    by_cases hk : x.K - 1 = 0
    · have hz7 := hr.z
      rcases (by omega : x.Z = 0 ∨ x.Z = 1) with h | h <;> rw [h] at hz7 <;>
        simp [flush, numEmit, lrun, li, stI, addI, subI, execB, h5, hv, hq, hr.one, hr.k, hk, flushX,
          tokStep, Fr, hz7, h] <;>
        refine ⟨⟨by simp, by simp, by simp, by simp, by simp, by simp [hr.one], by simp; omega, ?_⟩, ?_⟩
      · exact hm2
      · intro a ha; rw [if_neg (by omega), if_neg (by omega)]
      · simpa using hm3
      · intro a ha; rw [if_neg (by omega), if_neg (by omega)]
    · simp [flush, numEmit, lrun, li, stI, addI, subI, execB, h5, hv, hq, hr.one, hr.k, hk, flushX, tokStep, Fr]
      refine ⟨⟨by simp, by simp, by simp, by simp [hr.z], hz, by simp [hr.one], by simp; omega, hm2⟩, ?_⟩
      intro a ha; rw [if_neg (by omega), if_neg (by omega)]

theorem digit_spec (c : Nat) (acc : Option Nat) (x : X) (st : MSt) (hr : Rep acc x st) (hc : st.regs 3 = c) :
    Rep (some (acc.getD 0 * 10 + (c - 48))) x (lrun digit st) ∧ Fr st (lrun digit st) := by
  have hv := hr.v
  simp [digit, lrun, li, addI, subI, execB, Fr]
  refine ⟨?_, by simp, by simp [hr.k], by simp [hr.z], hr.zle, by simp [hr.one], by simp [hr.q], hr.out⟩
  simp [hv, hc]; omega

theorem body_spec (c : Nat) (acc : Option Nat) (x : X) (st : MSt) (hr : Rep acc x st) (hc : st.regs 3 = c) :
    Rep (charStep c (acc, x)).1 (charStep c (acc, x)).2 (lrun body st) ∧ Fr st (lrun body st) := by
  let st1 := lrun digTest st
  have e1 : lrun body st = if st1.regs 9 = 0 then lrun digit st1 else lrun (kwChain allKw) (lrun flush st1) := rfl
  have r9 : st1.regs 9 = 0 ↔ isDigit c = true := by
    simp [st1, digTest, lrun, li, subI, addI, execB, hc, isDigit]; omega
  have hr1 : Rep acc x st1 :=
    ⟨by simp [st1, digTest, lrun, li, subI, addI, execB, hr.v],
     by simp [st1, digTest, lrun, li, subI, addI, execB, hr.h],
     by simp [st1, digTest, lrun, li, subI, addI, execB, hr.k],
     by simp [st1, digTest, lrun, li, subI, addI, execB, hr.z], hr.zle,
     by simp [st1, digTest, lrun, li, subI, addI, execB, hr.one],
     by simp [st1, digTest, lrun, li, subI, addI, execB, hr.q],
     by simpa [st1, digTest, lrun, li, subI, addI, execB] using hr.out⟩
  have f1 : Fr st st1 := by simp [Fr, st1, digTest, lrun, li, subI, addI, execB]
  have hc1 : st1.regs 3 = c := by simp [st1, digTest, lrun, li, subI, addI, execB, hc]
  rw [e1]
  by_cases hd : isDigit c = true
  · rw [if_pos (r9.2 hd)]
    have := digit_spec c acc x st1 hr1 hc1
    simp only [charStep, hd, if_true]
    exact ⟨this.1, f1.trans this.2⟩
  · rw [if_neg (fun e => hd (r9.1 e))]
    obtain ⟨hf, ff⟩ := flush_spec acc x st1 hr1
    obtain ⟨hk, fk⟩ := kwChain_spec c allKw _ _ hf (by rw [ff.2.1, hc1])
    simp only [charStep, hd, Bool.false_eq_true, if_false]
    refine ⟨?_, f1.trans (ff.trans fk)⟩
    cases acc <;> exact hk

/-! ## The loop and the main theorem -/

def LoopInv (cs0 : List Nat) (mt : Nat → Nat) (n : Nat) (st : MSt) : Prop :=
  ∃ rest acc x, rest.length = n ∧ (∀ c ∈ rest, c ≠ 0) ∧ At st.mem (st.regs 1) (rest ++ [0]) ∧
    st.regs 1 + rest.length < IN ∧ st.regs 3 = (rest ++ [0]).headD 0 ∧ Rep acc x st ∧
    fin rest (acc, x) = fin cs0 (none, ⟨0, 0, []⟩) ∧ (∀ a < IN, st.mem a = mt a)

theorem At_frame_lt {m m' : Nat → Nat} {a : Nat} {xs : List Nat} (h : At m a xs)
    (hm : ∀ k < IN, m' k = m k) (hl : a + xs.length ≤ IN) : At m' a xs :=
  At_frame h fun k _ hk => hm k (by omega)

theorem LF_body : LoopFree body = true := rfl

theorem rep_regs {acc : Option Nat} {x : X} {st st' : MSt} (h : Rep acc x st) (hm : st'.mem = st.mem)
    (hr : ∀ r, r ≠ 1 → r ≠ 3 → st'.regs r = st.regs r) : Rep acc x st' :=
  ⟨by rw [hr 4 (by decide) (by decide)]; exact h.v, by rw [hr 5 (by decide) (by decide)]; exact h.h,
   by rw [hr 6 (by decide) (by decide)]; exact h.k, by rw [hr 7 (by decide) (by decide)]; exact h.z, h.zle,
   by rw [hr 8 (by decide) (by decide)]; exact h.one, by rw [hr 2 (by decide) (by decide)]; exact h.q,
   by rw [hm]; exact h.out⟩

/-- **Front-end correctness.** Text `cs` (no `0` characters, `0`-terminated at
`TXT`, below `IN`) that the reference parser accepts as `s` makes `front`
terminate with exactly `ser s` at `IN`. -/
theorem front_correct (cs : List Nat) (s : Stmt) (hp : parse cs = some s) (hz : ∀ c ∈ cs, c ≠ 0)
    (st : MSt) (hin : At st.mem TXT (cs ++ [0])) (hlen : TXT + cs.length < IN) :
    Runs front st fun st' => At st'.mem IN (ser s) := by
  have hfin := fin_lex_parse hp
  simp only [front]
  repeat (apply Runs.seq; apply Runs.lf rfl)
  apply Runs.seq
  refine Runs.loop (LoopInv cs st.mem) _ ?_ ?_ cs.length _ ?_
  · -- exit: the terminator; one more `body` flushes
    rintro n st' ⟨rest, acc, x, -, hz', -, -, h3, hr, hf, -⟩ h0
    cases rest with
    | cons c rest => simp at h3; exact absurd (h3 ▸ h0) (hz' c (by simp))
    | nil =>
      simp at h3
      apply Runs.lf LF_body
      have := (body_spec 0 acc x st' hr (by rw [h3])).1
      have e : (charStep 0 (acc, x)).2 = ⟨0, 0, ser s⟩ := by rw [← hfin, ← hf]; rfl
      rw [e] at this; exact this.out
  · -- one character
    rintro n st' ⟨rest, acc, x, hn, hz', hat, hlt, h3, hr, hf, hmt⟩ h0
    cases rest with
    | nil => simp at h3; exact absurd h3 h0
    | cons c rest =>
      simp at h3
      apply Runs.lf (by rw [show (body ⨾ addI 1 1 8 ⨾ ldI 3 1) = Stmt.seq body _ from rfl]; simp [LoopFree, LF_body, addI, ldI])
      obtain ⟨hr1, f1, f3, fm⟩ := body_spec c acc x st' hr h3
      have hone := hr1.one
      refine ⟨rest.length, by simp at hn; omega, rest, _, _, rfl, fun d hd => hz' d (by simp [hd]), ?_, ?_, ?_,
        rep_regs hr1 ?_ ?_, ?_, ?_⟩
      · have := (At_cons.1 hat).2
        have h' : At (lrun body st').mem (st'.regs 1 + 1) (rest ++ [0]) :=
          At_frame_lt this (fun k hk => fm k hk) (by simp at hlt ⊢; omega)
        simpa [lrun, addI, ldI, execB, f1, hone] using h'
      · simp [lrun, addI, ldI, execB, f1, hone]; simp at hlt; omega
      · have := (At_cons.1 hat).2
        have h' : At (lrun body st').mem (st'.regs 1 + 1) (rest ++ [0]) :=
          At_frame_lt this (fun k hk => fm k hk) (by simp at hlt ⊢; omega)
        cases rest with
        | nil => simpa [lrun, addI, ldI, execB, f1, hone] using (At_cons.1 h').1
        | cons d rest => simpa [lrun, addI, ldI, execB, f1, hone] using (At_cons.1 h').1
      · simp [lrun, addI, ldI, execB]
      · intro r h1 h3; simp [lrun, addI, ldI, execB, h1, h3]
      · rw [← hf]; rfl
      · intro a ha; simp [lrun, addI, ldI, execB]; rw [fm a ha]; exact hmt a ha
  · -- initialization
    refine ⟨cs, none, ⟨0, 0, []⟩, rfl, hz, ?_, ?_, ?_, ?_, rfl, ?_⟩
    · simpa [lrun, li, ldI, execB] using hin
    · simp [lrun, li, ldI, execB]; omega
    · cases cs with
      | nil => simpa [lrun, li, ldI, execB] using (At_cons.1 hin).1
      | cons c cs => simpa [lrun, li, ldI, execB] using (At_cons.1 hin).1
    · exact ⟨by simp [lrun, li, ldI, execB], by simp [lrun, li, ldI, execB],
        by simp [lrun, li, ldI, execB], by simp [lrun, li, ldI, execB], by decide,
        by simp [lrun, li, ldI, execB], by simp [lrun, li, ldI, execB], by simp⟩
    · intro a _; simp [lrun, li, ldI, execB]

/-- **Text to machine image.** The front end followed by any verified stage 1
compiler: text accepted as `s` ends as the image of `compile s` at `OUT`. -/
theorem front_then_compile {p : Stmt} (hp : CompilerSpec p) (cs : List Nat) (s : Stmt)
    (hparse : parse cs = some s) (hz : ∀ c ∈ cs, c ≠ 0) (st : MSt) (hin : At st.mem TXT (cs ++ [0]))
    (hlen : TXT + cs.length < IN) :
    ∃ st' c, Eval (.seq front p) st st' c ∧ At st'.mem OUT (assemble (compile s)) := by
  obtain ⟨st1, c1, e1, h1⟩ := front_correct cs s hparse hz st hin hlen
  obtain ⟨st2, c2, e2, h2⟩ := hp s st1 h1
  exact ⟨st2, _, .seq e1 e2, h2⟩

end FormLang.Front
