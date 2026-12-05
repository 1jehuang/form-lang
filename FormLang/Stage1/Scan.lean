import FormLang.Stage1.Run

/-!
# Stage 1 decoder: scanning a serialized program

`scan` is a loop-only (stackless) decoder for the prefix code `ser`. Started on
`ser s` at address `P`, it leaves `P` just past `ser s` and `N` equal to
`(compile s).length`: the span of the input and the size of the output. It reads
memory only and touches registers `1..6` only.

The trick: a prefix code needs no stack to skip, only a count of pending
subtrees (`C`): `seq` and `ifz` add one, leaves remove one.

Registers: `P = 1, N = 2, C = 3, T = 4, X = 5, U = 6`.
-/

set_option linter.deprecated false

namespace FormLang.SelfHost.Stage1
open Isa

infixr:30 " ⨾ " => Stmt.seq
def li (r n : Nat) : Stmt := .basic (.li r n)
def addI (d a b : Nat) : Stmt := .basic (.add d a b)
def subI (d a b : Nat) : Stmt := .basic (.sub d a b)
def ldI (d a : Nat) : Stmt := .basic (.ld d a)
def stI (a v : Nat) : Stmt := .basic (.st a v)

/-- One decoding step (registers `P=1 N=2 C=3 T=4 X=5 U=6`). -/
def scanBody : Stmt :=
  ldI 4 1 ⨾
  .ifz 4 (li 5 5 ⨾ addI 1 1 5 ⨾ li 5 1 ⨾ addI 2 2 5 ⨾ subI 3 3 5)          -- basic
   (li 5 1 ⨾ subI 4 4 5 ⨾
    .ifz 4 (addI 1 1 5 ⨾ addI 3 3 5)                                       -- seq
    (subI 4 4 5 ⨾
     .ifz 4 (li 5 2 ⨾ addI 1 1 5 ⨾ addI 2 2 5 ⨾ li 5 1 ⨾ addI 3 3 5)       -- ifz
     (subI 4 4 5 ⨾
      .ifz 4 (li 5 2 ⨾ addI 1 1 5 ⨾ addI 2 2 5)                            -- while
      (addI 4 1 5 ⨾ ldI 4 4 ⨾ addI 2 2 4 ⨾ addI 6 4 4 ⨾ addI 6 6 6 ⨾        -- asm
       addI 1 1 6 ⨾ li 5 2 ⨾ addI 1 1 5 ⨾ li 5 1 ⨾ subI 3 3 5))))

def scan : Stmt := li 3 1 ⨾ li 2 0 ⨾ .whilenz 3 scanBody

def serL (ts : List Stmt) : List Nat := ts.flatMap ser
def outL (ts : List Stmt) : Nat := (ts.map fun t => (compile t).length).sum

@[simp] theorem serL_nil : serL [] = [] := rfl
@[simp] theorem serL_cons (s : Stmt) (ts : List Stmt) : serL (s :: ts) = ser s ++ serL ts := by
  simp [serL]
@[simp] theorem outL_nil : outL [] = 0 := rfl
@[simp] theorem outL_cons (s : Stmt) (ts : List Stmt) :
    outL (s :: ts) = (compile s).length + outL ts := by simp [outL]

theorem encode_basic_length (b : Basic) : (encode (.basic b)).length = 4 := encode_length _

theorem At_eq {m : Nat → Nat} {a b : Nat} {xs : List Nat} (h : At m a xs) (e : a = b) :
    At m b xs := e ▸ h

set_option hygiene false in
/-- Close the arithmetic / frame / memory side goals of a scan step. -/
macro "scan_close" : tactic => `(tactic| (
  repeat' apply And.intro
  all_goals first
    | (intro r hr'
       have e1 : r ≠ 1 := by omega
       have e2 : r ≠ 2 := by omega
       have e3 : r ≠ 3 := by omega
       have e4 : r ≠ 4 := by omega
       have e5 : r ≠ 5 := by omega
       have e6 : r ≠ 6 := by omega
       simp only [e1, e2, e3, e4, e5, e6, ↓reduceIte]
       exact hR r hr')
    | exact hm
    | exact At_eq ‹_› (by omega)
    | omega
    | skip))

/-- Scan-loop invariant: a forest `ts` of `k` words remains. -/
def ScanInv (m0 : Nat → Nat) (R0 : Nat → Nat) (pe ne : Nat) (k : Nat) (st : MSt) : Prop :=
  ∃ ts, (serL ts).length = k ∧ At st.mem (st.regs 1) (serL ts) ∧ st.regs 3 = ts.length ∧
    st.regs 1 + k = pe ∧ st.regs 2 + outL ts = ne ∧ st.mem = m0 ∧ ∀ r, 6 < r → st.regs r = R0 r

theorem scan_step (m0 R0 : Nat → Nat) (pe ne k : Nat) (st : MSt) (hi : ScanInv m0 R0 pe ne k st)
    (hc : st.regs 3 ≠ 0) : Runs scanBody st fun st' => ∃ m < k, ScanInv m0 R0 pe ne m st' := by
  obtain ⟨ts, hk, hat, hC, hpe, hne, hm, hR⟩ := hi
  cases ts with
  | nil => simp at hC; exact absurd hC hc
  | cons s rest =>
    simp only [serL_cons, outL_cons, List.length_cons, List.length_append] at hk hat hC hne
    rw [At_append] at hat
    obtain ⟨hs, hr⟩ := hat
    apply Runs.lf rfl
    cases s with
    | basic b =>
      simp only [ser, At_cons] at hs
      obtain ⟨h0, -⟩ := hs
      simp only [ser, compile, List.length_cons, List.length_nil, encode_basic_length] at hk hr hne
      refine ⟨(serL rest).length, by omega, rest, rfl, ?_⟩
      simp [scanBody, lrun, execB, li, addI, subI, ldI, h0]
      scan_close
    | seq a b =>
      simp only [ser, List.cons_append, At_cons, At_append] at hs
      obtain ⟨h0, ha, hb⟩ := hs
      simp only [ser, compile, List.length_cons, List.length_append] at hk hr hne
      refine ⟨(serL (a :: b :: rest)).length, by simp; omega, a :: b :: rest, rfl, ?_⟩
      simp [scanBody, lrun, execB, li, addI, subI, ldI, h0, At_append]
      refine ⟨⟨At_eq ha (by omega), At_eq hb (by omega), At_eq hr (by omega)⟩, ?_⟩
      scan_close
    | ifz r a b =>
      simp only [ser, List.cons_append, At_cons, At_append] at hs
      obtain ⟨h0, -, ha, hb⟩ := hs
      simp only [ser, compile, List.length_cons, List.length_append, List.length_nil] at hk hr hne
      refine ⟨(serL (a :: b :: rest)).length, by simp; omega, a :: b :: rest, rfl, ?_⟩
      simp [scanBody, lrun, execB, li, addI, subI, ldI, h0, At_append]
      refine ⟨⟨At_eq ha (by omega), At_eq hb (by omega), At_eq hr (by omega)⟩, ?_⟩
      scan_close
    | whilenz r a =>
      simp only [ser, List.cons_append, At_cons, At_append] at hs
      obtain ⟨h0, -, ha⟩ := hs
      simp only [ser, compile, List.length_cons, List.length_append, List.length_nil] at hk hr hne
      refine ⟨(serL (a :: rest)).length, by simp; omega, a :: rest, rfl, ?_⟩
      simp [scanBody, lrun, execB, li, addI, subI, ldI, h0, At_append]
      refine ⟨⟨At_eq ha (by omega), At_eq hr (by omega)⟩, ?_⟩
      scan_close
    | asm D =>
      simp only [ser, List.cons_append, At_cons, At_append] at hs
      obtain ⟨h0, h1, -⟩ := hs
      simp only [ser, compile, List.length_cons, List.length_append, assemble_length] at hk hr hne
      refine ⟨(serL rest).length, by omega, rest, rfl, ?_⟩
      simp [scanBody, lrun, execB, li, addI, subI, ldI, h0]
      rw [h1]
      refine ⟨At_eq hr (by omega), ?_⟩
      scan_close

/-- **Decoder correctness.** `scan` run on `ser s` at `P` ends with `P` past
the encoding and `N = (compile s).length`, memory untouched, registers above 6
untouched. -/
theorem scan_spec (s : Stmt) (st : MSt) (h : At st.mem (st.regs 1) (ser s)) (Q : MSt → Prop)
    (hQ : ∀ st', st'.regs 1 = st.regs 1 + (ser s).length → st'.regs 2 = (compile s).length →
      st'.mem = st.mem → (∀ r, 6 < r → st'.regs r = st.regs r) → Q st') :
    Runs scan st Q := by
  apply Runs.seq; apply Runs.lf rfl
  apply Runs.seq; apply Runs.lf rfl
  refine Runs.loop (ScanInv st.mem st.regs (st.regs 1 + (ser s).length) (compile s).length) Q
    ?_ (fun n st hi hc => scan_step _ _ _ _ _ _ hi hc) (ser s).length _ ?_
  · rintro n st' ⟨ts, hk, -, hC, hpe, hne, hm, hR⟩ h0
    cases ts with
    | cons => simp at hC; omega
    | nil =>
      simp at hk hne; subst hk
      exact hQ st' (by omega) (by omega) hm hR
  · refine ⟨[s], by simp, by simpa [lrun, li, execB] using h, by simp [lrun, li, execB], ?_, ?_, ?_, ?_⟩
    all_goals simp [lrun, li, execB]
    intro r hr; simp [show r ≠ 2 by omega, show r ≠ 3 by omega]

end FormLang.SelfHost.Stage1

namespace FormLang.SelfHost.Stage1
open Isa

/-! ## Buffer copy (the I/O primitive): `P=1` source, `9` destination, `C=3` count -/

def copyBody : Stmt := ldI 4 1 ⨾ stI 9 4 ⨾ li 5 1 ⨾ addI 1 1 5 ⨾ addI 9 9 5 ⨾ subI 3 3 5
def copy : Stmt := .whilenz 3 copyBody

def CopyInv (m0 R0 : Nat → Nat) (src dst : Nat) (xs : List Nat) (k : Nat) (st : MSt) : Prop :=
  ∃ i, i + k = xs.length ∧ st.regs 1 = src + i ∧ st.regs 9 = dst + i ∧ st.regs 3 = k ∧
    At st.mem dst (xs.take i) ∧ (∀ x, (x < dst ∨ dst + i ≤ x) → st.mem x = m0 x) ∧
    ∀ r, r ≠ 1 → r ≠ 3 → r ≠ 4 → r ≠ 5 → r ≠ 9 → st.regs r = R0 r

/-- **Copy correctness.** Copies `xs` from `src` to a disjoint `dst`, touching
only `[dst, dst + len)` and registers `1, 3, 4, 5, 9`. -/
theorem copy_spec (xs : List Nat) (st : MSt) (h : At st.mem (st.regs 1) xs)
    (hc : st.regs 3 = xs.length)
    (hd : st.regs 9 + xs.length ≤ st.regs 1 ∨ st.regs 1 + xs.length ≤ st.regs 9) (Q : MSt → Prop)
    (hQ : ∀ st', st'.regs 1 = st.regs 1 + xs.length → st'.regs 9 = st.regs 9 + xs.length →
      At st'.mem (st.regs 9) xs →
      (∀ x, (x < st.regs 9 ∨ st.regs 9 + xs.length ≤ x) → st'.mem x = st.mem x) →
      (∀ r, r ≠ 1 → r ≠ 3 → r ≠ 4 → r ≠ 5 → r ≠ 9 → st'.regs r = st.regs r) → Q st') :
    Runs copy st Q := by
  refine Runs.loop (CopyInv st.mem st.regs (st.regs 1) (st.regs 9) xs) Q ?_ ?_ xs.length st ?_
  · rintro n st' ⟨i, hi, h1, h9, h3, hat, hm, hR⟩ h0
    have : i = xs.length := by omega
    subst this
    simp only [List.take_length] at hat
    exact hQ st' h1 h9 hat hm hR
  · rintro n st' ⟨i, hi, h1, h9, h3, hat, hm, hR⟩ h0
    apply Runs.lf rfl
    have hsrc : st'.mem (st'.regs 1) = xs[i]'(by omega) := by
      rw [hm _ (by omega)]; rw [h1]; exact h i (by omega)
    refine ⟨n - 1, by omega, i + 1, by omega, ?_⟩
    simp only [copyBody, lrun, execB, li, addI, subI, ldI, stI, upd_apply, Nat.reduceEqDiff, ↓reduceIte]
    refine ⟨by simp [h1]; omega, by simp [h9]; omega, by simp [h3], ?_, ?_, ?_⟩
    · rw [List.take_add_one]
      have := At_snoc hat (st'.mem (st'.regs 1))
      simp only [List.length_take, Nat.min_eq_left (show i ≤ xs.length by omega)] at this
      rw [← h9] at this
      simp only [List.getElem?_eq_getElem (show i < xs.length by omega), Option.toList_some]
      rw [hsrc] at this ⊢
      exact this
    · intro x hx
      rw [if_neg (by omega)]; exact hm x (by omega)
    · intro r a b c d e
      simp only [a, b, c, d, e, ↓reduceIte]; exact hR r a b c d e
  · exact ⟨0, by simp, by simp, by simp, hc, by simp, fun _ _ => rfl, fun _ _ _ _ _ _ => rfl⟩

end FormLang.SelfHost.Stage1
