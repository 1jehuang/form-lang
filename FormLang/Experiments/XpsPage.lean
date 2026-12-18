import FormLang.Backend.X64Invoke
import FormLang.Backend.X64Sys

/-!
The two-result leaf of `FormLang/XpsPage.form`. Inputs are descriptor fields,
not addresses to dereference. Classify a *snapshot*, never grant ownership.
The interval 1 MiB .. 4 GiB is a policy choice, not a claim about the XPS's
installed RAM or about which pages the firmware might use next.
-/
namespace FormLang.Experiments.XpsPage
open Isa Sys.ByteMem Backend.X64

structure Row where
  kind : Nat
  runtime : Nat
  first : Nat
  pages : Nat

structure Span where
  first : Nat
  pages : Nat
  deriving DecidableEq, Repr

def Row.valid (d : Row) : Prop :=
  d.kind < 2^32 ∧ d.runtime ≤ 1 ∧ 0 < d.pages ∧ d.first + d.pages ≤ 2^52

def Row.admits (d : Row) (p : Nat) : Prop :=
  d.kind = 7 ∧ d.runtime = 0 ∧ d.first ≤ p ∧ p < d.first + d.pages ∧
    256 ≤ p ∧ p < 1048576

def choose (d : Row) : Span :=
  let lo := max 256 d.first
  let hi := min 1048576 (d.first + d.pages)
  if d.kind = 7 ∧ d.runtime = 0 ∧ lo < hi then ⟨lo, hi - lo⟩ else ⟨0, 0⟩

/-- Equality of sets of pages, not just safety of the first page. -/
theorem exact (d : Row) (p : Nat) :
    (choose d).first ≤ p ∧ p < (choose d).first + (choose d).pages ↔ d.admits p := by
  simp only [choose, Row.admits]
  split <;> simp only <;> omega

theorem empty (d : Row) : choose d = ⟨0, 0⟩ ↔ ¬ ∃ p, d.admits p := by
  simp only [choose, Row.admits]
  split
  · rename_i h
    exact iff_of_false (by intro he; have := congrArg Span.first he; simp only at this; omega)
      (fun hn => hn ⟨max 256 d.first, by omega⟩)
  · exact iff_of_true rfl (by rintro ⟨p, hp⟩; omega)

def readRow (s : MSt) : Row := ⟨s.regs 0, s.regs 1, s.regs 2, s.regs 3⟩

-- Mirror the structured source independently. No loads, stores, shifts or
-- byte-address arithmetic. The last addition is zero iff every test passed.
def setup : List Basic := [
  .li 16 256, .sub 16 16 2, .add 4 2 16, .add 5 2 3,
  .li 16 1048576, .sub 17 5 16, .sub 5 5 17, .sub 5 5 4,
  .li 16 7, .sub 17 0 16, .sub 18 16 0, .add 17 17 18,
  .add 17 17 1, .li 16 1, .sub 16 16 5, .add 17 17 16]

def test : Stmt := .ifz 17 (.asm []) (.seq (.basic (.li 4 0)) (.basic (.li 5 0)))
def source : Stmt := setup.foldr (fun i rest => .seq (.basic i) rest) test
def code := compile source

private def prep (s : MSt) := setup.foldl (fun t b => execB b t) s

private theorem test_spec (s : MSt) :
    (if (prep s).regs 17 = 0 then Span.mk ((prep s).regs 4) ((prep s).regs 5) else ⟨0,0⟩)
      = choose (readRow s) := by
  unfold readRow
  simp [prep, setup, execB, upd, choose]
  rw [show s.regs 2 + (256 - s.regs 2) = max 256 (s.regs 2) by omega,
      show s.regs 2 + s.regs 3 - (s.regs 2 + s.regs 3 - 1048576) =
           min 1048576 (s.regs 2 + s.regs 3) by omega]
  split <;> split <;> first | rfl | omega

private def SafeList (E : Env) : List Basic → MSt → Prop
  | [], _ => True
  | b :: bs, s => SafeG E b s ∧ SafeList E bs (execB b s)

private theorem safe (E : Env) (s : MSt) (h : (readRow s).valid) : SafeList E setup s := by
  simp [setup, SafeList, SafeG, Safe, execB, upd, Row.valid, readRow] at *
  omega

private theorem chain {E : Env} {s u : MSt} {c : Cost Res} {bs : List Basic}
    (hs : SafeList E bs s)
    (e : GEval (SafeG E) test (bs.foldl (fun t b => execB b t) s) u c) :
    ∃ cost, GEval (SafeG E) (bs.foldr (fun i rest => .seq (.basic i) rest) test) s u cost := by
  induction bs generalizing s with
  | nil => exact ⟨_, e⟩
  | cons b bs ih =>
    obtain ⟨hb, hs⟩ := hs
    obtain ⟨_, tail⟩ := ih hs e
    exact ⟨_, .seq (.basic hb) tail⟩

/-- Includes a witness to termination and every finite-word guard. -/
theorem guarded (E : Env) (s : MSt) (h : (readRow s).valid) :
    ∃ u cost, GEval (SafeG E) source s u cost ∧ u.mem = s.mem ∧
      Span.mk (u.regs 4) (u.regs 5) = choose (readRow s) := by
  have result := test_spec s
  by_cases hz : (prep s).regs 17 = 0
  · obtain ⟨c, run⟩ := chain (safe E s h) (.ifz_z hz .skip)
    exact ⟨_, c, run, rfl, (ite_eq_left hz).symm.trans result⟩
  · obtain ⟨c, run⟩ := chain (safe E s h) (.ifz_nz hz (.seq (.basic trivial) (.basic trivial)))
    exact ⟨_, c, run, rfl, (ite_eq_right hz).symm.trans result⟩

def body : List XInstr :=
  match lowerA code (Invoke.suffix ++ [.ret]) with
  | .ok p => p
  | .error _ => []

def program := pro 0 ++ body
def bytes : List UInt8 :=
  match encFrom program 0 program with
  | .ok bs => bs
  | .error _ => []

theorem lowered : lowerA code (Invoke.suffix ++ [.ret]) = .ok body := by rfl
set_option maxRecDepth 4096 in
theorem encoded : encFrom program 0 program = .ok bytes := by rfl
theorem decoded : Invoke.Decodes program bytes := Invoke.decodes lowered encoded

/-- `Invoke.wrapper` is generic over the body. Its direct-map stack placement
is a model hypothesis, NOT a claim that UEFI uses the kernel direct map. -/
theorem native {t : XSt} (sp : X86.KBASE + 48 ≤ t.r RSP) (sup : t.m.cpl ≠ 3)
    {s : MSt} (valid : (readRow s).valid)
    (reg : ∀ r q, homeO r = some q → t.r q = s.regs r)
    (word : ∀ r q, homeO r = some q → s.regs r < W)
    (mem : ∀ a, Win (wEnv 0 t) a → t.m.mem (0 + 8 * a - X86.KBASE) = s.mem a)
    (mw : ∀ a, Win (wEnv 0 t) a → s.mem a < W) :
    ∃ u pc n, XSteps program 0 t pc u n ∧ fetchX program pc = some .ret ∧
      Span.mk (u.r 0) (u.r 2) = choose (readRow s) ∧
      (∀ q ∈ saved, u.r q = t.r q) ∧ u.r RSP = t.r RSP ∧
      u.m.mem (t.r RSP - X86.KBASE) = t.m.mem (t.r RSP - X86.KBASE) ∧ u.df = t.df := by
  obtain ⟨v, c, e, _, h⟩ := guarded (wEnv 0 t) s valid
  obtain ⟨n, r⟩ := gsrun e (codeAt_self code)
  rw [Int.zero_add] at r
  obtain ⟨_, u, steps, ret, a, b, rest, rsp, ra, df, _⟩ :=
    Invoke.wrapper lowered sp sup r reg word mem mw
  exact ⟨u, _, _, steps, ret, by rw [a, b]; exact h, rest, rsp, ra, df⟩

end FormLang.Experiments.XpsPage
