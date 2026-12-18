import FormLang.Stage2.SpanGuard
import FormLang.Stage2.ValidationSys
import FormLang.Stage2.SysCodegen

/-! The Sys implementation emits exactly the runtime span guard proved in
`SpanGuard`. Transfer its execution guarantees without assuming a host precheck. -/

set_option linter.deprecated false

namespace FormLang.Stage2.SysValidate
open Isa SelfHost SelfHost.Stage1 Front
open SysCodegen (thenBlock Emits seq_ok emit_ok emits_gen)

local infixr:30 " >>> " => thenBlock
local infixr:30 " >>>ₚ " => seq_ok

private def imm (r n : Nat) := Sys.setImm (Sys.arg r) n
private def add (d a b : Nat) := Sys.setAdd (Sys.arg d) (Sys.arg a) (Sys.arg b)
private def sub (d a b : Nat) := Sys.setSub (Sys.arg d) (Sys.arg a) (Sys.arg b)

/-- Save the emitted end before `scan` overwrites r2 with the compiled size. -/
def prepare : Sys.Sys Unit := imm 22 0 >>> add 21 2 22 >>> imm 1 IN

/-- Natural-number absolute difference, zero exactly when both ends agree. -/
def compareEnds : Sys.Sys Unit := sub 23 1 21 >>> sub 24 21 1 >>> add 23 23 24

/-- Validate full span consumption, leaving status r23 and preserving memory. -/
def guard : Sys.Sys Unit := prepare >>> SysCodegen.scan >>> compareEnds

private theorem prepare_code : Emits prepare prepareStmt :=
  emit_ok _ >>>ₚ emit_ok _ >>>ₚ emit_ok _

private theorem compare_code : Emits compareEnds compareStmt :=
  emit_ok _ >>>ₚ emit_ok _ >>>ₚ emit_ok _

theorem guard_code : Emits guard guardStmt :=
  prepare_code >>>ₚ SysCodegen.scan_code >>>ₚ compare_code

theorem guard_gen : Sys.gen guard = guardStmt := emits_gen guard_code 16

/-- For every valid serialized prefix and arbitrary suffix, this runtime guard
terminates, reports exactly the suffix length, retains both ends and leaves all
memory unchanged. In particular it succeeds iff the suffix is empty. -/
theorem guard_spec (s : Stmt) (suffix : List Nat) (st : MSt)
    (hin : At st.mem IN (ser s ++ suffix))
    (hend : st.regs 2 = IN + (ser s).length + suffix.length) :
    Runs (Sys.gen guard) st fun out =>
      out.regs 23 = suffix.length ∧ out.regs 1 = IN + (ser s).length ∧
      out.regs 21 = st.regs 2 ∧ out.mem = st.mem := by
  rw [guard_gen]
  exact guardStmt_spec s suffix st hin hend

/-- Accepted serialized inputs pass with zero status, without a memory change. -/
theorem guard_accept (s : Stmt) (st : MSt) (hin : At st.mem IN (ser s))
    (hend : st.regs 2 = IN + (ser s).length) :
    Runs (Sys.gen guard) st fun out => out.regs 23 = 0 ∧ out.mem = st.mem := by
  rw [guard_gen]
  exact guardStmt_accept s st hin hend

/-- Every nonempty suffix after a valid serialized prefix produces nonzero
status at runtime. This is fail-closed for this exact, universally quantified
boundary, not an assertion about arbitrary malformed prefixes. -/
theorem guard_reject_suffix (s : Stmt) (suffix : List Nat) (hne : suffix ≠ [])
    (st : MSt) (hin : At st.mem IN (ser s ++ suffix))
    (hend : st.regs 2 = IN + (ser s).length + suffix.length) :
    Runs (Sys.gen guard) st fun out => out.regs 23 ≠ 0 ∧ out.mem = st.mem := by
  rw [guard_gen]
  exact guardStmt_reject_suffix s suffix hne st hin hend

/-- Bridge the stronger all-state emission invariant to frontend block code. -/
private theorem emits_code {m : Sys.Sys Unit} {s : Stmt} (h : Emits m s) :
    ValidationSys.Code m s := by
  unfold Emits at h
  unfold ValidationSys.Code
  intro n
  exact h ⟨n, .skip⟩

/-- The actual Sys frontend immediately followed by the runtime span guard. -/
def checkedFrontend : Sys.Sys Unit :=
  ValidationSys.thenBlock ValidationSys.frontend guard

theorem checkedFrontend_code : ValidationSys.Code checkedFrontend (.seq Front.front guardStmt) :=
  ValidationSys.code_seq ValidationSys.frontend_code (emits_code guard_code)

theorem checkedFrontend_gen : Sys.gen checkedFrontend = .seq Front.front guardStmt :=
  ValidationSys.code_gen checkedFrontend_code

/-- Every source accepted by the reference parser passes the real Sys guard,
with exactly the same serialized statement in memory. -/
theorem checkedFrontend_accept (cs : List Nat) (s : Stmt) (hp : parse cs = some s)
    (hz : ∀ c ∈ cs, c ≠ 0) (st : MSt) (hin : At st.mem TXT (cs ++ [0]))
    (hlen : TXT + cs.length < IN) :
    Runs (Sys.gen checkedFrontend) st fun out =>
      out.regs 23 = 0 ∧ At out.mem IN (ser s) := by
  rw [checkedFrontend_gen]
  exact checkedFrontendStmt_accept cs s hp hz st hin hlen

/-- For any complete first statement, leftover tokens give a nonzero guard
status. No syntax or operand constraints are needed on the trailing tokens. -/
theorem checkedFrontend_reject_suffix {cs : List Nat} {s : Stmt} {rest : List Tok}
    (hp : parseN (lex cs).length (lex cs) = some (s, rest)) (hne : rest ≠ [])
    (hz : ∀ c ∈ cs, c ≠ 0) (st : MSt) (hin : At st.mem TXT (cs ++ [0]))
    (hlen : TXT + cs.length < IN) :
    Runs (Sys.gen checkedFrontend) st fun out => out.regs 23 ≠ 0 := by
  rw [checkedFrontend_gen]
  exact checkedFrontendStmt_reject_suffix hp hne hz st hin hlen

/-- Concrete regression: `F F` sets nonzero status in every loaded state. -/
theorem checkedFrontend_reject_malformed (st : MSt)
    (hin : At st.mem TXT (Validation.malformed ++ [0])) :
    Runs (Sys.gen checkedFrontend) st fun out => out.regs 23 ≠ 0 :=
  checkedFrontend_reject_suffix (s := .basic .fence) (rest := [.kw .F])
    rfl (by decide) (by decide) st hin (by decide)

/-- The compiled Form ISA image, not just the source evaluator, rejects the
same malformed text by returning nonzero status. This does not assert an RV64
or host execution-chain proof. -/
theorem checkedFrontend_reject_isa (st : MSt)
    (hin : At st.mem TXT (Validation.malformed ++ [0])) :
    ∃ out cost, Steps (compile (Sys.gen checkedFrontend)) 0 st
      (compile (Sys.gen checkedFrontend)).length out cost ∧ out.regs 23 ≠ 0 := by
  obtain ⟨out, cost, he, hr⟩ := checkedFrontend_reject_malformed st hin
  exact ⟨out, cost, compile_run he, hr⟩

end FormLang.Stage2.SysValidate
