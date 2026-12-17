import FormLang.Stage2.HostedDriverRun
import FormLang.Stage2.HostPortExpr

/-! The ordinary driver requests. The port command itself is part of each
snapshot. In particular the second snapshot is built from the compiler's
actual reply, not the input memory or an assumed executable descriptor. -/
namespace FormLang.Stage2.HostedDriver
open HostPort (Bounded)

def compileArgs (m : Mem) (src : Nat) : Mem := Isa.upd (Isa.upd m 70 src) 71 1

def compileRequest (m : Mem) (src : Nat) : Mem := Isa.upd (compileArgs m src) 9999 23

def publishArgs (m : Mem) (out : Nat) : Mem :=
  let a := Isa.upd (Isa.upd m 50000 3) 50001 out
  Isa.upd (Isa.upd (Isa.upd a 50002 (m 72)) 50003 (m 73)) 50004 (m 74)

def publishRequest (m : Mem) (out : Nat) : Mem := Isa.upd (publishArgs m out) 9999 20

def compileEvent (s : St) (compiler : Mem) : Event :=
  ⟨23, compileRequest s.mem (s.regs R.src), compiler⟩

def publishEvent (s : St) (compiler file : Mem) : Event :=
  ⟨20, publishRequest compiler (s.regs R.out), file⟩

theorem compile_header (m : Mem) (src : Nat) :
    let a := compileRequest m src
    a 70 = src ∧ a 71 = 1 ∧ a 9999 = 23 := ⟨rfl, rfl, rfl⟩

theorem publish_header (m : Mem) (out : Nat) :
    let a := publishRequest m out
    a 50000 = 3 ∧ a 50001 = out ∧ a 50002 = m 72 ∧ a 50003 = m 73 ∧
    a 50004 = m 74 ∧ a 9999 = 20 := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem compile_frame (m : Mem) (src i : Nat) (off : i < 70 ∨ 71 < i) (port : i ≠ 9999) :
    compileRequest m src i = m i := by
  simp only [compileRequest, compileArgs, Isa.upd, ite_eq_right port]
  repeat rw [ite_eq_right (by omega)]

theorem publish_frame (m : Mem) (out i : Nat) (off : i < 50000 ∨ 50004 < i) (port : i ≠ 9999) :
    publishRequest m out i = m i := by
  simp only [publishRequest, publishArgs, Isa.upd, ite_eq_right port]
  repeat rw [ite_eq_right (by omega)]

theorem compile_bounded {m : Mem} {src : Nat} (h : Bounded m) (small : src < 2^64) :
    Bounded (compileRequest m src) :=
  ((h.upd 70 small).upd 71 (by decide)).upd 9999 (by decide)

theorem publish_bounded {m : Mem} {out : Nat} (h : Bounded m) (small : out < 2^64) :
    Bounded (publishRequest m out) := by
  have args := (h.upd 50000 (v := 3) (by decide)).upd 50001 small
  have pair := (args.upd 50002 (h 72 (by decide))).upd 50003 (h 73 (by decide))
  exact (pair.upd 50004 (h 74 (by decide))).upd 9999 (by decide)

/-- Both the implicit and explicit ELF branches have this exact bank at
`compile`. No other named register or memory location changes. -/
def selected (s : St) := setReg s R.kind 1

def compiling (s : St) := serve (selected s) (compileArgs s.mem (s.regs R.src))

def afterCompile (s : St) (compiler : Mem) := serve (selected s) compiler

theorem select_kind (s : St) (out : s.regs R.out ≠ 0)
    (kind : s.regs R.kind = 0 ∨ s.regs R.kind = 1) :
    Run B.normal s B.compile (selected s) [] := by
  refine Run.no (decide_eq_false out) trivial trivial ?_
  rcases kind with zero | one
  · exact Run.no (decide_eq_false (fun ne => ne zero)) trivial trivial
      (Run.assign trivial (Run.label Run.refl))
  · have same : selected s = s := by
      refine NamedScalar.State.ext ?_ rfl
      funext r
      by_cases eq : r = R.kind <;> simp [selected, setReg, HostPort.setReg, eq, one]
    rw [same]
    have nonzero : s.regs R.kind ≠ 0 := by omega
    exact Run.yes (l := .compile) (decide_eq_true nonzero) trivial trivial Run.refl

theorem prepare_compile (s : St) : Run B.compile (selected s) B.before_220 (compiling s) [] :=
  Run.slot (Run.slot Run.refl)

theorem call_compile (s : St) (compiler : Mem) :
    Run B.before_220 (compiling s) B.after_220 (afterCompile s compiler) [compileEvent s compiler] :=
  Run.call compiler Run.refl

/-- The sole event through line 220 is slot 23. Its response supplants
memory, but not the driver's registers, at the first diagnostic read. -/
theorem normal_compile (s : St) (h : Normal s) (compiler : Mem) :
    Run B.normal s B.after_220 (afterCompile s compiler) [compileEvent s compiler] :=
  Run.silentThen ((select_kind s h.out h.kind).thenSilent (prepare_compile s))
    (call_compile s compiler)

end FormLang.Stage2.HostedDriver
