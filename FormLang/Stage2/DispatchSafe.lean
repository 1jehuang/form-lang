import FormLang.Stage2.CopySafe
import FormLang.Stage2.ControlSafe

/-! Safe dispatch of one serialized compilation task on the Stage 1 worklist. -/
namespace FormLang.Stage2.StageSafe
open Isa SelfHost SelfHost.Stage1 SafeLink

private theorem cSeq_safe (a b : Stmt) (s : MSt)
    (input : At s.mem (s.regs 11) (ser (.seq a b)))
    (room : s.regs 11 + (ser (.seq a b)).length ≤ Resource.memoryEnd)
    (stack : s.regs 8 + 9 ≤ Resource.memoryEnd)
    (size : (compile (.seq a b)).length ≤ Resource.memoryEnd) : ∃ t, Run cSeq s t := by
  simp only [ser, At_append, At_cons, List.length_cons, List.length_append] at input room
  simp only [compile, List.length_append] at size
  have fit : Resource.memoryEnd < 2^64 := by decide
  have inc : s.regs 11 + 1 < 2^64 := by omega
  let start := li 5 1 ⨾ addI 1 11 5
  obtain ⟨u, run, _, _, _, regs⟩ := scan_safe a (lrun start s) input.1.2
    (by change s.regs 11 + 1 + (ser a).length ≤ _; omega) (by omega)
  have sp : u.regs 8 = s.regs 8 := regs 8 (by decide)
  have ptr : u.regs 11 = s.regs 11 := regs 11 (by decide)
  have first := push_ok 0 1 1 u (by omega)
  have next : u.regs 11 + 1 < 2^64 := by rw [ptr]; exact inc
  unfold cSeq
  refine ⟨_, .seq (.seq (.basic trivial) (.basic inc)) (.seq run
    (.seq (.lf rfl first) (.seq (.basic trivial) (.seq (.basic next) (.lf rfl ?_)))))⟩
  apply push_ok
  change u.regs 8 + 1 + 1 + 1 + 3 ≤ _
  omega

/-- The tag load and countdown change only scratch registers 4 and 5. Each
case therefore inherits the original input, output, and worklist bounds. -/
theorem cComp_safe (p : Stmt) (s : MSt)
    (input : At s.mem (s.regs 11) (ser p))
    (room : s.regs 11 + (ser p).length ≤ Resource.memoryEnd)
    (out : s.regs 9 + (assemble (compile p)).length ≤ Resource.memoryEnd)
    (stack : s.regs 8 + 9 ≤ Resource.memoryEnd) : ∃ t, Run cComp s t := by
  rw [assemble_length] at out
  have size : (compile p).length ≤ Resource.memoryEnd := by omega
  have read : s.regs 11 < Resource.memoryEnd := by
    cases p <;> simp only [ser, List.length_append, List.length_cons] at room <;> omega
  let u := execB (.ld 4 11) s
  let v := execB (.sub 4 4 5) (execB (.li 5 1) u)
  let w := execB (.sub 4 4 5) v
  let x := execB (.sub 4 4 5) w
  have skipBasic {a t} (nz : u.regs 4 ≠ 0) (h : Run a v t) :
      Run (.ifz 4 cBasic (li 5 1 ⨾ subI 4 4 5 ⨾ a)) u t :=
    .ifz_nz nz (.seq (.basic trivial) (.seq (.basic trivial) h))
  have skipCase {a b t} {st : MSt} (nz : st.regs 4 ≠ 0)
      (h : Run b (execB (.sub 4 4 5) st) t) : Run (.ifz 4 a (subI 4 4 5 ⨾ b)) st t :=
    .ifz_nz nz (.seq (.basic trivial) h)
  unfold cComp
  cases p with
  | basic b =>
    obtain ⟨t, run⟩ := cBasic_safe b u input room out
    exact ⟨t, .seq (.basic read) (.ifz_z (At_cons.mp input).1 run)⟩
  | seq a b =>
    have tag : s.mem (s.regs 11) = 1 := input 0 (by simp [ser])
    obtain ⟨t, run⟩ := cSeq_safe a b v input room stack size
    refine ⟨t, .seq (.basic read) (skipBasic ?_ (.ifz_z ?_ run))⟩ <;>
      simp [u, v, execB, tag]
  | ifz r a b =>
    have tag : s.mem (s.regs 11) = 2 := input 0 (by simp [ser])
    have emit : s.regs 9 + 4 ≤ Resource.memoryEnd := by simp [compile] at out; omega
    obtain ⟨t, run⟩ := cIfz_safe r a b w input room emit stack size
    refine ⟨t, .seq (.basic read) (skipBasic ?_ (skipCase ?_ (.ifz_z ?_ run)))⟩ <;>
      simp [u, v, execB, tag]
  | whilenz r a =>
    have tag : s.mem (s.regs 11) = 3 := input 0 (by simp [ser])
    have emit : s.regs 9 + 4 ≤ Resource.memoryEnd := by simp [compile] at out; omega
    obtain ⟨t, run⟩ := cWhile_safe r a x input room emit stack size
    refine ⟨t, .seq (.basic read) (skipBasic ?_ (skipCase ?_ (skipCase ?_ (.ifz_z ?_ run))))⟩ <;>
      simp [u, v, execB, tag]
  | asm d =>
    have tag : s.mem (s.regs 11) = 4 := input 0 (by simp [ser])
    obtain ⟨t, run⟩ := cAsm_safe d x input room out
    refine ⟨t, .seq (.basic read) (skipBasic ?_ (skipCase ?_ (skipCase ?_ (.ifz_nz ?_ run))))⟩ <;>
      simp [u, v, execB, tag]

end FormLang.Stage2.StageSafe
