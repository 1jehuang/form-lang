import FormLang.Stage2.HostedCompileRun
import FormLang.Stage2.ProofDriverWire

/-! `compile.form` at the return from slot 16. The service must actually
have left this module in its guest window. The caller does not assume any
of the decoded fields, copies or size checks in host scratch. -/
namespace FormLang.Stage2.HostedCompile.Jobs
open ProofGate (Files From)
open ProofSource (Plan)
open ProofDriver (wire)
open SelfHost SelfHost.Stage1

structure Input (p : Plan) (s : St) : Prop where
  kind : s.regs R.kind = 1
  base : s.regs R.base = 16777216 + 524288
  serial : s.regs R.serial = 16777216 + 1048576
  status : s.mem (16777216 + 524288 - 2) = 0
  size : s.mem (16777216 + 524288 - 1) = p.emit.bytes.length
  count : s.mem (16777216 + 524288 - 3) = p.n
  bytes : At s.mem (16777216 + 1048576) p.emit.bytes

structure Bounds (p : Plan) : Prop where
  language : p.source.language = 1 ∨ p.source.language = 2
  program : p.source.program.length ≤ 131072
  count : p.n ≤ 131072
  total : p.emit.bytes.length ≤ 1048576
  text : ∀ c ∈ p.source.program, 1 ≤ c ∧ c ≤ 255
  jobs : ∀ c ∈ wire p.emit.jobs, c ≤ 127

variable {files : Files} {p : Plan} {s t : St}

theorem bounds (src : From true files p) : Bounds p := by
  obtain ⟨_,plan⟩ := src
  have valid := plan.valid
  simp only [ProofJobs.Module.valid, Bool.and_eq_true, decide_eq_true_eq] at valid
  obtain ⟨⟨⟨⟨lang,prog,total,count,_⟩,text⟩,jobs⟩,_⟩ := valid
  exact ⟨lang,prog,count,total,fun c h => of_decide_eq_true (List.all_eq_true.mp text c h),
    ProofDriver.wire_ascii jobs⟩

theorem size (p : Plan) :
    p.emit.bytes.length = p.source.program.length + 2 + (wire p.emit.jobs).length := by
  rw [ProofDriver.bytes,List.length_cons,List.length_append,List.length_cons]
  change p.source.program.length + _ + 1 = _
  omega

/-- The normalized program and the complete suffix after its NUL, including
all embedded separators. The same postcondition holds at refusal for an
empty program. Frames exclude only the individual locations written. -/
structure Copied (p : Plan) (s t : St) : Prop where
  program : At t.mem 800000 p.source.program
  text : At t.mem 3500000 p.source.program
  jobs : At t.mem 1000000 (wire p.emit.jobs)
  start : t.mem 12000 = 1000000
  endJob : t.mem 12001 = 1000000 + (wire p.emit.jobs).length
  count : t.mem 12004 = p.n
  length : t.mem 12013 = p.source.program.length
  status : t.mem 75 = 34
  bytes : At t.mem (16777216 + 1048576) p.emit.bytes
  frame : ∀ a, a ≠ 75 → a ≠ 12000 → a ≠ 12001 → a ≠ 12004 → a ≠ 12013 →
    (a < 800000 ∨ 800000 + p.source.program.length ≤ a) →
    (a < 1000000 ∨ 1000000 + (wire p.emit.jobs).length ≤ a) →
    (a < 3500000 ∨ 3500000 + p.source.program.length ≤ a) → t.mem a = s.mem a
  n : t.regs R.n = p.source.program.length
  pointer : t.regs R.p = p.emit.bytes.length
  q : t.regs R.q = 1000000 + (wire p.emit.jobs).length
  w : t.regs R.w = p.emit.bytes.length
  code : t.regs R.code = 0
  base : t.regs R.base = 16777216 + 524288
  serial : t.regs R.serial = 16777216 + 1048576
  kind : t.regs R.kind = 1
  image : t.regs R.image = s.regs R.image
  ext : t.regs R.ext = s.regs R.ext
  regs : ∀ r, r ≠ R.code → r ≠ R.w → r ≠ R.p → r ≠ R.n → r ≠ R.q → t.regs r = s.regs r

theorem Copied.language (h : Copied p s t) : t.mem (t.regs R.serial) = p.source.language := by
  rw [h.serial]
  have bytes := h.bytes
  rw [ProofDriver.bytes] at bytes
  exact (At_cons.mp bytes).1

theorem Copied.low (h : Copied p s t) {a : Nat} (small : a < 800000)
    (off : a ≠ 75) (lo : a ≠ 12000) (hi : a ≠ 12001) (num : a ≠ 12004) (len : a ≠ 12013) :
    t.mem a = s.mem a := h.frame a off lo hi num len (.inl small) (.inl (by omega)) (.inl (by omega))

theorem Copied.high (h : Copied p s t) (src : From true files p) {a : Nat} (big : 3631072 ≤ a) :
    t.mem a = s.mem a := by
  have prog := (bounds src).program
  have total := (bounds src).total
  rw [size] at total
  exact h.frame a (by omega) (by omega) (by omega) (by omega) (by omega)
    (.inr (by omega)) (.inr (by omega)) (.inr (by omega))

end FormLang.Stage2.HostedCompile.Jobs
