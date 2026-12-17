import FormLang.Stage2.ImportsGuestRun
import FormLang.Stage2.ProofImports
import FormLang.Stage1.Run

/-!
# Resolver line scanner interface

Files resume after each import with `pending` reset. The parser first
exposes one reference and its resume cursor or, when there are no more
references, emits all local text. The DFS caller retains the current
node in `[sp]`, not necessarily in the `node` register.
-/
namespace FormLang.Stage2.ImportsGuest.Line
open ProofJobs ProofImports SelfHost

structure Input (s : St) (src : Cells) : Prop where
  bytes : Bytes src
  text : At s.mem (s.regs R.p) (src ++ [0])
  start : 2700000 ≤ s.regs R.p
  stop : s.regs R.p + src.length < 4797152
  pending : s.regs R.pending = 0
  stack : 5002 ≤ s.regs R.sp ∧ s.regs R.sp ≤ 5128
  output : 1048576 ≤ s.regs R.out ∧ s.regs R.out ≤ 1835009

structure Frame (s t : St) : Prop where
  mode : t.regs R.mode = s.regs R.mode
  heap : t.regs R.heap = s.regs R.heap
  requests : t.regs R.requests = s.regs R.requests
  sp : t.regs R.sp = s.regs R.sp
  limit : t.regs R.limit = s.regs R.limit

/-- The actual span passed to `intern` and the suffix used on return. -/
structure Reference (s t : St) (src name rest : Cells) : Prop extends Frame s t where
  out : t.regs R.out = s.regs R.out
  same : ∀ i, i ≠ s.regs R.sp + 1 → t.mem i = s.mem i
  start : s.regs R.p ≤ t.regs R.start
  p : t.regs R.p = t.regs R.start
  stop : t.regs R.stop = t.regs R.start + name.length
  span : At t.mem (t.regs R.start) name
  gap : t.regs R.stop ≤ t.mem (s.regs R.sp + 1)
  resume : t.mem (s.regs R.sp + 1) + rest.length ≤ s.regs R.p + src.length
  text : At t.mem (t.mem (s.regs R.sp + 1)) (rest ++ [0])
  bytes : Bytes rest
  cost : name.length + 1 + rest.length ≤ src.length

/-- First local at the root supplies the section boundary. A non-root
supplies LF only after earlier output. Empty bodies write nothing. -/
def written (sp out : Nat) (body : Cells) : Cells :=
  if body = [] then [] else if sp = 5002 then 0 :: body
  else if out = 1048576 then body else 10 :: body

structure Locals (s t : St) (body : Cells) : Prop extends Frame s t where
  pending : t.regs R.pending = 0 ↔ body = []
  out : t.regs R.out = s.regs R.out + (written (s.regs R.sp) (s.regs R.out) body).length
  text : At t.mem (s.regs R.out) (written (s.regs R.sp) (s.regs R.out) body)
  same : ∀ i, i < s.regs R.out ∨ t.regs R.out ≤ i → t.mem i = s.mem i

structure Cuts : Prop where
  reference : ∀ {s : St} {src name refs body}, Input s src →
    parse src = ⟨name :: refs, body, false⟩ →
    ∃ t rest, Run B.next_line s B.intern t ∧ Reference s t src name rest ∧
      parse rest = ⟨refs, body, false⟩
  locals : ∀ {s : St} {src body}, Input s src → parse src = ⟨[], body, false⟩ →
    s.regs R.out + body.length + 1 ≤ 1850000 →
    ∃ t, Run B.next_line s B.done t ∧ Locals s t body

end FormLang.Stage2.ImportsGuest.Line
