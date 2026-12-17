import FormLang.Stage2.ModuleGuestDecideSpec
import FormLang.Stage2.ModuleGuestDecideLogic

/-! Local dichotomy at the logic tag. Preserve the actual cut at the
first guard, or recover all the arithmetic for the expanded job. Even
when readUses fails, the first guard can instead be an import violation
or a full output arena. -/
namespace FormLang.Stage2.ModuleGuest
open ProofJobs ProofSource SelfHost SelfHost.Stage1

namespace Decision
variable {s t u : St} {prior : List Decl} {line n body goal args : Cells} {d : Decl}
  {src : Source} {xs : List Bound} {x : Bound} {p : Logic} {r : Rule}

structure RuleEntry (prior : List Decl) (d : Decl) (body : Cells) (s t : St) : Prop where
  path : Run B.row s B.statement_space t
  reg : Registered Trie.api prior d s t
  line : t.regs R.line < t.regs R.p
  lo : 8500000 ≤ t.regs R.p
  data : At t.mem (t.regs R.p) body
  stop : t.regs R.p + body.length = t.regs R.stop

theorem Opened.statement (h : Opened prior line n body s t) (other : token line ≠ ascii "def")
    (r : Rule) : ∃ u, RuleEntry prior ⟨n,line,r⟩ body s u := by
  obtain ⟨a,c⟩ := h.reserve r
  let u := setReg a R.p (a.regs R.p + 1)
  have ne : a.regs R.kind ≠ 3 := fun eq => other (c.kind.mp eq)
  have step : Run B.classify a B.statement_space u :=
    .no (decide_eq_false ne) (.assign (.label .refl))
  have pos : a.regs R.line < a.regs R.p + 1 := by
    have := h.span.1
    have stop := c.stop
    have len : a.regs R.stop = a.regs R.line + line.length := c.reg.data.stop
    omega
  exact ⟨u,c.run.trans step,c.reg.move rfl (by intro i notP _ _ _ _ _ _ _; simp [u,setReg,notP]),
    pos,Nat.le_trans c.reg.data.first (Nat.le_of_lt pos),c.text,c.stop⟩

/-- Successful expansion accounts for the original headroom check as
well as the final packed record. The upper limit is inclusive of the
trailing NUL. -/
structure Allowed (prior : List Decl) (d : Decl) (goal args : Cells) (s : St) : Prop where
  localMode : s.regs R.mode ≠ 1
  room : s.regs R.out + d.line.length + d.name.length + 3 ≤ 2097152
  expanded : Expandable prior goal args (s.regs R.out + d.name.length + 2)

theorem expansion {a : St} (info : Opened prior line n body s t)
    (entry : RuleEntry prior ⟨n,line,r⟩ body s a)
    (reg : Registered Trie.api prior ⟨n,line,r⟩ s u) (path : Run B.row s B.job u)
    (tag : u.regs R.kind = 4) (data : RawLogic goal args u)
    (target : a.regs R.p ≤ u.regs R.target) (lo : 1048576 ≤ s.regs R.out) :
    Blocked B.row s ∨ Allowed prior ⟨n,line,r⟩ goal args s := by
  rcases room reg.data with bad | ⟨mode,fit⟩
  · exact .inl (before reg path bad)
  obtain ⟨v,c⟩ := uses_start reg tag data (by rwa [reg.out]) mode fit
  have localMode : s.regs R.mode ≠ 1 := by rwa [←reg.mode]
  have out : v.regs R.out = s.regs R.out + n.length + 2 := by rw [c.out,reg.out]
  by_cases ok : Expandable prior goal args (v.regs R.out)
  · rw [out] at ok
    exact .inr ⟨localMode,by rwa [←reg.out],ok⟩
  have sub : goal.length + args.length ≤ body.length := by
    have len := entry.stop
    have endA := entry.reg.data.stop
    have endU := reg.data.stop
    rw [entry.reg.line] at endA
    rw [reg.line] at endU
    have := data.stop; have := data.split; have := data.hi
    omega
  have heap := info.heap
  have short := info.row.short localMode
  have size := info.span.1
  have halt := Expansion.blocked c.marked c.raw c.limit
    (by change nameSize prior + n.length + args.length ≤ _; omega) (by omega) c.pos c.bound ok
  exact .inl (before reg path (halt.before c.run c.status c.size))

end Decision
end FormLang.Stage2.ModuleGuest
