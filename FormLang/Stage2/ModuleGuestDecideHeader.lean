import FormLang.Stage2.ModuleGuestDecideRootRow
import FormLang.Stage2.ModuleGuestDecideTrie
import FormLang.Stage2.ModuleGuestHeader
import FormLang.Stage2.ModuleGuestTrie

/-! A real nonempty declaration row on either pass. No declaration, rule,
unique name or successful use lookup is supplied at this cut. -/
namespace FormLang.Stage2.ModuleGuest
open ProofJobs ProofSource SelfHost SelfHost.Stage1

namespace Decision
variable {s t u : St} {prior : List Decl} {line n body goal args : Cells} {d : Decl}
  {src : Source} {xs : List Bound} {x : Bound} {p : Logic} {r : Rule}

structure Row (line : Cells) (s : St) : Prop where
  ne : line ≠ []
  clean : ∀ c ∈ line, c ≠ 0 ∧ c ≠ 10 ∧ c ≤ 127
  mode : s.regs R.mode ≠ 0
  low : 8500000 ≤ s.regs R.line
  high : s.regs R.line + line.length ≤ 9286433
  words : ∃ sep, (sep = 10 ∨ sep = 0) ∧ At s.mem (s.regs R.line) (line ++ [sep])
  short : s.regs R.mode ≠ 1 → line.length ≤ 131072

theorem Row.loc (h : Row d.line s) : LineAt d s := ⟨h.mode,h.low,h.high,h.words⟩

structure Opened (prior : List Decl) (line n body : Cells) (s t : St) : Prop where
  row : Row line s
  head : Begun line s t
  live : Trie.Live prior s
  decl : declaration line = true
  read : readName (line.dropWhile (!space ·)) 58 = some (n,body)
  fresh : n ∉ prior.map Decl.name
  heap : nameSize prior + line.length ≤ 786432

theorem inspect (row : Row line s) (live : Trie.Live prior s)
    (heap : nameSize prior + line.length ≤ 786432) :
    Blocked B.row s ∨ ∃ n body t, Opened prior line n body s t := by
  obtain ⟨sep,last,bytes⟩ := row.words
  rcases Root.decideHeader row.ne row.clean last bytes row.mode with bad | ⟨decl,_,h⟩
  · exact .inl bad
  obtain ⟨t,b⟩ := HeaderPath.start h
  by_cases ok : ∃ n rest, readName (line.dropWhile (!space ·)) 58 = some (n,rest) ∧
      n ∉ prior.map Decl.name
  · obtain ⟨n,body,read,fresh⟩ := ok
    exact .inr ⟨n,body,t,row,b,live,decl,read,fresh,heap⟩
  have eq : token line ++ line.dropWhile (!space ·) = line := List.takeWhile_append_dropWhile
  have len := congrArg List.length eq
  rw [List.length_append] at len
  have data := (At_append.mp bytes).1
  rw [←eq] at data
  have active : Trie.Live prior t := live.frame (.of_eq b.mem b.heap)
  have bad := active.blocked b.arg (by rw [b.p]; have := row.low; omega)
    (xs := line.dropWhile (!space ·)) (by rw [b.p,b.stop]; omega)
    (by rw [b.stop]; exact row.high) (by rw [b.mem,b.p]; exact (At_append.mp data).2)
    (by omega) ok
  exact .inl (bad.same b.run b.mem)

namespace Opened
variable (h : Opened prior line n body s t)
include h

theorem span : n.length + body.length < line.length ∧ ∀ c ∈ body, 1 ≤ c ∧ c ≤ 127 := by
  obtain ⟨_,_,lead,gap,eq⟩ := name_span h.read
  have split : token line ++ line.dropWhile (!space ·) = line := List.takeWhile_append_dropWhile
  rw [eq] at split
  constructor
  · have len := congrArg List.length split
    simp only [List.length_append,List.length_cons] at len
    omega
  · intro c hit
    have := h.row.clean c (by rw [←split]; simp [hit])
    omega

theorem reserve (r : Rule) :
    ∃ u, HeaderPath.Claimed Trie.api prior ⟨n,line,r⟩ body s u := by
  have := h.span.1
  have := h.heap
  exact HeaderPath.reserve (Row.loc h.row) h.live h.head h.fresh
    (by change nameSize prior + n.length ≤ _; omega) h.read

theorem parsed (rule : (if token line = ascii "def" then some Rule.term else classify body) = some r) :
    ProofSource.read line = some ⟨n,line,r⟩ := by
  simp only [ProofSource.read,h.decl,Bool.not_true,Bool.false_eq_true,ite_false,h.read,
    Option.bind_eq_bind,Option.bind_some,rule]

end Opened

end Decision
end FormLang.Stage2.ModuleGuest
