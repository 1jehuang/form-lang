import FormLang.Stage2.ModuleGuestDecideExpand
import FormLang.Stage2.ModuleGuestDecideRule

/-! Decide a whole nonempty row. Each successful branch provides exactly
what the named row executor needs. Each failing branch includes all the
preceding tests and writes up to a real error halt. -/
namespace FormLang.Stage2.ModuleGuest
open ProofJobs ProofSource SelfHost SelfHost.Stage1

namespace Decision
variable {s t u : St} {prior : List Decl} {line n body goal args : Cells} {d : Decl}
  {src : Source} {xs : List Bound} {x : Bound} {p : Logic} {r : Rule}

private theorem malformed (info : Opened prior line n body s t)
    (other : token line ≠ ascii "def") (bad : classify body = none)
    (lo : 1048576 ≤ s.regs R.out) : Blocked B.row s := by
  obtain ⟨a,e⟩ := info.statement other .term
  rcases Rules.blockedFrom bad info.span.2 e.line e.lo e.data e.stop with stop | ⟨v,m,low⟩
  · exact before e.reg e.path stop
  obtain ⟨goal,args,raw,miss⟩ := m.raw
  rcases expansion info e (e.reg.move m.mem m.regs) (e.path.trans m.run) m.kind raw low lo with
    halt | ok
  · exact halt
  obtain ⟨_,_,_,hit,_⟩ := ok.expanded
  cases miss.symm.trans hit

private theorem affine (info : Opened (previous xs) line n body s t) (book : RowBook src xs)
    (start : Stage Trie.api src xs s)
    (parsed : read line = some ⟨n,line,.affine⟩)
    (path : Run B.row s B.job u) (reg : Registered Trie.api (previous xs) ⟨n,line,.affine⟩ s u) :
    Blocked B.row s ∨ Next src xs line s := by
  rcases room reg.data with bad | ⟨mode,size⟩
  · exact .inl (before reg path bad)
  rw [reg.mode] at mode
  change u.regs R.out + line.length + n.length + 3 ≤ 2097152 at size
  rw [reg.out,start.stream.out] at size
  have fit : (sent src xs).length + line.length + n.length + 3 ≤ 1048576 := by omega
  let x : Bound := ⟨⟨n,line,.affine⟩,[]⟩
  refine .inr ⟨x,rfl,special (x := x) book start.cap parsed info.row.clean info.fresh info.heap
    (info.row.short mode) rfl (fun _ eq => by cases eq) fit (j := ⟨5,[n],line⟩) rfl ?_,
    fun h => False.elim (mode h)⟩
  rw [record]
  simp only [List.length_cons,List.length_nil,List.length_append]
  omega

private theorem logical (info : Opened (previous xs) line n body s t) (book : RowBook src xs)
    (start : Stage Trie.api src xs s) (parsed : read line = some ⟨n,line,.logic p⟩)
    (ok : Allowed (previous xs) ⟨n,line,.logic p⟩ p.goal args s)
    (found : readUses (args.splitOn 59) = some (p.uses,p.tactics)) : Next src xs line s := by
  obtain ⟨deps,script,gs,hit,prev,fit,cap,total⟩ := ok.expanded
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (hit.symm.trans found))
  let x : Bound := ⟨⟨n,line,.logic p⟩,gs⟩
  have room := ok.room
  change s.regs R.out + line.length + n.length + 3 ≤ 2097152 at room
  change s.regs R.out + n.length + 2 + (p.payload gs).length + 1 ≤ 2097152 at total
  rw [start.stream.out] at room total
  have limit : ∀ l, x.decl.rule = .logic l → (l.payload gs).length ≤ 262144 := by
    intro l eq
    cases Rule.logic.inj eq
    exact cap
  refine ⟨x,rfl,special (x := x) book start.cap parsed info.row.clean info.fresh info.heap
    (info.row.short ok.localMode) ⟨prev,fit⟩ limit
    (by change (sent src xs).length + line.length + n.length + 3 ≤ _; omega)
    (j := ⟨4,[n],p.payload gs⟩) rfl ?_,fun h => False.elim (ok.localMode h)⟩
  rw [record]
  simp only [List.length_cons,List.length_nil,List.length_append]
  omega

theorem decideRow (row : Row line s) (book : RowBook src xs)
    (start : Stage Trie.api src xs s) (space : Space xs line) :
    Blocked B.row s ∨ Next src xs line s := by
  rcases inspect row start.live (space.heap book) with bad | ⟨n,body,t,h⟩
  · exact .inl bad
  by_cases defn : token line = ascii "def"
  · obtain ⟨u,c⟩ := h.reserve .term
    have direct : Run B.classify u B.term u := .yes (decide_eq_true (c.kind.mpr defn)) .refl
    exact term h book start space (h.parsed (ite_eq_left defn)) (c.run.trans direct) c.reg
  cases found : classify body with
  | none => exact .inl (malformed h defn found start.ranges.1.1)
  | some r =>
    obtain ⟨a,e⟩ := h.statement defn r
    obtain ⟨u,c,low⟩ := Rules.classified found h.span.2 e.line e.lo e.data e.stop
    have parsed := h.parsed ((ite_eq_right defn).trans found)
    have reg := e.reg.move c.mem c.regs
    have path := e.path.trans c.run
    cases r with
    | term => exact term h book start space parsed path reg
    | affine => exact affine h book start parsed path reg
    | logic p =>
      obtain ⟨tag,slice⟩ := c.logic p rfl
      obtain ⟨args,raw,hit⟩ := slice.raw
      rcases expansion h e reg path tag raw low start.ranges.1.1 with bad | ok
      · exact .inl bad
      exact .inr (logical h book start parsed ok hit)

end Decision
end FormLang.Stage2.ModuleGuest
