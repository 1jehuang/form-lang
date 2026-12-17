import FormLang.Stage2.ModuleGuestJob
import FormLang.Stage2.ModuleGuestRoute

/-! Specialized job composition. Both the preliminary line-size test and
the final expanded size are derived. In the logic case the name is still
marked, not an earlier theorem, when dependency lookup starts. -/
namespace FormLang.Stage2.ModuleGuest
open ProofJobs ProofSource SelfHost SelfHost.Stage1
open ProofDriver (wire)

structure JobDone (trie : TrieAPI) (prior : List Decl) (d : Decl) (j : Job) (s t : St) : Prop where
  run : Run B.job s B.next t
  live : trie.Live (d :: prior) t
  data : At t.mem (s.regs R.out) (wire [j])
  out : t.regs R.out = s.regs R.out + (wire [j]).length
  mode : t.regs R.mode = s.regs R.mode
  stop : t.regs R.stop = s.regs R.stop
  names : t.regs R.names = s.regs R.names
  terms : t.regs R.terms = s.regs R.terms
  frame : ∀ a, a ≠ 5005 → (a < 3700000 ∨ 8500000 ≤ a) →
    (a < s.regs R.out ∨ t.regs R.out ≤ a) → t.mem a = s.mem a

variable {s t u : St} {trie : TrieAPI} {prior : List Decl} {d : Decl} {j : Job}
  {x : Bound} {xs : List Bound} {src : Source} {p : Logic} {gs : List Cells}

theorem JobDone.row (h : JobDone trie prior d j s t) : RowFrame s t :=
  ⟨by rw [h.out]; omega,Nat.le_of_eq h.names.symm,Nat.le_of_eq h.terms.symm,
    fun a away off _ _ => h.frame a (by unfold Apart at away; omega) away.2.2.2 off⟩

namespace DirectJob

private theorem logic (api : LogicAPI trie) (reg : Registered trie prior d s t)
    (mode : t.regs R.mode ≠ 1) (lo : 1048576 ≤ t.regs R.out)
    (room : t.regs R.out + d.line.length + d.name.length + 3 ≤ 2097152)
    (tag : t.regs R.kind = 4) (rule : d.rule = .logic p) (data : LogicSlice p t)
    (deps : Dependencies prior p.uses gs) (fit : fits p gs)
    (cap : (p.payload gs).length ≤ 262144)
    (total : t.regs R.out + (wire [⟨4,[d.name],p.payload gs⟩]).length ≤ 2097152) :
    ∃ u, JobDone trie prior d ⟨4,[d.name],p.payload gs⟩ t u := by
  obtain ⟨v,path,a,_⟩ := header reg.data mode lo room tag
  rw [ite_eq_left (by rfl : (4 : Nat) = 4)] at path
  have out := a.out
  rw [record,List.length_append] at total
  have lim : v.regs R.out + (p.payload gs).length + 1 ≤ 2097152 := by
    rw [List.length_append (as := p.payload gs),List.length_singleton] at total
    unfold heading at out; omega
  have high : v.regs R.out ≤ 2097152 := by omega
  have node : v.regs R.name = t.regs R.name := a.regs _ (by decide) (by decide)
  have marked : trie.Marked prior d.name (v.regs R.name) v := by
    rw [node]; exact trie.marked_frame reg.marked (a.table lo high)
  obtain ⟨u,b⟩ := api.run d.line marked (by rw [node]; exact reg.node.1)
    (by rw [node]; exact reg.node.2) (a.logic data high)
    (by rw [a.regs R.stop (by decide) (by decide)]; exact reg.data.hi)
    deps fit cap (by omega) lim
  have live : trie.Live (d :: prior) u := by
    have eq : Decl.mk d.name d.line (.logic p) = d := by rw [←rule]
    rw [←eq]; exact b.live
  have hi := b.out
  refine ⟨u,path.trans b.run,live,?_,?_,b.mode.trans (a.regs _ (by decide) (by decide)),
    b.stop.trans (a.regs _ (by decide) (by decide)),b.names.trans (a.regs _ (by decide) (by decide)),
    b.terms.trans (a.regs _ (by decide) (by decide)),?_⟩
  · rw [record]
    change At u.mem (t.regs R.out) (heading 4 d.name ++ (p.payload gs ++ [0]))
    rw [At_append,←out]
    exact ⟨At_frame a.wrote.data (fun i l h => b.frame i (by omega) (by omega) (by omega)),b.payload⟩
  · rw [record,List.length_append,List.length_append (as := p.payload gs),List.length_singleton]
    unfold heading at out; omega
  · exact fun i no off h => (b.frame i no off (by omega)).trans (a.frame (by omega))

private theorem total (spec : RowSpec src xs x) (stream : Stream (sent src xs) t)
    (hit : x.special = some j) :
    t.regs R.out + x.decl.line.length + x.decl.name.length + 3 ≤ 2097152 ∧
    t.regs R.out + (wire [j]).length ≤ 2097152 := by
  have bound := spec.cap.out
  rw [(sent_special hit).1,List.length_append] at bound
  have room := spec.room j hit
  rw [stream.out]; omega

theorem run (api : LogicAPI trie) (spec : RowSpec src xs x)
    (head : Routed trie (previous xs) x.decl s t) (stream : Stream (sent src xs) t)
    (mode : t.regs R.mode ≠ 1) (notTerm : x.decl.rule ≠ .term) :
    ∃ j u, x.special = some j ∧ JobDone trie (previous xs) x.decl j t u := by
  have lo : 1048576 ≤ t.regs R.out := by rw [stream.out]; omega
  cases eq : x.decl.rule with
  | term => contradiction
  | affine =>
    have hit : x.special = some ⟨5,[x.decl.name],x.decl.line⟩ := by simp [Bound.special,eq]
    obtain ⟨room,cap⟩ := total spec stream hit
    obtain ⟨u,path,out⟩ := affine head.reg.data mode lo room (head.affine eq)
    have closed := trie.close (d := x.decl) head.reg.marked (.inr eq)
    exact ⟨_,u,hit,path,trie.live_frame closed (out.table lo (by rw [out.out]; exact cap)),
      out.wrote.data,out.out,out.regs _ (by decide) (by decide),out.regs _ (by decide) (by decide),
      out.regs _ (by decide) (by decide),out.regs _ (by decide) (by decide),fun _ _ _ h => out.frame h⟩
  | logic p =>
    let j : Job := ⟨4,[x.decl.name],p.payload x.premises⟩
    have hit : x.special = some j := by simp [Bound.special,eq,j]
    obtain ⟨room,cap⟩ := total spec stream hit
    have resolved := spec.resolved
    rw [eq,Resolved] at resolved
    have valid := spec.valid j hit
    simp only [Job.valid,j,Bool.and_eq_true,decide_eq_true_eq] at valid
    have bound : (p.payload x.premises).length ≤ 262144 := valid.1.1.2.2.2.2.2.2
    obtain ⟨tag,data⟩ := head.logic p eq
    obtain ⟨u,done⟩ := logic api head.reg mode lo room tag eq data resolved.1 resolved.2 bound cap
    exact ⟨j,u,hit,done⟩

end DirectJob
end FormLang.Stage2.ModuleGuest
