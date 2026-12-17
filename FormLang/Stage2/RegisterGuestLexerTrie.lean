import FormLang.Stage2.RegisterGuestLexerTrieWalk
import FormLang.Stage2.RegisterGuestLexerClassify

/-! Maximal identifier execution in the running register assembler. The
initial byte is dispatched at the root. Subsequent bytes use the child
link, so that a digit continues a name instead of starting a numeral.
The non-part lookahead is read but is not consumed. -/
namespace FormLang.Stage2.RegisterGuest
open SelfHost SelfHost.Stage1 NamedParse

namespace Trie
variable {s t u : St} {d e f : Dict} {x cs : Bytes} {stop n : Nat}

private def Region (p len : Nat) : Prop :=
  p + len < 5050 ∨ 5050 < p ∧ p + len < 2000000

private theorem Advance.text (one : Advance d e s t 1)
    (bytes : At s.mem (s.regs R.p + 1) (cs ++ [stop]))
    (safe : Region (s.regs R.p) (cs.length + 1)) :
    At t.mem (t.regs R.p) (cs ++ [stop]) ∧ Region (t.regs R.p) cs.length := by
  rw [one.p]
  unfold Region at safe ⊢
  refine ⟨At_frame bytes ?_,by omega⟩
  intro i lo hi
  simp only [List.length_append,List.length_cons,List.length_nil] at hi
  exact one.same i (by omega) (by omega)

private theorem Advance.cons (one : Advance d e s t 1) (rest : Advance e f t u n) :
    Advance d f s u (n+1) := by
  refine ⟨fun i lo ne => (rest.same i lo ne).trans (one.same i lo ne),
    rest.cursor.trans one.cursor,rest.gap.trans one.gap,rest.start.trans one.start,
    ?_,?_,one.keep.trans rest.keep⟩
  · rw [rest.p,one.p]; omega
  · have := one.growth; have := rest.growth; omega

private theorem Located.child (here : Located d s x) : s.regs R.link ≠ 5050 := by
  rw [here.link]
  have := here.inv.bounds _ here.present
  omega

private theorem consume (c : Nat) (inv : Inv d (s.regs R.heap) s.mem) (live : Parent d x)
    (link : s.regs R.link = first d x) :
    ∃ e t, Run B.letter (setReg s R.ch c) B.classify t ∧
      Advance d e s t 1 ∧ Located e t (x ++ [c]) := by
  obtain ⟨e,t,run,a,node⟩ := letter (s := setReg s R.ch c) inv live link
  exact ⟨e,t,run,⟨a.same,a.cursor,a.gap,a.start,a.p,a.growth,a.keep⟩,node⟩

/-- Generalize over the prefix already recognized. In particular the
induction does not assume the rest of the spelling is already in RAM as
trie nodes, nor that the remaining characters will all require insertion. -/
private theorem suffix (node : Located d s x) (nonempty : x ≠ [])
    (parts : ∀ b ∈ cs, Part b) (endByte : ¬Part stop)
    (bytes : At s.mem (s.regs R.p) (cs ++ [stop])) (safe : Region (s.regs R.p) cs.length) :
    ∃ e t, Run B.classify s B.name_token t ∧ Advance d e s t cs.length ∧ Located e t (x ++ cs) := by
  induction cs generalizing d s x with
  | nil =>
    rw [List.append_nil]
    have run := Classify.endName (At_cons.mp bytes).1 endByte node.child
    exact ⟨d,_,run,⟨fun _ _ _ => rfl,rfl,rfl,rfl,rfl,Nat.le_refl _,.refl d⟩,
      node.inv,node.present,node.name,node.link⟩
  | cons c cs ih =>
    obtain ⟨part,more⟩ := List.forall_mem_cons.mp parts
    obtain ⟨hd,tl⟩ := At_cons.mp bytes
    have start := Classify.part hd part node.child
    have link : s.regs R.link = first d x := by rw [first,ite_eq_right nonempty,node.link]
    obtain ⟨e,t,run,one,next⟩ := consume c node.inv (.inr node.present) link
    obtain ⟨input,bound⟩ := one.text tl safe
    obtain ⟨f,u,tail,rest,done⟩ := ih next (by simp) more input bound
    rw [List.append_assoc,List.singleton_append] at done
    exact ⟨f,u,start.trans (run.trans tail),one.cons rest,done⟩

theorem cut : TrieCut Inv := by
  refine ⟨Inv.init,Inv.frame,Inv.toTable,?_⟩
  intro s d x stop inv id endByte bytes safe
  cases x with
  | nil => exact False.elim id
  | cons c cs =>
    obtain ⟨initial,parts⟩ := id
    obtain ⟨hd,tl⟩ := At_cons.mp bytes
    have start := Classify.beginName hd initial
    obtain ⟨e,t,run,one,next⟩ := consume (s := setReg s R.link 5050) (x := []) c inv (.inl rfl) rfl
    obtain ⟨input,bound⟩ := one.text tl safe
    obtain ⟨f,u,tail,rest,done⟩ := suffix next (by simp) parts endByte input bound
    have all := one.cons rest
    exact ⟨f,u,start.trans (run.trans tail),done.inv,all.same,all.cursor,all.gap,all.start,
      all.p,all.growth,all.keep,done.present,done.name⟩

end Trie

/-- Expose only the scanner's initialization, frame, table and interning
contracts. This is a named-control run, not a machine-safety assumption. -/
theorem trie : ∃ Inv, TrieCut Inv := ⟨Trie.Inv,Trie.cut⟩

end FormLang.Stage2.RegisterGuest
