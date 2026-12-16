import FormLang.Stage2.LogicRadixGuestForest
import FormLang.Stage2.LogicRadixGuestRows
import FormLang.Stage2.LogicRadixGuestInit

/-!
# Slot 12 logical parser: the guest radix interner

`begin_run` starts with the tactic handoff. `total` then applies to any
number of calls interspersed with parser-local writes (`Inv.frame`). The
result cut is *before* the `ret` dispatch, with that register preserved.
All paths are in the single resolved program of `LogicParserGuestRun`.
No memory reset, successful lookup, capacity assumption, or already valid
formula is required. The caller supplies a live first operand, a supported
tag, and a bounded second operand. These are not tests performed by the
interner. The arithmetic is the named guest's natural-number semantics.
-/
namespace FormLang.Stage2.LogicParserGuest.Radix

variable {addr : Names} {s t u : St} {f : Table}

private theorem Intact.hit (st : Intact s t) (inv : Inv addr s f)
    (found : f (s.regs R.a) (key s) = t.regs R.node) (live : t.regs R.node ≠ 0) :
    Inv addr t f ∧ Returns s t f f := by
  have same (i : Nat) : t.mem i = s.mem i := by rw [st.mem]
  exact ⟨inv.frame st.n (st.regs R.indices (by decide)) st.out st.heap (fun i _ => same i),
    st.regs,fun _ => rfl,found,live,.inl ⟨rfl,st.mem,st.out,st.n,st.heap⟩,fun i _ _ => same i⟩

/-- A live table hit bypasses every allocation guard, even if all three
arenas are full. -/
theorem reuse_run (inv : Inv addr s f) (tag : s.regs R.tag ≤ 5) (right : s.regs R.b < 1943216)
    (old : f (s.regs R.a) (key s) ≠ 0) :
    ∃ t, Run B.intern s B.result t ∧ Inv addr t f ∧ Returns s t f f ∧
      t.regs R.node = f (s.regs R.a) (key s) ∧ t.mem = s.mem := by
  obtain ⟨owner,all⟩ := inv.forest
  obtain empty | tr := all _ (inv.rows old).1
  · exact False.elim (old (empty.2 _))
  rcases lookup inv (tr.search (s := rootWord s) rfl (key_band tag right)) with
    ⟨t,path,intact,found,live⟩ | miss
  · obtain ⟨post,ret⟩ := intact.hit inv found live
    exact ⟨t,path,post,ret,found.symm,intact.mem⟩
  · exact False.elim (old miss.1)

/-- Space is needed only on a miss. A vacant root does not consume a branch. -/
def Space (s : St) := Affordable s ∧ (s.mem (rootWord s) = 0 ∨ s.regs R.heap < 11600000)

private theorem nonempty {m owner row : RAM} {h a n lo p : Nat}
    (tree : Tree m owner h a row n lo p) : p ≠ 0 := by
  induction tree with
  | tip pos => exact Nat.ne_of_gt pos
  | skip _ _ ih => exact ih
  | fork br => have := br.start; omega

/-- On a miss, exactly the private or public charge and (if necessary)
the branch guard separate a fresh publication from an executed halt. -/
theorem outcome (inv : Inv addr s f) (root : Root addr s (s.regs R.a))
    (tag : s.regs R.tag ≤ 5) (right : s.regs R.b < 1943216) :
    (Stopped B.intern s ∧ f (s.regs R.a) (key s) = 0 ∧ ¬Space s) ∨
    ((f (s.regs R.a) (key s) ≠ 0 ∨ Space s) ∧
      ∃ t g, Run B.intern s B.result t ∧ Inv addr t g ∧ Returns s t f g) := by
  have bound := key_band tag right
  obtain ⟨owner,all⟩ := inv.forest
  rcases all _ root with ⟨vacant,empty⟩ | tree
  · obtain ⟨w,path,keep,slot⟩ := empty_run (s := s) vacant
    have hole := Hole.empty inv keep slot
    rcases finish_run inv root hole with fail | ⟨t,tail,rec⟩
    · exact .inl ⟨fail.1.before path,empty _,fun room => fail.2 room.1⟩
    · have forest := rec.vacant inv hole root all bound empty slot
      exact .inr ⟨.inr ⟨rec.afford,.inl vacant⟩,t,extend s t f,path.trans tail,
        rec.inv inv hole root tag right (empty _) forest,
        rec.returns inv hole (empty _)⟩
  rcases lookup inv (tree.search (s := rootWord s) rfl bound) with
    ⟨t,path,keep,found,live⟩ | ⟨zero,t,l,i,c,path,atFork,edit⟩
  · exact .inr ⟨.inl (fun eq => live (found.symm.trans eq)),t,f,path,keep.hit inv found live⟩
  have slot := edit.below.slot (.inl rfl)
  rcases fork_run inv root slot atFork with fail | ⟨w,branch,fork⟩
  · exact .inl ⟨fail.1.before path,zero,fun room =>
      (Nat.not_lt.mpr fail.2) (room.2.resolve_left (nonempty tree))⟩
  have prefixPath := path.trans branch
  rcases finish_run inv root fork.toHole with fail | ⟨v,tail,rec⟩
  · exact .inl ⟨fail.1.before prefixPath,zero,fun room => fail.2 room.1⟩
  · have forest := rec.branched inv fork root all edit
    have room : s.regs R.heap < 11600000 := by have := fork.bound; have := fork.bump; omega
    exact .inr ⟨.inr ⟨rec.afford,.inr room⟩,v,extend s v f,prefixPath.trans tail,
      rec.inv inv fork.toHole root tag right zero forest,rec.returns inv fork.toHole zero⟩

theorem fresh_run (inv : Inv addr s f) (root : Root addr s (s.regs R.a))
    (tag : s.regs R.tag ≤ 5) (right : s.regs R.b < 1943216)
    (miss : f (s.regs R.a) (key s) = 0) (space : Space s) :
    ∃ t g, Run B.intern s B.result t ∧ Inv addr t g ∧ Returns s t f g ∧ Added s t f g := by
  obtain ⟨_,t,g,path,post,ret⟩ := (outcome inv root tag right).resolve_left (fun r => r.2.2 space)
  exact ⟨t,g,path,post,ret,ret.fresh miss⟩

theorem exhausted (inv : Inv addr s f) (root : Root addr s (s.regs R.a))
    (tag : s.regs R.tag ≤ 5) (right : s.regs R.b < 1943216)
    (miss : f (s.regs R.a) (key s) = 0) (full : ¬Space s) : Stopped B.intern s :=
  ((outcome inv root tag right).resolve_right fun r => full (r.1.resolve_left (not_not_intro miss))).1

/-- Both branches are constructive. In particular rejection is an executed
path to the unique halt with status still nonzero and length still zero. -/
theorem total (addr : Names) : TotalCut addr := by
  intro s f inv root tag right
  exact (outcome inv root tag right).imp And.left And.right

/-- The compositional form for an already reached successful parser path. -/
theorem intern (inv : Inv addr s f) (root : Root addr s (s.regs R.a)) (tag : s.regs R.tag ≤ 5)
    (right : s.regs R.b < 1943216) (ok : Success B.intern s u) :
    ∃ t g, Run B.intern s B.result t ∧ Success B.result t u ∧ Inv addr t g ∧ Returns s t f g :=
  TotalCut.success (total addr) inv root tag right ok

end FormLang.Stage2.LogicParserGuest.Radix
