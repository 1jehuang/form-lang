import FormLang.Stage2.RegisterGuestLexerTrieInsert

/-! Concrete runs of the register guest's sibling loop. Equality keeps
the old address. On a miss the loop's actual final `link` is exactly the
slot required by the insertion lemma. -/
namespace FormLang.Stage2.RegisterGuest.Trie
open NamedParse

/-- Scanner fields preserved or advanced across `n` identifier bytes. -/
structure Advance (d e : Dict) (s t : St) (n : Nat) : Prop where
  same : ∀ i, i < 2000000 → i ≠ 5050 → t.mem i = s.mem i
  cursor : t.regs R.cursor = s.regs R.cursor
  gap : t.regs R.gap = s.regs R.gap
  start : t.regs R.start = s.regs R.start
  p : t.regs R.p = s.regs R.p + n
  growth : t.regs R.heap ≤ s.regs R.heap + 5 * n
  keep : Extends d e

structure Located (d : Dict) (s : St) (x : Bytes) : Prop where
  inv : Inv d (s.regs R.heap) s.mem
  present : d x ≠ 0
  name : s.regs R.name = d x
  link : s.regs R.link = d x + 2

private def look (s : St) (i q : Nat) := setReg (setReg s R.link i) R.name q

private theorem load (s : St) :
    Run B.letter s B.sibling (look s (s.regs R.link) (s.mem (s.regs R.link))) := by
  have id : setReg s R.link (s.regs R.link) = s := by
    refine NamedScalar.State.ext ?_ rfl
    funext k
    by_cases eq : k = R.link
    · subst k; rfl
    · exact ite_eq_right eq
  rw [look,id]
  exact Run.assign (Run.label Run.refl)

private theorem skip (s : St) (i q : Nat) (nz : q ≠ 0) (ne : s.mem q ≠ s.regs R.ch) :
    Run B.sibling (look s i q) B.sibling (look s (q+1) (s.mem (q+1))) := by
  have reset : look (look s i q) (q+1) (s.mem (q+1)) = look s (q+1) (s.mem (q+1)) := by
    refine NamedScalar.State.ext ?_ rfl
    funext k
    by_cases a : k = R.name <;> by_cases b : k = R.link <;> simp [look,setReg,a,b]
  refine Run.no (decide_eq_false nz) (Run.no (decide_eq_false ne) ?_)
  refine Run.assign (Run.assign (Run.jump (l := .sibling) ?_))
  change Run B.sibling (look (look s i q) (q+1) (s.mem (q+1))) _ _
  rw [reset]
  exact Run.refl

variable {d : Dict} {s : St} {x cs : Bytes} {i last : Nat}

private theorem Chain.walk (xs : Chain d s.mem x last i cs) :
    (d (x ++ [s.regs R.ch]) ≠ 0 ∧ ∃ j, Run B.sibling (look s i (s.mem i))
      B.matched (look s j (d (x ++ [s.regs R.ch])))) ∨
    (s.regs R.ch ∉ cs ∧ Run B.sibling (look s i (s.mem i)) B.allocate (look s last 0)) := by
  induction xs with
  | nil zero =>
    rw [zero]
    exact .inr ⟨List.not_mem_nil,Run.yes (l := .allocate) rfl Run.refl⟩
  | @cons k b bs ptr nz char _ ih =>
    rw [ptr]
    by_cases eq : b = s.regs R.ch
    · subst b
      exact .inl ⟨nz,k,Run.no (decide_eq_false nz)
        (Run.yes (l := .matched) (decide_eq_true char) Run.refl)⟩
    have step := skip s k _ nz (fun same => eq (char.symm.trans same))
    rcases ih with ⟨live,j,hit⟩ | ⟨absent,miss⟩
    · exact .inl ⟨live,j,step.trans hit⟩
    · exact .inr ⟨fun mem => absent ((List.mem_cons.mp mem).resolve_left (Ne.symm eq)),
        step.trans miss⟩

private def fresh (s : St) (i : Nat) : St :=
  let u := setReg (look s i 0) R.name (s.regs R.heap)
  {setReg u R.heap (s.regs R.heap + 5) with
    mem := allocate s.mem i (s.regs R.heap) (s.regs R.ch)}

private theorem fill (s : St) (i : Nat) : Run B.allocate (look s i 0) B.matched (fresh s i) := by
  refine Run.assign (Run.assign (Run.store ?_))
  iterate 5 refine Run.store ?_
  exact Run.label Run.refl

private def down (s : St) := setReg (setReg s R.link (s.regs R.name + 2)) R.p (s.regs R.p + 1)

private theorem matched (s : St) : Run B.matched s B.classify (down s) :=
  Run.assign (Run.assign (Run.jump (l := .classify) Run.refl))

/-- One `letter` consumes exactly one byte, traversing however many
siblings precede it, and charges at most one new node. -/
theorem letter (inv : Inv d (s.regs R.heap) s.mem) (live : Parent d x)
    (link : s.regs R.link = first d x) :
    ∃ e t, Run B.letter s B.classify t ∧ Advance d e s t 1 ∧ Located e t (x ++ [s.regs R.ch]) := by
  obtain ⟨q,bs,kids⟩ := inv.links x live
  have start := load s
  rw [link] at start
  rcases kids.chain.walk with ⟨nz,j,hit⟩ | ⟨absent,miss⟩
  · exact ⟨d,_,start.trans (hit.trans (matched _)),
      ⟨fun _ _ _ => rfl,rfl,rfl,rfl,rfl,Nat.le_add_right _ _,.refl d⟩,inv,nz,rfl,rfl⟩
  · have zero : d (x ++ [s.regs R.ch]) = 0 :=
      Decidable.byContradiction fun nz => absent (kids.complete _ nz)
    obtain ⟨e,next,keep,added,same⟩ := inv.insert live kids zero
    have nz : e (x ++ [s.regs R.ch]) ≠ 0 := by rw [added]; have := inv.floor; omega
    exact ⟨e,_,start.trans (miss.trans ((fill s q).trans (matched _))),
      ⟨same,rfl,rfl,rfl,rfl,Nat.le_refl _,keep⟩,next,nz,added.symm,congrArg (· + 2) added.symm⟩

end FormLang.Stage2.RegisterGuest.Trie
