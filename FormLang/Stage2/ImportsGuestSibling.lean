import FormLang.Stage2.ImportsGuestAllocate

/-! Concrete walks of `sibling`, including execution of the allocation
block on a miss. The frame records all live registers of both callers:
snapshot indexing and reference lookup use the same `intern` loop. -/
namespace FormLang.Stage2.ImportsGuest.Trie
open ProofJobs

structure Fixed (s t : St) : Prop where
  start : t.regs R.start = s.regs R.start
  stop : t.regs R.stop = s.regs R.stop
  mode : t.regs R.mode = s.regs R.mode
  raw : t.regs R.raw = s.regs R.raw
  root : t.regs R.root = s.regs R.root
  out : t.regs R.out = s.regs R.out
  requests : t.regs R.requests = s.regs R.requests
  sp : t.regs R.sp = s.regs R.sp
  limit : t.regs R.limit = s.regs R.limit
  budget : t.regs R.budget = s.regs R.budget

structure Advance (d e : Dict) (s t : St) (n : Nat) : Prop extends Fixed s t where
  p : t.regs R.p = s.regs R.p + n
  growth : t.regs R.heap ≤ s.regs R.heap + 5*n
  keep : Extends d e
  src : field e t.mem 3 = field d s.mem 3
  mark : field e t.mem 4 = field d s.mem 4
  same : ∀ i, i < 4800000 → i ≠ 5000 → t.mem i = s.mem i

theorem Advance.trans {d e f : Dict} {s t u : St} {n k : Nat}
    (a : Advance d e s t n) (b : Advance e f t u k) : Advance d f s u (n+k) := by
  refine ⟨⟨b.start.trans a.start,b.stop.trans a.stop,b.mode.trans a.mode,b.raw.trans a.raw,
    b.root.trans a.root,b.out.trans a.out,b.requests.trans a.requests,b.sp.trans a.sp,
    b.limit.trans a.limit,b.budget.trans a.budget⟩,?_,?_,a.keep.trans b.keep,
    b.src.trans a.src,b.mark.trans a.mark,fun i lo ne => (b.same i lo ne).trans (a.same i lo ne)⟩
  · rw [b.p,a.p,Nat.add_assoc]
  · have := a.growth; have := b.growth; omega

theorem Advance.stationary {d : Dict} {s t : St} (fixed : Fixed s t)
    (p : t.regs R.p = s.regs R.p) (heap : t.regs R.heap = s.regs R.heap) (mem : t.mem = s.mem) :
    Advance d d s t 0 := by
  exact ⟨fixed,p,Nat.le_of_eq heap,.refl _,by rw [mem],by rw [mem],fun _ _ _ => congrFun mem _⟩

structure Located (d : Dict) (s : St) (x : Cells) : Prop where
  inv : Inv d (s.regs R.heap) s.mem
  present : d x ≠ 0
  name : s.regs R.node = d x
  link : s.regs R.link = d x + 2

private def look (s : St) (i q : Nat) := setReg (setReg s R.link i) R.node q

private theorem load (s : St) :
    Run B.accepted s B.sibling (look s (s.regs R.link) (s.mem (s.regs R.link))) := by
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
    by_cases a : k = R.node <;> by_cases b : k = R.link <;> simp [look,setReg,a,b]
  refine Run.no (decide_eq_false nz) (Run.no (decide_eq_false ne) ?_)
  refine Run.assign (Run.assign (Run.jump (l := .sibling) ?_))
  change Run B.sibling (look (look s i q) (q+1) (s.mem (q+1))) _ _
  rw [reset]
  exact Run.refl

variable {d : Dict} {s : St} {x cs : Cells} {i last : Nat}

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
  let u := setReg (look s i 0) R.node (s.regs R.heap)
  {setReg u R.heap (s.regs R.heap + 5) with
    mem := allocate s.mem i (s.regs R.heap) (s.regs R.ch)}

private theorem fill (s : St) (i : Nat) : Run B.allocate (look s i 0) B.matched (fresh s i) := by
  refine Run.assign (Run.assign (Run.store ?_))
  iterate 5 refine Run.store ?_
  exact Run.label Run.refl

private def down (s : St) := setReg (setReg s R.link (s.regs R.node + 2)) R.p (s.regs R.p + 1)

private theorem matched (s : St) : Run B.matched s B.letter (down s) :=
  Run.assign (Run.assign (Run.jump (l := .letter) Run.refl))

/-- One accepted byte, reaching the next limit check. In particular, the
selected node is the identity of the entire prefix, not of its last byte. -/
theorem accepted (inv : Inv d (s.regs R.heap) s.mem) (live : Parent d x)
    (link : s.regs R.link = first d x) :
    ∃ e t, Run B.accepted s B.letter t ∧ Advance d e s t 1 ∧ Located e t (x ++ [s.regs R.ch]) := by
  obtain ⟨q,bs,kids⟩ := inv.links x live
  have start := load s
  rw [link] at start
  rcases kids.chain.walk with ⟨nz,j,hit⟩ | ⟨absent,miss⟩
  · exact ⟨d,_,start.trans (hit.trans (matched _)),
      ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,Nat.le_add_right _ _,.refl d,rfl,rfl,
        fun _ _ _ => rfl⟩,inv,nz,rfl,rfl⟩
  · have zero : d (x ++ [s.regs R.ch]) = 0 :=
      Decidable.byContradiction fun nz => absent (kids.complete _ nz)
    obtain ⟨e,next,keep,added,src,mark,same⟩ := inv.insert live kids zero
    have nz : e (x ++ [s.regs R.ch]) ≠ 0 := by rw [added]; have := inv.floor; omega
    exact ⟨e,_,start.trans (miss.trans ((fill s q).trans (matched _))),
      ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,Nat.le_refl _,keep,src,mark,same⟩,
      next,nz,added.symm,congrArg (· + 2) added.symm⟩

end FormLang.Stage2.ImportsGuest.Trie
