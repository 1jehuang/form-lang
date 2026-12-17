import FormLang.Stage2.ModuleGuestTrieInsert

/-!
Slot 16, `identifier` through `child`. The heap allowance is charged per
new byte, never per sibling examined. If the entire spelling already has
a node, the walk requires no space and returns the original memory.
-/
namespace FormLang.Stage2.ModuleGuest.Trie
open ProofJobs ProofSource SelfHost SelfHost.Stage1
open ImportsGuest.Trie (Dict Parent first Chain allocate)

structure Walk (d e : Dict) (s t : St) (key : Cells) (n : Nat) : Prop where
  heap : Heap e (t.regs R.heap) t.mem
  growth : Growth d e s.mem t.mem
  bound : t.regs R.heap ≤ s.regs R.heap + 6*n
  hit : d key ≠ 0 → t.mem = s.mem ∧ t.regs R.heap = s.regs R.heap
  p : t.regs R.p = s.regs R.p + n
  regs : ∀ r, r ≠ R.p → r ≠ R.ch → r ≠ R.node → r ≠ R.link → r ≠ R.heap →
    t.regs r = s.regs r
  present : e key ≠ 0
  node : t.regs R.node = e key
  link : t.regs R.link = e key + 2

private def look (s : St) (i q : Nat) := setReg (setReg s R.link i) R.node q

private theorem load (s : St) :
    Run B.lookup s B.sibling (look s (s.regs R.link) (s.mem (s.regs R.link))) := by
  have id : setReg s R.link (s.regs R.link) = s := by
    refine NamedScalar.State.ext ?_ rfl
    funext k
    by_cases eq : k = R.link
    · subst k; rfl
    · exact ite_eq_right eq
  rw [look,id]
  exact .assign (.label .refl)

private theorem skip (s : St) (i q : Nat) (nz : q ≠ 0) (ne : s.mem q ≠ s.regs R.ch) :
    Run B.sibling (look s i q) B.sibling (look s (q+1) (s.mem (q+1))) := by
  have reset : look (look s i q) (q+1) (s.mem (q+1)) = look s (q+1) (s.mem (q+1)) := by
    refine NamedScalar.State.ext ?_ rfl
    funext k
    by_cases a : k = R.node <;> by_cases b : k = R.link <;> simp [look,setReg,a,b]
  refine .no (decide_eq_false nz) (.no (decide_eq_false ne) ?_)
  refine .assign (.assign (.jump (l := .sibling) ?_))
  change Run B.sibling (look (look s i q) (q+1) (s.mem (q+1))) _ _
  rw [reset]
  exact .refl

variable {d e : Dict} {s t : St} {x cs : Cells} {i last c : Nat}

private theorem siblings (xs : Chain d s.mem x last i cs) :
    (d (x ++ [s.regs R.ch]) ≠ 0 ∧ ∃ j, Run B.sibling (look s i (s.mem i))
      B.child (look s j (d (x ++ [s.regs R.ch])))) ∨
    (s.regs R.ch ∉ cs ∧ Run B.sibling (look s i (s.mem i)) B.allocate (look s last 0)) := by
  induction xs with
  | nil zero =>
    rw [zero]
    exact .inr ⟨List.not_mem_nil,.yes (l := .allocate) rfl .refl⟩
  | @cons k b bs ptr nz char _ ih =>
    rw [ptr]
    by_cases eq : b = s.regs R.ch
    · subst b
      exact .inl ⟨nz,k,.no (decide_eq_false nz) (.yes (decide_eq_true char) .refl)⟩
    have step := skip s k _ nz (fun same => eq (char.symm.trans same))
    rcases ih with ⟨live,j,hit⟩ | ⟨absent,miss⟩
    · exact .inl ⟨live,j,step.trans hit⟩
    · exact .inr ⟨fun mem => absent ((List.mem_cons.mp mem).resolve_left (Ne.symm eq)),
        step.trans miss⟩

private def fresh (s : St) (i : Nat) : St :=
  let u := setReg (look s i 0) R.node (s.regs R.heap)
  {setReg u R.heap (s.regs R.heap + 6) with
    mem := allocate s.mem i (s.regs R.heap) (s.regs R.ch)}

private theorem fill (s : St) (i : Nat) : Run B.allocate (look s i 0) B.child (fresh s i) :=
  .assign (.assign (.store (.store (.store (.store (.store (.store (.label .refl))))))))

private def down (s : St) := setReg (setReg s R.link (s.regs R.node + 2)) R.p (s.regs R.p + 1)

private theorem child (s : St) : Run B.child s B.identifier (down s) :=
  .assign (.assign (.jump .refl))

private theorem lookup (heap : Heap d (s.regs R.heap) s.mem) (live : Parent d x)
    (link : s.regs R.link = first d x)
    (room : d (x ++ [s.regs R.ch]) ≠ 0 ∨ s.regs R.heap + 6 ≤ 8500000) :
    ∃ e t, Run B.lookup s B.identifier t ∧ Walk d e s t (x ++ [s.regs R.ch]) 1 := by
  obtain ⟨q,bs,kids⟩ := heap.links x live
  have start := load s
  rw [link] at start
  rcases siblings kids.chain with ⟨nz,j,hit⟩ | ⟨absent,miss⟩
  · refine ⟨d,_,start.trans (hit.trans (child _)),heap,.refl _ _,Nat.le_add_right _ _,
      fun _ => ⟨rfl,rfl⟩,rfl,?_,nz,rfl,rfl⟩
    intro r p _ node link _
    simp only [down,look,setReg,ite_eq_right p,ite_eq_right link,ite_eq_right node]
  · have zero : d (x ++ [s.regs R.ch]) = 0 :=
      Decidable.byContradiction fun nz => absent (kids.complete _ nz)
    obtain ⟨e,next,grow,added⟩ := heap.allocate live kids zero (room.resolve_left (fun ne => ne zero))
    have nz : e (x ++ [s.regs R.ch]) ≠ 0 := by rw [added]; have := heap.floor; omega
    refine ⟨e,_,start.trans (miss.trans ((fill s q).trans (child _))),next,grow,Nat.le_refl _,
      fun ne => (ne zero).elim,rfl,?_,nz,added.symm,congrArg (· + 2) added.symm⟩
    intro r p _ node link h
    simp only [down,fresh,look,setReg,ite_eq_right p,ite_eq_right link,ite_eq_right node,ite_eq_right h]

private theorem accept (stop : s.regs R.p < s.regs R.stop) (read : s.mem (s.regs R.p) = c)
    (ok : identChar c = true) : Run B.identifier s B.lookup (setReg s R.ch c) := by
  subst c
  have valid := of_decide_eq_true ok
  let ch := s.mem (s.regs R.p)
  refine .no (decide_eq_false (Nat.ne_of_lt stop)) (.assign ?_)
  by_cases us : ch = 95
  · exact .yes (decide_eq_true us) .refl
  refine .no (decide_eq_false us) (.no (decide_eq_false (show ¬ ch < 48 by omega)) ?_)
  by_cases digit : ch ≤ 57
  · exact .yes (decide_eq_true digit) .refl
  refine .no (decide_eq_false digit) (.no (decide_eq_false (show ¬ ch < 65 by omega)) ?_)
  by_cases upper : ch ≤ 90
  · exact .yes (decide_eq_true upper) .refl
  exact .no (decide_eq_false upper) (.no (decide_eq_false (show ¬ ch < 97 by omega))
    (.no (decide_eq_false (show ¬ ch > 122 by omega)) (.label .refl)))

private theorem one (heap : Heap d (s.regs R.heap) s.mem) (live : Parent d x)
    (link : s.regs R.link = first d x) (room : d (x ++ [c]) ≠ 0 ∨ s.regs R.heap + 6 ≤ 8500000)
    (stop : s.regs R.p < s.regs R.stop) (read : s.mem (s.regs R.p) = c) (ok : identChar c = true) :
    ∃ e t, Run B.identifier s B.identifier t ∧ Walk d e s t (x ++ [c]) 1 := by
  obtain ⟨e,t,path,w⟩ := lookup (s := setReg s R.ch c) heap live link room
  refine ⟨e,t,(accept stop read ok).trans path,w.heap,w.growth,w.bound,w.hit,w.p,?_,
    w.present,w.node,w.link⟩
  exact fun r p ch node link h => (w.regs r p ch node link h).trans (ite_eq_right ch)

/-- Each iteration is justified by the next actual identifier byte. For
an existing key, prefix closure rules out the allocation edge throughout. -/
theorem letters (heap : Heap d (s.regs R.heap) s.mem) (live : Parent d x)
    (link : s.regs R.link = first d x) (lo : 8500000 ≤ s.regs R.p)
    (room : d (x ++ c :: cs) ≠ 0 ∨ s.regs R.heap + 6*(c :: cs).length ≤ 8500000)
    (stop : s.regs R.p + (c :: cs).length ≤ s.regs R.stop)
    (data : At s.mem (s.regs R.p) (c :: cs)) (ok : (c :: cs).all identChar = true) :
    ∃ e t, Run B.identifier s B.identifier t ∧ Walk d e s t (x ++ c :: cs) (c :: cs).length := by
  induction cs generalizing c s d x with
  | nil =>
    rw [List.length_singleton] at stop
    exact one heap live link room (by omega) (At_cons.mp data).1 (Bool.and_eq_true_iff.mp ok).1
  | cons b bs ih =>
    rw [List.length_cons] at stop room
    obtain ⟨read,rest⟩ := At_cons.mp data
    obtain ⟨good,more⟩ := Bool.and_eq_true_iff.mp ok
    have allowed : d (x ++ [c]) ≠ 0 ∨ s.regs R.heap + 6 ≤ 8500000 :=
      room.imp heap.prefix (fun _ => by omega)
    obtain ⟨e,t,step,a⟩ := one heap live link allowed (by omega) read good
    have p := a.p
    have bound := a.bound
    have next : t.regs R.link = first e (x ++ [c]) := by
      rw [first,ite_eq_right (by simp)]; exact a.link
    have enough : e ((x ++ [c]) ++ b :: bs) ≠ 0 ∨ t.regs R.heap + 6*(b :: bs).length ≤ 8500000 := by
      rw [List.append_assoc,List.singleton_append]
      exact room.imp (fun nz => by rwa [a.growth.keep _ nz]) (fun _ => by omega)
    have input : At t.mem (t.regs R.p) (b :: bs) := by
      rw [p]
      exact At_frame rest fun i l _ => a.growth.frame i (by omega) (.inr (by omega))
    have endpos : t.regs R.stop = s.regs R.stop := a.regs _ (by decide) (by decide)
      (by decide) (by decide) (by decide)
    obtain ⟨f,u,path,z⟩ := ih a.heap (.inr a.present) next (by omega) enough (by omega) input more
    rw [List.append_assoc,List.singleton_append] at z
    refine ⟨f,u,step.trans path,z.heap,a.growth.trans z.growth,?_,?_,?_,?_,z.present,z.node,z.link⟩
    · rw [List.length_cons]; have := z.bound; omega
    · intro nz
      obtain ⟨m,h⟩ := a.hit (heap.prefix nz)
      obtain ⟨n,j⟩ := z.hit (by rwa [a.growth.keep _ nz])
      exact ⟨n.trans m,j.trans h⟩
    · rw [List.length_cons,z.p]; omega
    · exact fun r p ch node link h => (z.regs r p ch node link h).trans (a.regs r p ch node link h)

end FormLang.Stage2.ModuleGuest.Trie
