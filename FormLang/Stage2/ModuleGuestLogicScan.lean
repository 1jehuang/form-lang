import FormLang.Stage2.ModuleGuestLogicPremise

/-! Repeat lookup and premise emission in source order. Each lookup sees
the same marked (not yet published) trie. The induction budgets the rest
of the premises, leaving their syntax out of the raw statement limit. -/
namespace FormLang.Stage2.ModuleGuest.Expansion
open ProofJobs ProofSource SelfHost SelfHost.Stage1

variable {trie : TrieAPI} {prior : List Decl} {n dep g rest xs tactics : Cells} {node : Nat}
  {gs parts ns : List Cells} {s t u : St}

structure Consumed (g rest : Cells) (s t : St) : Prop where
  run : Run B.proof_space s B.proof_space t
  emit : Emit s t (premise g)
  cut : t.regs R.cut = s.regs R.cut + g.length
  uses : t.regs R.uses = s.regs R.uses + 1
  slice : Slice t R.p rest

/-- Neither prefix recognition nor trie lookup changes the counters
checked at `punctuation`. Both branches use the same incoming budget. -/
theorem Ready.lookup_regs (start : Ready s u xs) (hit : Used g rest u t) :
    t.regs R.arg = 1 ∧ t.regs R.cut = s.regs R.cut ∧
    t.regs R.uses = s.regs R.uses ∧ t.regs R.out = s.regs R.out := by
  refine ⟨Eq.trans ?_ start.arg,Eq.trans ?_ start.cut,Eq.trans ?_ start.uses,Eq.trans ?_ start.out⟩
  all_goals exact hit.regs _ (by decide) (by decide) (by decide) (by decide) (by decide)

theorem consume (marked : trie.Marked prior n node s) (start : Ready s u xs)
    (earlier : Earlier prior dep g) (parsed : readName xs 59 = some (dep,rest))
    (limit : s.regs R.stop ≤ 9286433) (size : s.regs R.cut + g.length ≤ 131072)
    (count : s.regs R.uses + 1 < 8192) (lo : 1048576 ≤ s.regs R.out)
    (room : s.regs R.out + g.length + 6 ≤ 2097152) : ∃ t, Consumed g rest s t := by
  have mark := trie.marked_frame marked (.of_eq start.mem start.fixed.heap)
  obtain ⟨v,hit⟩ := trie.use mark earlier parsed start.slice.lo start.slice.stop
    (by rwa [start.fixed.stop]) start.slice.data
  have fixed : Fixed u v := by
    constructor <;> exact hit.regs _ (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨arg,cut,uses,out⟩ := start.lookup_regs hit
  have before : Emit s v [] :=
    ⟨start.fixed.trans fixed,Wrote.nil (hit.mem.trans start.mem),out⟩
  obtain ⟨t,p⟩ := print_premise hit arg (by rwa [cut]) (by rwa [uses]) (by rwa [out]) (by rwa [out])
  have hi : t.regs R.out ≤ 2097152 := by rw [p.emit.out,out,premise_length]; omega
  have pos := Nat.le.step (Nat.le_trans start.slice.lo hit.pos)
  refine ⟨t,start.run.trans (hit.run.trans p.run),before.append p.emit,by rw [p.cut,cut],
    by rw [p.uses,uses],?_,by rw [p.p]; exact pos,?_⟩
  · rw [p.p]; exact p.emit.keep hit.tail pos hi
  · rw [p.p,p.emit.fixed.stop,fixed.stop,hit.stop]

structure Scanned (gs : List Cells) (tactics : Cells) (s t : St) : Prop where
  run : Run B.proof_space s B.goal t
  emit : Emit s t (gs.flatMap premise)
  uses : t.regs R.uses = s.regs R.uses + gs.length
  slice : Slice t R.proof tactics
  nonempty : tactics ≠ []

theorem Scanned.cons (done : Scanned gs tactics u t) (one : Consumed g rest s u) :
    Scanned (g :: gs) tactics s t := by
  refine ⟨one.run.trans done.run,?_,?_,done.slice,done.nonempty⟩
  · rw [List.flatMap_cons]; exact one.emit.append done.emit
  · rw [done.uses,one.uses,List.length_cons]; omega

theorem scan (marked : trie.Marked prior n node s) (cmd : Uses parts ns tactics)
    (deps : Dependencies prior ns gs) (src : Slice s R.p (join parts))
    (limit : s.regs R.stop ≤ 9286433) (size : s.regs R.cut + (gs.map List.length).sum ≤ 131072)
    (count : s.regs R.uses + gs.length < 8192) (lo : 1048576 ≤ s.regs R.out)
    (room : s.regs R.out + (gs.flatMap premise).length ≤ 2097152) :
    ∃ t, Scanned gs tactics s t := by
  induction cmd generalizing s gs with
  | done ne notUse =>
    cases deps
    obtain ⟨eq,nonempty,miss⟩ := last_command ne notUse
    obtain ⟨t,path,emit,uses,slice⟩ := end_uses src eq nonempty miss
    exact ⟨t,path,emit,uses,slice,nonempty⟩
  | @next part parts dep ns tactics key len parsed tail ih =>
    cases deps with
    | @cons _ _ g gs earlier more =>
      have ne : parts ≠ [] := by cases tail <;> simp
      obtain ⟨c,cs,eq,small,name⟩ := use_command key len parsed ne
      obtain ⟨u,start⟩ := begin_use src eq small
      rw [List.map_cons,List.sum_cons] at size
      rw [List.length_cons] at count
      rw [List.flatMap_cons,List.length_append,premise_length] at room
      obtain ⟨v,one⟩ := consume marked start earlier name limit (by omega) (by omega) lo (by omega)
      have out := one.emit.out
      rw [premise_length] at out
      have mark := trie.marked_frame marked (one.emit.table lo (by omega))
      obtain ⟨t,done⟩ := ih mark more one.slice (by rwa [one.emit.fixed.stop])
        (by rw [one.cut]; omega) (by rw [one.uses]; omega) (by omega) (by omega)
      exact ⟨t,done.cons one⟩

end FormLang.Stage2.ModuleGuest.Expansion
