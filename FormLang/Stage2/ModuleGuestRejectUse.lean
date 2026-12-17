import FormLang.Stage2.ModuleGuestRejectHeader
import FormLang.Stage2.ModuleGuestLogicPrefix

/-! The current theorem's name has been reserved but its target has not
been published. Thus a first `use` in a stand-alone theorem fails, even
when it names the theorem itself or an interned proper prefix. -/
namespace FormLang.Stage2.ModuleGuest.Reject
open ProofJobs ProofSource SelfHost SelfHost.Stage1
open ImportsGuest.Trie (field)
open Expansion (Slice join use_command begin_use)

variable {s t : St} {p : Logic} {d : Decl} {xs key name dep rest : Cells} {node : Nat}
  {prior : List Decl}

/-- The +4 field is read only after the actual `;` test. On a miss the
usual trie growth may allocate nodes, but cannot invent an earlier fact. -/
theorem unknown (marked : Trie.Marked prior name node s) (arg : s.regs R.arg = 1)
    (src : Slice s R.p xs) (read : readName xs 59 = some (dep,rest))
    (none : ∀ g, ¬Earlier prior dep g) (room : nameSize prior + name.length + dep.length ≤ 786432) :
    ∃ t, Run B.name_space s B.bad_use t ∧
      ∀ i, i ≠ 5000 → (i < 3700000 ∨ 8500000 ≤ i) → t.mem i = s.mem i := by
  obtain ⟨dict,table,_⟩ := marked
  have used := table.budget
  rw [List.map_cons,List.sum_cons,List.map_map] at used
  change s.regs R.heap ≤ 3700000 + 6 * (name.length + nameSize prior) at used
  obtain ⟨next,u,found⟩ := Trie.scan table.heap (.inr (by omega)) (.inr rfl) read
    src.lo src.stop src.data
  have missing : field next u.mem 4 dep = 0 := by
    rw [found.growth.starts]
    by_cases empty : field dict s.mem 4 dep = 0
    · exact empty
    obtain ⟨g,old⟩ := table.facts.sound _ empty
    exact False.elim (none g old)
  rw [field.eq found.present,←found.node] at missing
  have mode : u.regs R.arg = 1 := (found.regs _ (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)).trans arg
  have bad : Run B.punctuation u B.bad_use (setReg u R.start (u.mem (u.regs R.node + 4))) :=
    .yes (decide_eq_true (show u.regs R.arg ≠ 0 by omega))
      (.no (decide_eq_false (not_not_intro found.char)) (.assign (.yes (decide_eq_true missing) .refl)))
  exact ⟨_,found.run.trans bad,found.growth.frame⟩

private theorem first_use {parts : List Cells} (cmd : Uses parts p.uses p.tactics)
    (ne : p.uses ≠ []) : ∃ c cs dep rest, strip (join parts) = 117 :: 115 :: 101 :: c :: cs ∧
      c ≤ 32 ∧ readName (c :: cs) 59 = some (dep,rest) := by
  generalize p.uses = ns at cmd ne
  generalize p.tactics = tactics at cmd
  cases cmd with
  | done => contradiction
  | @next part parts dep ns _ key len read tail =>
    obtain ⟨c,cs,eq,small,parsed⟩ := use_command key len read (parts := parts) (by cases tail <;> simp)
    exact ⟨c,cs,dep,join parts,eq,small,parsed⟩

private theorem unbound (marked : Trie.Marked [] name node s) (len : name.length ≤ 131072)
    (src : LogicSlice p s) (ne : p.uses ≠ []) (hi : s.regs R.stop ≤ 8631073) :
    ∃ t, Run B.uses_start s B.bad_use t ∧
      ∀ i, i ≠ 5000 → i ≠ 5005 → (i < 3700000 ∨ 8500000 ≤ i) → t.mem i = s.mem i := by
  obtain ⟨args,data,stop,cmd⟩ := src.script
  let a := setReg (setReg s R.uses 0) R.cut (s.regs R.split - s.regs R.target)
  let u := setReg (store a 5005 (s.regs R.out)) R.p (s.regs R.proof)
  have path : Run B.uses_start s B.proof_space u := .assign (.assign (.store (.assign (.label .refl))))
  have wrote : Wrote s u 5005 [s.regs R.out] := Wrote.one rfl
  have bound : 8500000 ≤ s.regs R.proof := by have := src.lo; have := src.split; have := src.hi; omega
  have raw : Slice u R.p (join (args.splitOn 59)) := by
    rw [join,List.intercalate_splitOn]
    exact ⟨wrote.keep (b := s.regs R.proof) data (.inr (by simp; omega)),bound,stop⟩
  obtain ⟨c,cs,dep,rest,eq,small,read⟩ := first_use cmd ne
  obtain ⟨v,start⟩ := begin_use raw eq small
  have active := marked.frame ((wrote.table rfl (by decide) (by simp)).trans
    (.of_eq start.mem start.fixed.heap))
  have room : nameSize [] + name.length + dep.length ≤ 786432 := by
    obtain ⟨_,_,lead,gap,eq⟩ := name_span read
    have size := congrArg List.length eq
    simp only [List.length_append,List.length_cons] at size
    have pos := start.slice.lo
    have lim := start.slice.stop
    rw [start.fixed.stop] at lim
    change v.regs R.p + (c :: cs).length = s.regs R.stop at lim
    rw [List.length_cons] at lim
    change 0 + name.length + dep.length ≤ 786432; omega
  obtain ⟨t,run,frame⟩ := unknown active start.arg start.slice read
    (by rintro _ ⟨_,_,mem,_⟩; contradiction) room
  refine ⟨t,path.trans (start.run.trans run),?_⟩
  intro i no ctrl off
  rw [frame i no off,start.mem,wrote.frame i (by rw [List.length_singleton]; omega)]

/-- No prior declaration exists in either section. This includes a
self-reference and a reference to any as-yet unallocated name. -/
theorem bad_use (input : Input [] d.line s) (span : spanOK true [] d.line = true)
    (nl : 10 ∉ d.line) (parsed : read d.line = some d) (rule : d.rule = .logic p)
    (dep : p.uses ≠ []) : ∃ t, Diagnostic 4 1 s t := by
  have ok := clean (Bool.and_eq_true_iff.mp span).2 nl
  obtain ⟨t,init,addr,data⟩ := locals input span ok (read_exact parsed).1
  have len := name_shorter parsed
  have size : d.line.length ≤ 131072 :=
    (of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp span).1).1).2
  have op : Opening [] d := ⟨parsed,ok,by simp,by change 0 + d.name.length ≤ 786432; omega⟩
  have loc : LineAt d t := ⟨by rw [init.phase]; decide,by omega,by omega,0,.inr rfl,by rwa [addr]⟩
  obtain ⟨u,head⟩ := route Root.api Rules.api op loc (trie := Trie.api) init.stage.live
  obtain ⟨tag,source⟩ := head.logic p rule
  have pos : u.regs R.out = 1048578 := head.reg.out.trans init.stage.stream.out
  have mode : u.regs R.mode ≠ 1 := by rw [head.reg.mode,init.phase]; decide
  obtain ⟨v,job,a,_⟩ := DirectJob.header head.reg.data mode (by omega) (by omega) tag
  rw [ite_eq_left (by rfl : (4 : Nat) = 4)] at job
  have endPtr := a.out
  simp only [heading,List.length_append,List.length_cons,List.length_nil] at endPtr
  have hi : v.regs R.out ≤ 2097152 := by omega
  have active : Trie.Marked [] d.name (u.regs R.name) v :=
    Trie.api.marked_frame head.reg.marked (a.table (by omega) hi)
  have bound : v.regs R.stop ≤ 8631073 := by
    rw [a.regs R.stop (by decide) (by decide),head.reg.data.stop,head.reg.line,addr]; omega
  obtain ⟨z,bad,frame⟩ := unbound active (by omega) (a.logic source hi) dep bound
  have openRow := head.run
  rw [rule,ite_eq_right (by intro eq; contradiction)] at openRow
  have path := init.run.trans (openRow.trans (job.trans bad))
  have preserved (i : Nat) (apart : Apart i) (range : i < 1048576 ∨ 8500000 ≤ i) :
      z.mem i = t.mem i := by
    unfold Apart at apart
    rw [frame i apart.1 (by omega) apart.2.2.2,a.frame (i := i) (by omega)]
    exact head.reg.frame i apart
  refine reject .use path ?_ ?_ ?_
  · rw [frame 524285 (by decide) (by decide) (by decide),a.frame (i := 524285) (by omega),
      head.reg.count,init.stage.count]; rfl
  · exact (preserved _ (by unfold Apart; decide) (.inl (by decide))).trans init.size
  · intro i away
    exact (preserved _ (by unfold Untouched at away; unfold Apart; omega) away.2.2).trans
      (init.frame _ away)

end FormLang.Stage2.ModuleGuest.Reject
