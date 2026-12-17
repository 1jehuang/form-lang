import FormLang.Stage2.ModuleGuestDecideScript
import FormLang.Stage2.ModuleGuestDecideTrie
import FormLang.Stage2.ModuleGuestLogic
import FormLang.Stage2.ModuleGuestRawLogic

/-!
# Rejected module logic arguments

Inspect the unparsed slice in guest order. A successful iteration removes
one `use` and its semicolon, preserving the marked trie and pending status.
A failed iteration reaches halt, even when a later command is malformed.
The final payload checks run only after the entire prefix has succeeded.
-/
namespace FormLang.Stage2.ModuleGuest.Expansion
open ProofJobs ProofSource SelfHost SelfHost.Stage1

variable {prior : List Decl} {n goal args xs dep rest g tail : Cells} {node c : Nat} {s t u : St}

private theorem empty_script (src : Slice s R.p xs) (empty : strip xs = []) :
    Blocked B.proof_space s := by
  induction xs generalizing s with
  | nil =>
    have endPos : s.regs R.p ≥ s.regs R.stop := Nat.le_of_eq src.stop.symm
    exact (Blocked.invalid (s := s)).same (.yes (decide_eq_true endPos) .refl) rfl
  | cons c xs ih =>
    by_cases small : c ≤ 32
    · have stop := src.stop
      rw [List.length_cons] at stop
      obtain ⟨hd,tl⟩ := At_cons.mp src.data
      let u := setReg s R.p (s.regs R.p + 1)
      have live : ¬ s.regs R.p ≥ s.regs R.stop := by omega
      have step : Run B.proof_space s B.proof_space u :=
        .no (decide_eq_false live) (.no (decide_eq_false
          (show ¬ s.mem (s.regs R.p) > 32 by omega)) (.assign (.jump .refl)))
      have next : Slice u R.p xs := ⟨tl,Nat.le.step src.lo,
        by change s.regs R.p + 1 + xs.length = s.regs R.stop; omega⟩
      exact (ih next (by simpa [strip,space,small] using empty)).same step rfl
    simp [strip,space,small] at empty

private theorem before_emit {p q : Cursor} (stop : Blocked q t) (path : Run p s q t)
    (emit : Emit s t xs) (lo : 1048576 ≤ s.regs R.out) : Blocked p s :=
  stop.before path (emit.wrote.frame _ (.inl (by omega))) (emit.wrote.frame _ (.inl (by omega)))

private theorem full_premise (marked : Trie.Marked prior n node s) (start : Ready s u xs)
    (earlier : Earlier prior dep g) (parsed : readName xs 59 = some (dep,rest))
    (lo : 1048576 ≤ s.regs R.out) (bad : ¬ (s.regs R.cut + g.length ≤ 131072 ∧
      s.regs R.out + g.length + 6 ≤ 2097152 ∧ s.regs R.uses + 1 < 8192)) :
    Blocked B.proof_space s := by
  have mark := marked.frame (.of_eq start.mem start.fixed.heap)
  obtain ⟨v,hit⟩ := mark.use earlier parsed start.slice.lo start.slice.stop start.slice.data
  have arg : v.regs R.arg = 1 :=
    (hit.regs _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans start.arg
  have cut : v.regs R.cut = s.regs R.cut :=
    (hit.regs _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans start.cut
  have uses : v.regs R.uses = s.regs R.uses :=
    (hit.regs _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans start.uses
  have out : v.regs R.out = s.regs R.out :=
    (hit.regs _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans start.out
  obtain ⟨t,path,frame⟩ := premise_overflow hit arg (by rwa [out]) (by rwa [cut,out,uses])
  have stop := Blocked.bounds.before path (frame _ (by omega)) (frame _ (by omega))
  exact stop.same (start.run.trans hit.run) (hit.mem.trans start.mem)

/-- The scan accounts for the raw length and premise bytes separately.
The bytes still to be emitted at `goal` have not yet been charged. -/
private def Scannable (prior : List Decl) (xs : Cells) (s : St) : Prop :=
  ∃ deps script gs t, readUses (xs.splitOn 59) = some (deps,script) ∧
    Dependencies prior deps gs ∧ Scanned gs script s t ∧
    s.regs R.cut + (gs.map List.length).sum ≤ 131072 ∧
    t.regs R.uses < 8192 ∧ t.regs R.out ≤ 2097152

private theorem Scannable.cons (ok : Scannable prior rest t) (one : Consumed g rest s t)
    (eq : strip xs = 117 :: 115 :: 101 :: c :: tail) (small : c ≤ 32)
    (parsed : readName (c :: tail) 59 = some (dep,rest)) (earlier : Earlier prior dep g) :
    Scannable prior xs s := by
  obtain ⟨deps,script,gs,v,read,more,scan,size,count,hi⟩ := ok
  refine ⟨dep :: deps,script,g :: gs,v,(readUses_use_iff eq small).mpr ⟨dep,rest,deps,parsed,read,rfl⟩,
    .cons earlier more,scan.cons one,?_,count,hi⟩
  rw [List.map_cons,List.sum_cons,←Nat.add_assoc,←one.cut]
  exact size

private theorem before_name (eq : strip xs = 117 :: 115 :: 101 :: c :: tail) :
    (c :: tail).length < xs.length := by
  have split : xs.takeWhile space ++ strip xs = xs := List.takeWhile_append_dropWhile
  rw [eq] at split
  have len := congrArg List.length split
  simp only [List.length_append,List.length_cons] at len ⊢
  omega

private theorem after_name (parsed : readName xs 59 = some (dep,rest)) : rest.length < xs.length := by
  obtain ⟨lead,gap,span⟩ := (name_span parsed).2.2
  rw [span,List.length_append,List.length_cons]
  omega

private theorem inspect {xs : Cells} {s : St} (marked : Trie.Marked prior n node s) (src : Slice s R.p xs)
    (limit : s.regs R.stop ≤ 9286433) (size : nameSize prior + n.length + xs.length ≤ 786432)
    (short : s.regs R.cut ≤ 131072) (count : s.regs R.uses < 8192)
    (lo : 1048576 ≤ s.regs R.out) (hi : s.regs R.out ≤ 2097152) :
    Scannable prior xs s ∨ Blocked B.proof_space s := by
  by_cases empty : strip xs = []
  · exact .inr (empty_script src empty)
  by_cases miss : ¬ HasUse (strip xs)
  · obtain ⟨t,path,emit,uses,slice⟩ := end_uses src rfl empty miss
    exact .inl ⟨[],strip xs,[],t,readUses_no_use empty miss,.nil,
      ⟨path,emit,uses,slice,empty⟩,short,by rwa [uses],by rw [emit.out]; exact hi⟩
  obtain ⟨c,tail,eq,small⟩ := Classical.not_not.mp miss
  obtain ⟨u,start⟩ := begin_use src eq small
  have shorter := before_name eq
  by_cases found : ∃ dep rest g, readName (c :: tail) 59 = some (dep,rest) ∧ Earlier prior dep g
  · obtain ⟨dep,rest,g,parsed,earlier⟩ := found
    by_cases fits : s.regs R.cut + g.length ≤ 131072 ∧ s.regs R.out + g.length + 6 ≤ 2097152 ∧
        s.regs R.uses + 1 < 8192
    · obtain ⟨v,one⟩ := consume (trie := Trie.api) marked start earlier parsed limit
        fits.1 fits.2.2 lo fits.2.1
      have out := one.emit.out
      rw [premise_length] at out
      have bound : v.regs R.out ≤ 2097152 := by omega
      have less := Nat.lt_trans (after_name parsed) shorter
      have mark := marked.frame (one.emit.table lo bound)
      rcases inspect mark one.slice (by rwa [one.emit.fixed.stop]) (by omega)
        (by rw [one.cut]; exact fits.1) (by rw [one.uses]; exact fits.2.2) (by omega) bound with ok | stop
      · exact .inl (ok.cons one eq small parsed earlier)
      exact .inr (before_emit stop one.run one.emit lo)
    exact .inr (full_premise marked start earlier parsed lo fits)
  have mark := marked.frame (.of_eq start.mem start.fixed.heap)
  have stop := mark.blocked start.arg start.slice.lo start.slice.stop
    (by rwa [start.fixed.stop]) start.slice.data (by omega) found
  exact .inr (stop.same start.run start.mem)
termination_by xs.length

private theorem initial_cut (raw : RawLogic goal args s) :
    (initialized s).regs R.cut = goal.length := by
  change s.regs R.split - s.regs R.target = _
  rw [raw.split]; omega

private theorem final_guards (marked : Trie.Marked prior n (s.regs R.name) s)
    (raw : RawLogic goal args s) (limit : s.regs R.stop ≤ 9286433) (lo : 1048576 ≤ s.regs R.out)
    (ok : Scannable prior args (initialized s)) (bad : ¬ Expandable prior goal args (s.regs R.out)) :
    Blocked B.proof_space (initialized s) := by
  obtain ⟨deps,script,gs,t,read,resolved,scan,size,count,hi⟩ := ok
  let p : Logic := ⟨goal,deps,script⟩
  have src : LogicSlice p s := ⟨raw.goalAt,raw.nonempty,raw.lo,raw.split,raw.hi,
    args,raw.data,raw.stop,uses_iff.mp read⟩
  have reached := at_goal src limit scan hi
  rw [reached.count] at count
  rw [initial_cut raw] at size
  have fit : fits p gs := ⟨count,size⟩
  have node : 3700000 ≤ t.regs R.name := by
    have name : t.regs R.name = s.regs R.name := scan.emit.fixed.name
    obtain ⟨d,b,_,nz,eq⟩ := marked
    rw [name,eq]
    exact (b.heap.bounds _ nz).1
  have saved : t.mem 5005 = s.regs R.out := by
    rw [scan.emit.wrote.frame _ (.inl (show 5005 < s.regs R.out by omega))]
    exact (At_cons.mp (scratch s).data).1
  have out : t.regs R.out = s.regs R.out + (gs.flatMap premise).length := scan.emit.out
  have failed : ¬ (t.regs R.out + (body p gs).length ≤ t.mem 5005 + 262144 ∧
      t.regs R.out + (body p gs).length + 1 ≤ 2097152) := by
    rintro ⟨cap,room⟩
    apply bad
    refine ⟨deps,script,gs,read,resolved,fit,?_⟩
    change (p.payload gs).length ≤ 262144 ∧ s.regs R.out + (p.payload gs).length + 1 ≤ 2097152
    rw [payload_eq,List.length_append]
    constructor <;> omega
  obtain ⟨v,path,frame⟩ := goal_overflow reached node failed
  have stop := Blocked.bounds.before path (frame _ (by decide)) (frame _ (by decide))
  exact before_emit stop scan.run scan.emit lo

/-- The root span bounds the original goal (`short`), even for a script
with no `use` and hence no visit to `resolve`. No parse or lookup success
is assumed. Failure at any guard reaches the actual named halt. -/
theorem blocked (marked : Trie.Marked prior n (s.regs R.name) s) (raw : RawLogic goal args s)
    (limit : s.regs R.stop ≤ 9286433) (size : nameSize prior + n.length + args.length ≤ 786432)
    (short : goal.length ≤ 131072) (lo : 1048576 ≤ s.regs R.out) (hi : s.regs R.out ≤ 2097152)
    (bad : ¬ Expandable prior goal args (s.regs R.out)) : Blocked B.uses_start s := by
  have pos : 8500000 ≤ s.regs R.proof := by
    have a := raw.lo; have b := raw.split; have c := raw.hi; omega
  have src : Slice (initialized s) R.p args :=
    ⟨(scratch s).keep (b := s.regs R.proof) raw.data (.inr (by simp; omega)),pos,raw.stop⟩
  have mark := marked.frame ((scratch s).table rfl (by decide) (by simp))
  refine Blocked.before ?_ (start_run s) ((scratch s).frame _ (.inr (by simp)))
    ((scratch s).frame _ (.inr (by simp)))
  rcases inspect mark src limit size (by rwa [initial_cut raw]) (show 0 < 8192 by decide) lo hi with ok | stop
  · exact final_guards marked raw limit lo ok bad
  exact stop

end FormLang.Stage2.ModuleGuest.Expansion
