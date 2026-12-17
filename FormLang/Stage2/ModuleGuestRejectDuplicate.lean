import FormLang.Stage2.ModuleGuestRejectHeader
import FormLang.Stage2.ModuleGuestLogic

/-! Duplicate declarations are rejected at the existing node's flag,
before the count is incremented again. The second lookup does not allocate
or change any memory. In particular repeated *names*, not repeated text,
trigger this diagnostic even when the two rules differ. -/
namespace FormLang.Stage2.ModuleGuest.Reject
open ProofJobs ProofSource SelfHost SelfHost.Stage1
open ImportsGuest.Trie (field)

variable {s t u : St} {d e : Decl} {prior : List Decl}

/-- Applicable at any declaration boundary, imported or local. -/
theorem collision (live : Trie.Live prior s) (present : d.name ∈ prior.map Decl.name)
    (parsed : read d.line = some d) (valid : Root.Clean d.line) (loc : LineAt d s) :
    ∃ t, Run B.row s B.duplicate t ∧ t.mem = s.mem := by
  obtain ⟨sep,last,line⟩ := loc.words
  obtain ⟨_,head⟩ := Root.header parsed valid last line loc.mode
  obtain ⟨v,b⟩ := HeaderPath.start head
  obtain ⟨dict,table⟩ := live.frame (t := v) (.of_eq b.mem b.heap)
  obtain ⟨_,_,_,body,name,_⟩ := read_exact parsed
  have data := loc.data
  have eq := line_split d
  rw [←eq] at data
  have raw : At v.mem (v.regs R.p) (d.line.dropWhile (!space ·)) := by
    rw [b.mem,b.p]; exact (At_append.mp data).2
  have len := congrArg List.length eq
  rw [List.length_append] at len
  have used : field dict v.mem 3 d.name ≠ 0 := by rw [table.flags,ite_eq_left present]; decide
  have hit := field.live used
  obtain ⟨next,t,found⟩ := Trie.scan table.heap (.inl hit) (.inl rfl) name
    (by rw [b.p]; have := loc.low; omega) (by rw [b.p,b.stop]; omega) raw
  have flag : field next t.mem 3 d.name ≠ 0 := by rw [found.growth.flags]; exact used
  rw [field.eq found.present,←found.node] at flag
  have arg : t.regs R.arg = 0 := (found.regs _ (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)).trans b.arg
  have fail : Run B.punctuation t B.duplicate (setReg t R.name (t.regs R.node)) :=
    .no (decide_eq_false (not_not_intro arg)) (.no (decide_eq_false (not_not_intro found.char))
      (.assign (.yes (decide_eq_true flag) .refl)))
  exact ⟨_,b.run.trans (found.run.trans fail),(found.hit hit).1.trans b.mem⟩

private theorem first_spec (parsed : read d.line = some d) (ok : Root.Clean d.line)
    (size : d.line.length ≤ 786432) (term : d.rule = .term) : RowSpec blank [] ⟨d,[]⟩ := by
  have small := name_shorter parsed
  have empty : (Bound.mk d []).special = none := by simp [Bound.special,term]
  refine ⟨parsed,ok,by simp [previous],?_,?_,?_,?_,?_⟩
  · change 0 + d.name.length ≤ 786432; omega
  · change Resolved [] d.rule []
    rw [term,Resolved]
  · have group : terms [⟨d,[]⟩] = [d] := by simp [terms,Bound.term,term]
    change Capacity blank [⟨d,[]⟩]
    constructor
    · rw [sent,List.filterMap_cons,empty]
      change 2 ≤ 1048576; decide
    · rw [group]; simpa [namesText] using Nat.le_trans (Nat.le_of_lt small) size
    · rw [group]; simpa [lines] using size
  all_goals intro j h; rw [empty] at h; contradiction

/-- A normalized two-row library with the same name twice. The first
row may be any admissible imported term. Its buffers are filled before the
second row is examined, without publishing the tentative module. -/
theorem duplicate (input : Input (d.line ++ 10 :: e.line) [] s)
    (span : spanOK true (d.line ++ 10 :: e.line) [] = true)
    (nl : 10 ∉ d.line) (nl' : 10 ∉ e.line) (a : read d.line = some d) (b : read e.line = some e)
    (term : importOK d = true) (same : e.name = d.name) : ∃ t, Diagnostic 3 1 s t := by
  obtain ⟨t,init,ptr,data⟩ := imports input span
  simp only [spanOK,budget,ite_true,List.length_append,List.length_cons,List.length_nil,
    List.all_append,List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at span
  obtain ⟨⟨bound,ok,_,ok'⟩,_⟩ := span
  have good : d.rule = .term ∧ 64 ∉ d.line := by simpa [importOK] using term
  have spec := first_spec a (clean ok nl) (by omega) good.1
  rw [List.append_assoc,List.cons_append] at data
  obtain ⟨left,right⟩ := At_append.mp data
  obtain ⟨lf,tail⟩ := At_cons.mp right
  have loc : LineAt d t := ⟨by rw [init.phase]; decide,by omega,by omega,
    10,.inl rfl,by rw [ptr]; exact At_append.mpr ⟨left,At_cons.mpr ⟨lf,At_nil _ _⟩⟩⟩
  obtain ⟨u,done⟩ := process Root.api Rules.api (Expansion.api Trie.api) init.stage spec loc (fun _ => good)
  have stop : u.regs R.stop = 8500000 + d.line.length := done.stop.trans (by rw [ptr])
  have ne : u.mem (u.regs R.stop) ≠ 0 := by
    rw [stop,done.frame.high done.stage (by omega),lf]; decide
  let v := setReg (setReg u R.line (u.regs R.stop)) R.line (u.regs R.stop + 1)
  have step : Run B.next u B.row v := .assign (.no (decide_eq_false ne) (.assign (.jump .refl)))
  have live : Trie.Live [d] v := Trie.api.live_frame done.stage.live (.of_eq rfl rfl)
  have addr : v.regs R.line = 8500000 + d.line.length + 1 := congrArg (· + 1) stop
  have mode : v.regs R.mode = 1 := done.mode.trans init.phase
  have loc' : LineAt e v := by
    refine ⟨by omega,by omega,by omega,0,.inr rfl,?_⟩
    rw [addr]
    exact At_frame tail (fun _ _ _ => done.frame.high done.stage (by omega))
  obtain ⟨z,bad,mem⟩ := collision live (by simp [same]) b (clean ok' nl') loc'
  have path := init.run.trans (done.run.trans (step.trans bad))
  change z.mem = u.mem at mem
  have keep := done.frame.low init.stage (k := 524287) (by decide) (by unfold Apart; decide)
  refine reject .duplicate path ((congrFun mem _).trans done.stage.count)
    ((congrFun mem _).trans (keep.trans init.size)) ?_
  intro k off
  rw [mem,←init.frame k off]
  rcases off.2.2 with low | high
  · exact done.frame.low init.stage low (by unfold Apart; unfold Untouched at off; omega)
  · exact done.frame.high done.stage high

end FormLang.Stage2.ModuleGuest.Reject
