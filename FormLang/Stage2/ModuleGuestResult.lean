import FormLang.Stage2.ModuleGuestGather
import FormLang.Stage2.ModuleGuestFinish

/-! Final publication in the guest address space. The frame excludes only
the eight control slots, three header slots, *used* portions of the three
output buffers, and the trie workspace. The selector, source and memory
beyond both NULs are preserved. -/
namespace FormLang.Stage2.ModuleGuest
open ProofJobs ProofSource SelfHost SelfHost.Stage1
open ProofDriver (wire)

structure Outside (p : Plan) (i : Nat) : Prop where
  control : i < 5000 ∨ 5007 < i
  header : i < 524285 ∨ 524287 < i
  output : i < 1048576 ∨ 1048576 + p.emit.bytes.length ≤ i
  names : i < 2100000 ∨ 2100000 + (namesText (terms p.assigned)).length ≤ i
  text : i < 2900000 ∨ 2900000 + (lines (terms p.assigned)).length ≤ i
  heap : i < 3700000 ∨ 8500000 ≤ i

structure Result (p : Plan) (s t : St) : Prop where
  status : t.mem 524286 = 0
  size : t.mem 524287 = p.emit.bytes.length
  count : t.mem 524285 = p.n
  bytes : At t.mem 1048576 p.emit.bytes
  out : t.regs R.out = 1048576 + p.emit.bytes.length
  fit : p.emit.bytes.length ≤ 1048576
  scratch : Joined (terms p.assigned) t
  cap : Capacity p.source p.assigned
  frame : ∀ a, Outside p a → t.mem a = s.mem a

variable {p : Plan} {s t u : St} {imp root : Cells} {trie : TrieAPI}

theorem Result.selector (done : Result p s t) : t.mem 524284 = s.mem 524284 :=
  done.frame _ ⟨.inr (by decide),.inl (by decide),.inl (by decide),.inl (by decide),
    .inl (by decide),.inl (by decide)⟩

theorem Result.high (done : Result p s t) {a : Nat} (big : 8500000 ≤ a) : t.mem a = s.mem a := by
  have := done.fit; have := done.cap.names; have := done.cap.terms
  exact done.frame _ ⟨.inr (by omega),.inr (by omega),.inr (by omega),.inr (by omega),
    .inr (by omega),.inr big⟩

theorem Result.input (done : Result p s t) (input : Input imp root s) : Input imp root t :=
  ⟨done.selector.trans input.large,At_frame input.data (fun _ lo _ => done.high lo)⟩

private theorem publication_frame (g : Gathered trie p s t)
    (out : Output t u (wire (group (terms p.assigned))))
    (endPtr : u.regs R.out = 1048576 + p.emit.bytes.length) (i : Nat) (away : Outside p i) :
    (Finish.write u).mem i = s.mem i := by
  obtain ⟨ctrl,header,raw,ns,ts,heap⟩ := away
  have lo := g.stage.ranges.1.1
  have advance := out.row.out
  rw [Finish.frame _ _ (by omega) (by omega),out.frame (i := i) (by omega)]
  rw [←g.stage.joined.namesPtr] at ns
  rw [←g.stage.joined.termsPtr] at ts
  exact g.frame _ ctrl header (by omega) ns ts heap

private theorem final_stream (g : Gathered trie p s t)
    (out : Output t u (wire (group (terms p.assigned)))) : Stream p.emit.bytes u := by
  rw [published]
  exact g.stage.stream.snoc out.wrote.data out.out (fun _ _ hi => out.frame (.inl hi))

private theorem final_count (ok : Planned true imp root p) (g : Gathered trie p s t)
    (out : Output t u (wire (group (terms p.assigned)))) : (Finish.write u).mem 524285 = p.n := by
  have lo := g.stage.ranges.1.1
  have len : p.assigned.length = p.n := by
    have eq := congrArg List.length ok.scope.cover
    rw [List.length_map] at eq; exact eq
  rw [Finish.frame _ _ (by decide) (by decide),out.frame (i := 524285) (by omega),g.stage.count,len]

private theorem final_scratch (g : Gathered trie p s t)
    (out : Output t u (wire (group (terms p.assigned)))) (hi : u.regs R.out ≤ 2097152) :
    Joined (terms p.assigned) (Finish.write u) := by
  refine g.stage.joined.move (out.regs _ (by decide) (by decide))
    (out.regs _ (by decide) (by decide)) ?_
  exact fun i l _ => (Finish.frame _ _ (by omega) (by omega)).trans (out.frame (by omega))

private theorem size_cell (u : St) (v : Nat) : (store u 524287 v).mem 524287 = v := rfl

private theorem final_size (text : Stream p.emit.bytes u) :
    (Finish.write u).mem 524287 = p.emit.bytes.length := by
  rw [Finish.write,size_cell,text.out,Nat.add_sub_cancel_left]

private theorem publication (ok : Planned true imp root p) (g : Gathered trie p s t)
    (out : Output t u (wire (group (terms p.assigned)))) (fit : p.emit.bytes.length ≤ 1048576) :
    Result p s (Finish.write u) := by
  have text := final_stream g out
  have hi : u.regs R.out ≤ 2097152 := by rw [text.out]; omega
  have data : At (Finish.write u).mem 1048576 p.emit.bytes :=
    At_frame text.data fun i low _ => Finish.frame _ _ (by omega) (by omega)
  exact ⟨rfl,final_size text,final_count ok g out,data,text.out,fit,final_scratch g out hi,
    g.stage.cap,publication_frame g out text.out⟩

theorem Gathered.publish (g : Gathered trie p s t) (ok : Planned true imp root p) :
    ∃ u, Run B.entry s B.halt u ∧ Result p s u := by
  have valid := ok.valid
  simp only [Module.valid,Bool.and_eq_true,decide_eq_true_eq] at valid
  have fit := valid.1.1.1.2.2.1
  have cap : t.regs R.out + (wire (group (terms p.assigned))).length ≤ 2097152 := by
    rw [published,List.length_append] at fit
    rw [g.stage.stream.out]; omega
  obtain ⟨u,path,out⟩ := Finish.run g.stage.joined g.stage.ranges.1.1 cap
  exact ⟨_,g.run.trans (path.trans (Finish.publish _)),publication ok g out fit⟩

theorem split_path (r : RootAPI) (rules : RuleAPI) (api : LogicAPI trie)
    (ok : Planned true imp root p) (input : Input imp root s) :
    ∃ t, Run B.entry s B.halt t ∧ Result p s t := by
  obtain ⟨_,all⟩ := gather r rules api ok input
  exact all.publish ok

end FormLang.Stage2.ModuleGuest
