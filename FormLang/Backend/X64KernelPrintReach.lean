import FormLang.Backend.X64KernelPrintFlow

/-!
# Certify both directions of the caller inventory

The search proposes a finite set of tagged states. Acceptance separately
checks the entry, closure under each actual instruction, definite assignment
of every local read, and a source row for every print call. The soundness
argument applies to arbitrarily long prefixes, not just the search budget.
Conversely, no row can be justified by adding an unreachable state to the
set: the generator only visits states reachable in the effect projection.
-/
namespace FormLang.Backend.KernelPrint.Caller

structure Node where
  pc : Nat
  marks : Marks
  deriving DecidableEq, Repr

def Body.seed (b : Body) : Node := ⟨b.entry,.start⟩

def Node.after (n : Node) (i : Insn) (q : Nat) : Node :=
  ⟨q,n.marks.step n.pc i.act⟩

def children (image : ByteArray) (n : Node) : List Node :=
  match decode image n.pc with
  | none => []
  | some i => (i.edges n.pc).map (n.after i)

/-- Exhaustion never returns a partial result. -/
def walk (image : ByteArray) : Nat → List Node → List Node → Option (List Node)
  | _, [], seen => some seen
  | 0, _::_, _ => none
  | fuel+1, n::todo, seen =>
    if seen.contains n then walk image fuel todo seen
    else walk image fuel (children image n ++ todo) (n::seen)

def Body.explore (b : Body) (image : ByteArray) : Option (List Node) :=
  walk image 8192 [b.seed] []

def chainFor (r : Site.Row) (k : Nat) : Trace :=
  [(r.usePC,.load .di k), (r.definePC+7,.save .ax k), (r.definePC,.lea r.ptr)]

def carries (n : Node) (b : Body) (r : Site.Row) : Bool :=
  n.pc == r.usePC+4 && (List.range (b.depth+1)).any fun k =>
    decide (Slot b k) && n.marks.di == some ⟨r.ptr,chainFor r k⟩

def prints (image : ByteArray) (n : Node) : Bool :=
  decode image n.pc == some ⟨5,.call puts⟩

def agrees (b : Body) (rows : List Site.Row) (n : Node) (i : Insn) : Bool :=
  match i.act with
  | .load _ k => (n.marks.slots.lookup k).isSome
  | .call dest => if dest = puts then i.width == 5 && rows.any (carries n b) else true
  | _ => true

def closed (image : ByteArray) (b : Body) (rows : List Site.Row) (ns : List Node) : Bool :=
  ns.contains b.seed && ns.all fun n => (decode image n.pc).any fun i =>
    agrees b rows n i && (i.edges n.pc).all fun q => ns.contains (n.after i q)

/-- Only the result of a complete disassembly and search can be used.
The same table is reused in both directions of the coverage test. -/
def Body.table (b : Body) (image : ByteArray) (rows : List Site.Row) : Option (List Node) :=
  ((b.scan image).filter (b.cfg image)).bind fun _ =>
    (b.explore image).filter (closed image b rows)

def check (image : ByteArray) (rows : List Site.Row) : Bool :=
  let tables := bodies.map fun b => (b, b.table image rows)
  tables.all (·.2.isSome) && rows.all fun r =>
    Site.accepts image r && tables.any fun t => t.2.any fun ns =>
      ns.any fun n => prints image n && carries n t.1 r

variable {image : ByteArray} {b : Body} {rows : List Site.Row} {ns : List Node}
  {pc sp : Nat} {s : Live} {h : Trace} {i : Insn} {r : Site.Row} {n : Node}

structure Verified (image : ByteArray) (b : Body) (rows : List Site.Row) (ns : List Node) : Prop where
  graph : ∃ pcs, Graph image b pcs
  explored : b.explore image = some ns
  complete : closed image b rows ns = true

theorem verified (ok : b.table image rows = some ns) : Verified image b rows ns := by
  simp only [Body.table, Option.bind_eq_some_iff, Option.filter_eq_some_iff] at ok
  obtain ⟨pcs,⟨scanned,cfg⟩,done,good⟩ := ok
  exact ⟨⟨pcs,scanned,cfg⟩,done,good⟩

theorem verified_body (ok : check image rows = true) (body : b ∈ bodies) :
    ∃ ns, Verified image b rows ns := by
  simp only [check,Bool.and_eq_true,List.all_map,List.all_eq_true,Function.comp_apply] at ok
  have here := ok.1 b body
  rw [Option.isSome_iff_exists] at here
  obtain ⟨nodes,cert⟩ := here
  exact ⟨nodes,verified cert⟩

theorem checked_row (ok : check image rows = true) (row : r ∈ rows) :
    Site.accepts image r = true ∧ ∃ b ∈ bodies, ∃ ns, Verified image b rows ns ∧
      ∃ n ∈ ns, prints image n = true ∧ carries n b r = true := by
  simp only [check,Bool.and_eq_true,List.all_eq_true,List.any_map,Function.comp_apply,
    List.any_eq_true,Option.any_eq_true] at ok
  obtain ⟨site,body,mem,nodes,cert,hit⟩ := ok.2 r row
  exact ⟨site, body, mem, nodes, verified cert, hit⟩

theorem Verified.advance (verified : Verified image b rows ns) (member : n ∈ ns)
    (fetch : decode image n.pc = some i) :
    agrees b rows n i = true ∧ ∀ q ∈ i.edges n.pc, n.after i q ∈ ns := by
  have good := List.all_eq_true.mp ((Bool.and_eq_true _ _).mp verified.complete).2 n member
  simpa only [fetch, Option.any_some, Bool.and_eq_true, List.all_eq_true,
    List.contains_iff_mem] using good

/-- Sound for every prefix, including the state before a possibly failing load. -/
theorem Verified.simulate (verified : Verified image b rows ns) (top : sp+b.depth ≤ stackTop)
    (reach : Reach image b sp pc s h) : ∃ a, (⟨pc,a⟩ : Node) ∈ ns ∧ Sim h a s := by
  induction reach with
  | first ax di =>
    have start := ((Bool.and_eq_true _ _).mp verified.complete).1
    exact ⟨_,List.contains_iff_mem.mp start,Sim.start ax di⟩
  | next z _ fetch edge ih =>
    obtain ⟨a,inside,sim⟩ := ih
    exact ⟨_,(verified.advance inside fetch).2 _ edge, sim.step _ _ z top⟩

theorem Reach.inside {pcs} (g : Graph image b pcs) (reach : Reach image b sp pc s h) : pc ∈ pcs := by
  induction reach with
  | first => exact g.entry
  | next _ _ fetch edge ih => exact (g.instruction ih fetch).2.2 _ edge

theorem Verified.ready (verified : Verified image b rows ns) (top : sp+b.depth ≤ stackTop)
    (reach : Reach image b sp pc s h) (fetch : decode image pc = some i)
    {dst k} (load : i.act = .load dst k) : Slot b k ∧ ∃ v, s.localWord k = some v := by
  obtain ⟨pcs,g⟩ := verified.graph
  have fits := (g.instruction (reach.inside g) fetch).1
  obtain ⟨a,inSet,sim⟩ := verified.simulate top reach
  have read := (verified.advance inSet fetch).1
  rw [load] at fits
  simp only [agrees,load,Option.isSome_iff_exists] at read
  obtain ⟨tag,atK⟩ := read
  obtain ⟨w,value,_⟩ := sim.slots k tag atK
  exact ⟨of_decide_eq_true fits,_,value⟩

/-- In reverse order: the very same argument slot was reloaded after it
was saved, and the saved value came from this particular LEA. In particular
identical strings at distinct definition PCs are not interchangeable. -/
structure Delivered (b : Body) (pc : Nat) (s : Live) (h : Trace) (r : Site.Row) : Prop where
  call : pc = r.usePC+4
  value : s.di = r.ptr
  origin : ∃ k, Slot b k ∧ (chainFor r k).Sublist h

private theorem delivered {a} (sim : Sim h a s) (pass : carries ⟨pc,a⟩ b r = true) :
    Delivered b pc s h r := by
  simp only [carries,Bool.and_eq_true,beq_iff_eq,List.any_eq_true,decide_eq_true_eq] at pass
  obtain ⟨eq,k,_,slot,tag⟩ := pass
  have origin := sim.di _ tag
  exact ⟨eq,origin.1,k,slot,origin.2⟩

/-- The site, initial value and matching row are all outputs of this theorem.
It has no premise about what the caller placed in DI or preserved between
its definition and use, or about the length or cleanliness of the trace. -/
theorem every_call (ok : check image rows = true) (body : b ∈ bodies)
    (top : sp+b.depth ≤ stackTop) (reach : Reach image b sp pc s h)
    (fetch : decode image pc = some i) (call : i.act = .call puts) :
    i.width = 5 ∧ ∃ r ∈ rows, Site.accepts image r = true ∧ Delivered b pc s h r := by
  obtain ⟨_,cert⟩ := verified_body ok body
  obtain ⟨a,inSet,sim⟩ := cert.simulate top reach
  have valid := (cert.advance inSet fetch).1
  simp only [agrees,call,↓reduceIte,Bool.and_eq_true,beq_iff_eq,List.any_eq_true] at valid
  obtain ⟨width,row,mem,pass⟩ := valid
  exact ⟨width,row,mem,(checked_row ok mem).1,delivered sim pass⟩

/-- The reverse inclusion concerns the branch/ABI overapproximation, not
feasibility of any particular branch on a physical CPU. -/
private def Realized (image : ByteArray) (b : Body) (sp : Nat) (n : Node) : Prop :=
  ∃ s h, Reach image b sp n.pc s h ∧ Sim h n.marks s

private theorem Realized.children {m} (top : sp+b.depth ≤ stackTop)
    (parent : Realized image b sp n) (mem : m ∈ children image n) : Realized image b sp m := by
  obtain ⟨state,h,run,sim⟩ := parent
  unfold Caller.children at mem
  split at mem
  · contradiction
  · rename_i i fetch
    obtain ⟨q,edge,rfl⟩ := List.mem_map.mp mem
    let z : Inputs := ⟨0,0,fun _ => 0⟩
    exact ⟨_,_,run.next z fetch edge,sim.step _ _ z top⟩

private theorem walk_sound (top : sp+b.depth ≤ stackTop) {fuel todo seen}
    (done : walk image fuel todo seen = some ns)
    (queue : ∀ n ∈ todo, Realized image b sp n)
    (past : ∀ n ∈ seen, Realized image b sp n) :
    ∀ n ∈ ns, Realized image b sp n := by
  induction fuel generalizing todo seen with
  | zero =>
    cases todo with
    | nil => cases done; exact past
    | cons => contradiction
  | succ fuel ih =>
    cases todo with
    | nil => cases done; exact past
    | cons n todo =>
      have now := queue n List.mem_cons_self
      have rest : ∀ x ∈ todo, Realized image b sp x := fun x h => queue x (List.mem_cons_of_mem _ h)
      rw [walk] at done
      split at done
      · exact ih done rest past
      · apply ih done
        · intro x mem
          rcases List.mem_append.mp mem with child | old
          · exact now.children top child
          · exact rest _ old
        · intro x mem
          rcases List.mem_cons.mp mem with rfl | old
          · exact now
          · exact past _ old

/-- Every accepted row actually occurs, in addition to covering every call.
Use any sufficiently low SP. The explorer's fuel cannot fake this result. -/
theorem every_row (ok : check image rows = true) (row : r ∈ rows) :
    ∃ b ∈ bodies, ∀ sp, sp+b.depth ≤ stackTop →
      ∃ pc s h, Reach image b sp pc s h ∧ decode image pc = some ⟨5,.call puts⟩ ∧
        Delivered b pc s h r := by
  obtain ⟨_,b,member,ns,cert,n,inside,print,cover⟩ := checked_row ok row
  refine ⟨b,member,?_⟩
  intro sp top
  have start : Realized image b sp b.seed := ⟨_,_,.first 0 0,Sim.start 0 0⟩
  have all := walk_sound top cert.explored (by simpa using start) (by simp)
  obtain ⟨s,h,run,sim⟩ := all n inside
  exact ⟨n.pc,s,h,run,beq_iff_eq.mp print,delivered sim cover⟩

end FormLang.Backend.KernelPrint.Caller
