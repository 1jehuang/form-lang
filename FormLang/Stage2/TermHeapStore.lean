import FormLang.Stage2.TermHeapRows

/-!
# Interner return paths through `free_start` and `found`

For an allocation we use `TermCompact.install` (the shared `link_node`
code), including initializing the side tables, before loading *both* free
indices from that memory. The final variable-slot store is modeled too.
The heap and slots registers are `addr s.len` and `min s.len 25000`. These
lemmas concern ordinary interning, not the internal op 9 reindex loop.

The hash search is not assumed complete, nor are results assumed unique.
If it reaches `found` it has compared the entire triple, here expressed
as `Row`. If it reaches allocation it may even create a duplicate. These
are proofs about the writes, not a simulation of the fuel meter or a claim
that the binary follows a particular branch.
-/
namespace FormLang.Stage2.TermHeap
open TermMemo TermCompact Isa

variable {s : World} {tr : Triple} {a i n k p lift : Nat}

def put3 (m : Mem) (p : Nat) (tr : Triple) :=
  upd (upd (upd m p tr.tag) (p+1) tr.a) (p+2) tr.b

def bucketOf (tr : Triple) := bucket ⟨tr.tag,tr.a,tr.b,0⟩

def linked (s : World) (tr : Triple) :=
  install (put3 s.mem (addr s.len) tr) s.len (bucketOf tr) (min s.len 25000)

def variableSlot (m : Mem) (slots : Nat) (tr : Triple) (p : Nat) : Mem :=
  if tr.tag ≠ 1 then m else
  if tr.a ≥ slots then m else upd m (75000+tr.a) p

def found (s : World) (tr : Triple) (p : Nat) : World :=
  {s with mem := variableSlot s.mem (min s.len 25000) tr p}

def allocate (s : World) (tr : Triple) : World :=
  let (m,slots) := linked s tr
  let node := addr s.len
  let m := upd m (node+5) (freeWord m tr)
  ⟨s.len+1,variableSlot m slots tr node⟩

/-- Exactly the classes of locations needed by `Other`, independent of
scratch, hash links, old bucket heads and old contents of the next row. -/
private def Protected (n a : Nat) := 1600000 ≤ a ∧ a < 2600000 ∨
  ∃ i, i < n ∧ ∃ d, (d ≤ 2 ∨ d = 5) ∧ a = addr i + d

private theorem Protected.range (h : Protected n a) : 1600000 ≤ a ∧ a < addr n := by
  rcases h with below | ⟨i,hi,d,hd,rfl⟩ <;> unfold addr <;> omega

private theorem Protected.next (h : Protected n a) : Protected (n+1) a := by
  rcases h with below|⟨i,hi,m⟩
  · exact .inl below
  · exact .inr ⟨i,by omega,m⟩

private theorem Protected.other {u : World} (top : k ≤ 2500100) (grow : s.len ≤ u.len)
    (frame : ∀ a, Protected s.len a → u.mem a = s.mem a) : Other k s u := by
  refine ⟨⟨⟨grow,?_⟩,fun _ _ _ => frame _ (.inl (by omega))⟩,
    fun _ _ _ => frame _ (.inl (by omega))⟩
  rintro _ ⟨i,hi,_,rfl⟩ d hd
  exact frame _ (.inr ⟨i,hi,d,hd,rfl⟩)

theorem Admissible.bank (args : Admissible n (.intern tr)) : Bank n (bucketOf tr) := by
  have bound := args.1
  unfold bucketOf bucket
  dsimp only
  split
  · exact .inl (by omega)
  split
  · exact .inr (.inl (by omega))
  obtain ⟨l,r⟩ := args.children (by omega)
  have child {p} (ptr : Ptr n p) : Bank n (if p ≥ 2750000 then p + 4 else p + 14010000 + tr.tag) := by
    obtain ⟨i,hi,_,rfl⟩ := ptr
    refine .inr (.inr ⟨i,hi,?_⟩)
    unfold Heads addr; split <;> omega
  split <;> first | exact child l | exact child r

private theorem variable_frame {m : Mem} {slots : Nat} (tr p) (small : slots ≤ 25000)
    (hi : 1600000 ≤ a) : variableSlot m slots tr p a = m a := by
  unfold variableSlot
  split
  · rfl
  split
  · rfl
  · exact ite_eq_right (by omega)

/-- `World` stores a row count rather than separate heap and slot registers.
Both decode to the actual updated cursors, including at the split point.
The `found` branch leaves the count and both cursors unchanged. -/
theorem allocate_cursors (s tr) : addr (allocate s tr).len = addr s.len + 6 ∧
    (linked s tr).2 = min (allocate s tr).len 25000 := by
  change addr (s.len+1) = _ ∧ _ = min (s.len+1) 25000
  constructor
  · unfold addr; omega
  · unfold linked install addr
    dsimp only
    split <;> simp only <;> omega

theorem slots_bound (s tr) : (linked s tr).2 ≤ 25000 := by
  rw [(allocate_cursors s tr).2]; exact Nat.min_le_right _ _

/-- Writes to a child bucket may alias a row's `+4`, never its payload. -/
private theorem linked_frame (args : Admissible s.len (.intern tr)) (room : s.len < capacity)
    (h : Protected (s.len+1) a) :
    (linked s tr).1 a = put3 s.mem (addr s.len) tr a := by
  have range := h.range
  have apart : a ≠ bucketOf tr := by
    rcases h with small | ⟨i,hi,d,hd,rfl⟩
    · have := args.bank.bounds (Nat.le_of_lt room); omega
    · exact args.bank.separate (by omega) (by omega) |>.symm
  have excluded : a ≠ link s.len ∧ a ≠ addr s.len+4 := by
    rcases h with small | ⟨i,hi,d,hd,rfl⟩ <;> unfold link addr <;> omega
  unfold link at excluded
  unfold capacity at room
  unfold addr at range
  unfold linked install
  dsimp only
  split
  · simp [upd,apart,excluded.1,excluded.2]
  · simp only [upd,ite_eq_right apart,ite_eq_right excluded.1,ite_eq_right excluded.2]
    unfold addr
    grind

private theorem allocated_at (args : Admissible s.len (.intern tr)) (room : s.len < capacity)
    (h : Protected (s.len+1) a) :
    (allocate s tr).mem a = if a = addr s.len+5 then freeWord (linked s tr).1 tr
      else put3 s.mem (addr s.len) tr a := by
  unfold allocate
  dsimp only
  rw [variable_frame _ _ (slots_bound s tr) h.range.1, upd, linked_frame args room h]

private theorem before (args : Admissible s.len (.intern tr)) (room : s.len < capacity)
    (h : Protected s.len a) :
    (linked s tr).1 a = s.mem a ∧ (allocate s tr).mem a = s.mem a := by
  have := h.range
  rw [allocated_at args room h.next, linked_frame args room h.next]
  simp only [put3,upd]; grind

/-- Both non-beta return paths discharge `Run.store`'s frame and triple,
and also preserve row validity for future calls. -/
structure Installed (k : Nat) (s : World) (tr : Triple) (u : World) (p : Nat) : Prop
    extends Other k s u where
  row : Row u tr p
  heap : Heap u

theorem Installed.run {u} (post : Installed k s tr u p) (args : Admissible s.len (.intern tr))
    (branch : route s.mem lift (.intern tr) = .store) : Run k s (.intern tr) u p :=
  .store args.valid branch post.toOther post.row

theorem found_spec (heap : Heap s) (top : k ≤ 2500100) (hit : Row s tr p) :
    Installed k s tr (found s tr p) p := by
  have frame : Other k s (found s tr p) := Protected.other top (Nat.le_refl _)
    (fun _ h => variable_frame tr p (Nat.min_le_right _ _) h.range.1)
  exact ⟨frame,hit.old frame.toOld,heap.same frame.toOld rfl⟩

/-- The exact allocation guard, even for the last legal row. No requirement
that the initially unused RAM or any variable-cache word was zero. -/
theorem allocate_spec (heap : Heap s) (top : k ≤ 2500100) (space : addr s.len < 16600000)
    (args : Admissible s.len (.intern tr)) (branch : route s.mem lift (.intern tr) = .store) :
    Installed k s tr (allocate s tr) (addr s.len) := by
  have room := (alloc_iff _).mp space
  have frame : Other k s (allocate s tr) := Protected.other top (Nat.le_succ _)
    (fun _ h => (before args room h).2)
  have atNode (d : Nat) (hd : d ≤ 2 ∨ d = 5) :=
    allocated_at args room (a := addr s.len+d) (.inr ⟨s.len,Nat.lt_succ_self _,d,hd,rfl⟩)
  have row : Row (allocate s tr) tr (addr s.len) := by
    refine ⟨⟨s.len,Nat.lt_succ_self _,room,rfl⟩,?_,?_,?_⟩
    · simpa [put3,upd] using atNode 0 (by decide)
    · simpa [put3,upd] using atNode 1 (by decide)
    · simpa [put3,upd] using atNode 2 (by decide)
  refine ⟨frame,row,heap.append frame.toOld rfl args branch row ?_⟩
  rw [atNode 5 (by decide),ite_eq_left rfl]
  apply args.free_eq
  rintro _ ⟨i,hi,_,rfl⟩
  obtain ⟨a,b⟩ := before args room (a := addr i+5) (.inr ⟨i,hi,5,by decide,rfl⟩)
  exact a.trans b.symm

end FormLang.Stage2.TermHeap
