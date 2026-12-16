import FormLang.Stage2.TermHeapStore

/-!
# Ordinary interning on a dirty heap

Only initialized heads, links and variable slots must point into the
arena or be zero. This suffices to eliminate the interner's `Row` premise
on every successful search. It does not require injectivity, termination
of arbitrary searches, or a promise that all equal terms share an address.
-/
namespace FormLang.Stage2.TermHeap
open TermMemo TermCompact Isa

/-- The live low memory protected by a call: watermark, global table,
binder frames, operand stack and the complete input frame. -/
def Low (a : Nat) := 9902 ≤ a ∧ a < 75000 ∨ 100000 ≤ a ∧ a < 1600000

def LowSame (s u : World) := ∀ a, Low a → u.mem a = s.mem a

def IndexWord (n a : Nat) := Bank n a ∨
  ∃ i, i < n ∧ (a = link i ∨ i < 25000 ∧ a = 75000+i)

def Node (n p : Nat) := p = 0 ∨ Ptr n p

def Chains (s : World) := ∀ a, IndexWord s.len a → Node s.len (s.mem a)

variable {s t u : World} {m : Mem} {tr : Triple} {a i n p k q : Nat}

theorem LowSame.trans (a : LowSame s t) (b : LowSame t u) : LowSame s u :=
  fun i hi => (b i hi).trans (a i hi)

theorem IndexWord.range (h : IndexWord n a) :
    a = 9900 ∨ a = 9901 ∨ 75000 ≤ a ∧ a < 100000 ∨ 2600000 ≤ a := by
  rcases h with (l|r|⟨i,_,e⟩)|⟨i,_,e⟩
  · exact .inl l
  · exact .inr (.inl r)
  · unfold Heads addr at e; omega
  · unfold link addr at e; omega

private theorem IndexWord.apart (h : IndexWord n a) (hi : i < capacity) (d : Nat)
    (hd : d ≤ 2 ∨ d = 5) : a ≠ addr i+d := by
  rcases h with bank|⟨j,_,e⟩
  · exact bank.separate hi (by omega)
  · unfold link addr at *; omega

private theorem IndexWord.next (h : IndexWord (n+1) a) :
    IndexWord n a ∨ Heads n a ∨ a = link n ∨ n < 25000 ∧ a = 75000+n := by
  rcases h with b|⟨i,hi,e⟩
  · exact ((Bank.next ..).mp b).imp Or.inl Or.inl
  · by_cases eq : i = n
    · subst i; exact .inr (.inr e)
    · exact .inl (.inr ⟨i,by omega,e⟩)

theorem Chains.empty (h₀ : m 9900 = 0) (h₁ : m 9901 = 0) : Chains ⟨0,m⟩ := by
  rintro _ ((rfl|rfl|⟨_,hi,_⟩)|⟨_,hi,_⟩)
  · exact .inl h₀
  · exact .inl h₁
  all_goals exact False.elim (Nat.not_lt_zero _ hi)

theorem Chains.after_reindex (cap : s.len ≤ capacity)
    (idx : Indexed s.mem s.len s.len s.mem) : Chains s := by
  have ok (p k) (le : k ≤ s.len) : Node s.len (newest s.mem p k) := by
    rcases newest_spec s.mem p k with ⟨z,_⟩ | ⟨i,hi,e,_⟩
    · exact .inl z
    · exact .inr ⟨i,by omega,by omega,e⟩
  rintro a (b|⟨i,hi,rfl|⟨small,rfl⟩⟩)
  · rw [idx.heads _ b]; exact ok _ _ (Nat.le_refl _)
  · rw [idx.links _ hi]; exact ok _ _ (Nat.le_of_lt hi)
  · exact .inl (idx.vars i hi small)

theorem Chains.same (h : Chains s) (eq : u.len = s.len)
    (kept : ∀ a, IndexWord s.len a → u.mem a = s.mem a) : Chains u := by
  unfold Chains; rw [eq]
  intro a ha; rw [kept _ ha]; exact h _ ha

private theorem Node.variableSlot (ok : Node n (m a)) (ptr : Ptr n p) (slots tr) :
    Node n (variableSlot m slots tr p a) := by
  unfold TermHeap.variableSlot
  split
  · exact ok
  split
  · exact ok
  rw [upd]; split
  · exact .inr ptr
  · exact ok

private theorem put3_index (h : IndexWord n a) (hi : i < capacity) (m tr) :
    put3 m (addr i) tr a = m a := by
  have ne : a ≠ addr i := h.apart hi 0 (by decide)
  simp [put3,upd,h.apart hi 2 (by decide),h.apart hi 1 (by decide),ne]

private theorem Node.next (h : Node n p) : Node (n+1) p :=
  h.imp_right (·.mono (Nat.le_succ _))

private theorem install_index (head : Node (i+1) (m p)) (cap : i < capacity)
    (ha : IndexWord (i+1) a) (old : IndexWord i a → Node (i+1) (m a)) :
    Node (i+1) ((install m i p (min i 25000)).1 a) := by
  have fresh : Node (i+1) (addr i) := .inr ⟨i,Nat.lt_succ_self _,cap,rfl⟩
  have zero : Node (i+1) 0 := .inl rfl
  have cases : Node (i+1) (m a) ∨ a = addr i+4 ∨ a = link i ∨
      i < 25000 ∧ (a = 75000+i ∨ a = addr i+14010000+2 ∨ a = addr i+14010000+3 ∨
        a = addr i+14010000+4) := by
    rcases ha.next with h|h|h|h
    · exact .inl (old h)
    · unfold Heads at h; omega
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr ⟨h.1,.inl h.2⟩))
  unfold link at cases
  unfold install
  dsimp only
  split
  · rename_i hi
    have : 25000 ≤ i := by unfold addr at hi; omega
    simp only [upd]; grind
  · rename_i lo
    rw [Nat.min_eq_left (by unfold addr at lo; omega)]
    simp only [upd]; grind

theorem Chains.found (h : Chains s) (ptr : Ptr s.len p) (tr) : Chains (found s tr p) :=
  fun a ha => (h a ha).variableSlot ptr _ _

theorem Chains.allocate (h : Chains s) (args : Admissible s.len (.intern tr))
    (room : addr s.len < 16600000) : Chains (allocate s tr) := by
  have cap := (alloc_iff _).mp room
  have good (q) (hq : IndexWord s.len q) :
      Node (s.len+1) (put3 s.mem (addr s.len) tr q) := by
    rw [put3_index hq cap]; exact (h q hq).next
  intro a ha
  change IndexWord (s.len+1) a at ha
  unfold TermHeap.allocate
  dsimp only
  apply Node.variableSlot _ (show Ptr (s.len+1) (addr s.len) from ⟨_,Nat.lt_succ_self _,cap,rfl⟩)
  rw [upd,ite_eq_right (ha.apart cap 5 (by decide))]
  exact install_index (good _ (.inl args.bank)) cap ha (good _)

private theorem variable_low (h : Low a) (small : k ≤ 25000) (m tr p) :
    variableSlot m k tr p a = m a := by
  unfold Low at h
  unfold variableSlot
  split
  · rfl
  split
  · rfl
  · exact ite_eq_right (by omega)

theorem found_low (s tr p) : LowSame s (found s tr p) :=
  fun _ h => variable_low h (Nat.min_le_right _ _) _ _ _

theorem allocate_low (args : Admissible s.len (.intern tr)) (cap : s.len ≤ capacity) :
    LowSame s (allocate s tr) := by
  intro a ha
  have b := args.bank.bounds cap
  have small : (linked s tr).2 ≤ 25000 := by
    unfold linked install addr; dsimp only; split <;> simp only <;> omega
  unfold allocate; dsimp only
  rw [variable_low ha small]
  unfold Low at ha
  have low : a < 1600000 := by omega
  have diff : a ≠ bucketOf tr := by omega
  rw [upd,ite_eq_right (by unfold addr; omega)]
  unfold linked install put3 addr
  dsimp only
  split
  · simp only [upd,ite_eq_right diff]; grind
  · rename_i lt
    rw [Nat.min_eq_left (by omega)]
    have var : a ≠ 75000+s.len := by omega
    simp only [upd,ite_eq_right diff,ite_eq_right var]; grind

/-- Both `lookup` and the optional variable shortcut start at an actual
RAM load. `slots` is the number of initialized cells, not the capacity. -/
def first (s : World) (tr : Triple) : Nat :=
  if tr.tag = 1 ∧ tr.a < min s.len 25000 ∧ s.mem (75000+tr.a) ≠ 0 then s.mem (75000+tr.a)
  else s.mem (bucketOf tr)

theorem Chains.first (h : Chains s) (args : Admissible s.len (.intern tr)) :
    Node s.len (first s tr) := by
  unfold TermHeap.first
  split
  · rename_i use
    exact h _ (.inr ⟨tr.a,by omega,.inr ⟨by omega,rfl⟩⟩)
  · exact h _ (.inl args.bank)

/-- Exactly the number of mismatched triples, charged at `next`. -/
inductive Search (m : Mem) (tr : Triple) : Nat → Nat → Nat → Prop where
  | endOfList : Search m tr 0 0 0
  | matchRow {p : Nat} : p ≠ 0 → read m p = tr → Search m tr p p 0
  | next {p r k : Nat} : p ≠ 0 → read m p ≠ tr → Search m tr (m (p+3)) r k →
      Search m tr p r (k+1)

theorem Search.result (path : Search s.mem tr p q k) (h : Chains s) (start : Node s.len p) :
    q = 0 ∨ Row s tr q := by
  induction path with
  | endOfList => exact .inl rfl
  | matchRow nz eq =>
    rw [← eq]
    exact .inr ⟨start.resolve_left nz,rfl,rfl,rfl⟩
  | next nz _ _ ih =>
    obtain ⟨i,hi,_,rfl⟩ := start.resolve_left nz
    exact ih (h _ (.inr ⟨i,hi,.inl rfl⟩))

theorem Search.row (path : Search s.mem tr (first s tr) p k) (h : Chains s)
    (args : Admissible s.len (.intern tr)) (nz : p ≠ 0) : Row s tr p :=
  (path.result h (h.first args)).resolve_left nz

end FormLang.Stage2.TermHeap
