import FormLang.Stage2.TermHeapIndex

/-!
# Derive the subcall addresses from dispatch

A call path will not carry a certificate for any child pointer or even
for the address of an interner hit. Only the scalar limits on a freshly
chosen beta `lift` and on addition to a free index remain external here.
Even `cut + 1` is in range: a visit requires a strictly greater free word.
-/
namespace FormLang.Stage2.TermHeap
open TermMemo

variable {s u : World} {p q r lift : Nat} {x : Key} {tr : Triple} {j j' : Job}

theorem Admissible.mono {n k} (h : Admissible n j) (le : n ≤ k) : Admissible k j := by
  cases j with
  | rewrite => exact Key.Valid.mono h le
  | intern tr =>
    refine ⟨h.1,?_⟩
    split
    · rename_i lt; simpa only [ite_eq_left lt] using h.2
    · rename_i ge
      obtain ⟨l,r⟩ := h.children (Nat.le_of_not_lt ge)
      exact ⟨l.mono le,r.mono le⟩

theorem Admissible.job {n} (h : Admissible n j) : Job.valid n j := by
  cases j with
  | rewrite => exact h
  | intern => exact h.valid

theorem Heap.atPtr (h : Heap s) (hp : Ptr s.len p) :
    Admissible s.len (.intern (read s.mem p)) := by
  obtain ⟨i,hi,_,rfl⟩ := hp
  exact (h.rowOK hi).args.mono (Nat.le_of_lt hi)

private theorem visit (heap : Heap s) (hp : Ptr s.len x.node)
    (high : ¬s.mem (x.node+5) ≤ x.cut) :
    s.mem x.node ≠ 0 ∧ x.cut+1 < 2^64 ∧
      (s.mem x.node = 1 → x.cut < s.mem (x.node+1)) := by
  obtain ⟨t,rep⟩ := heap.rep hp
  have lt : s.mem (x.node+5) < 2^64 := by
    rw [rep.free heap.cached]; exact rep.free_lt heap.toShape
  have eq := heap.cached hp
  refine ⟨?_,by omega,?_⟩
  · intro e
    simp [CacheAt,read,freeWord,e] at eq; omega
  · intro e
    simp [CacheAt,read,freeWord,e] at eq; omega

/-- Tail calls create only these scalar values: in the beta case an
otherwise irrelevant register, and on a variable path a new index. -/
def Fits : Job → Prop
  | .rewrite y => y.lift < 2^64
  | .intern t => t.a < 2^64

theorem Admissible.ret (ok : Admissible s.len j) (via : route s.mem lift j = .ret r) :
    Ptr s.len r := by
  cases j with
  | intern tr =>
    simp only [route] at via
    split at via <;> try contradiction
    split at via <;> contradiction
  | rewrite x =>
    change x.Valid s.len at ok
    simp only [route] at via
    split at via
    · cases via; exact ok.node
    repeat' split at via <;> try contradiction
    cases via; exact ok.sub.resolve_left (by assumption)

private theorem tail_rewrite (heap : Heap s) (ok : x.Valid s.len)
    (via : route s.mem lift (.rewrite x) = .tail j') (fits : Fits j') : Admissible s.len j' := by
  simp only [route] at via
  split at via <;> try contradiction
  rename_i high
  split at via <;> try contradiction
  rename_i var
  have above := (visit heap ok.node high).2.2 (by omega)
  split at via
  · cases via
    exact ⟨by simp,rfl,fits,fun _ => by dsimp only; omega⟩
  · rename_i nz
    split at via
    · cases via
      exact ⟨by simp,rfl,fits,fun _ => by dsimp only; omega⟩
    split at via <;> try contradiction
    cases via
    exact ⟨ok.sub.resolve_left nz,.inl rfl,by simp,ok.cut⟩

theorem Admissible.tail (ok : Admissible s.len j) (heap : Heap s)
    (via : route s.mem lift j = .tail j') (fits : Fits j') : Admissible s.len j' := by
  cases j with
  | rewrite => exact tail_rewrite heap ok via fits
  | intern tr =>
    simp only [route] at via
    split at via <;> try contradiction
    split at via <;> try contradiction
    rename_i app beta
    cases via
    obtain ⟨l,r⟩ := ok.children (by omega)
    have body := ((heap.atPtr l).children (by simp only [read]; omega)).2
    exact ⟨body,.inr r,by simp,fits⟩

/-- Both recursive requests and the eventual assembly tag, on the entry
heap. Recovering the requests from the continuation stack is separate. -/
structure PairArgs (s : World) (x : Key) : Prop where
  left : Admissible s.len (leftJob s.mem x)
  right : Admissible s.len (rightJob s.mem x)
  join : ∀ {n a b}, Ptr n a → Ptr n b → Admissible n (assemble s.mem x a b)

theorem pair_args (heap : Heap s) (ok : x.Valid s.len)
    (via : route s.mem lift (.rewrite x) = .memo) : PairArgs s x := by
  simp only [route] at via
  split at via <;> try contradiction
  rename_i high
  split at via
  · rename_i notVar
    obtain ⟨nz,room,_⟩ := visit heap ok.node high
    have hi : 2 ≤ s.mem x.node := by omega
    have row := heap.atPtr ok.node
    obtain ⟨l,r⟩ := row.children hi
    refine ⟨⟨l,ok.sub,ok.cut,ok.lift⟩,⟨r,ok.sub,?_,ok.lift⟩,?_⟩
    · simp only [rightKey]; split; exact ok.cut; exact room
    · intro n a b pa pb
      exact ⟨row.1,by simp only [ite_eq_right (Nat.not_lt_of_ge hi)]; exact ⟨pa,pb⟩⟩
  repeat' split at via <;> try contradiction

end FormLang.Stage2.TermHeap
