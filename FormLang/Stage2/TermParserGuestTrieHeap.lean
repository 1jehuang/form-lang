import FormLang.Stage2.TermParserGuestTrieLookup

/-!
# Exact heap cost of an identifier

Count missing nonempty prefixes in the *original* table. An insertion
changes only one address, so no such insertion can hide a later miss.
Reusing a spelling, even an internal prefix, leaves every memory cell alone.
-/
namespace FormLang.Stage2.TermParserGuest.Trie
open TermSource (Bytes)

/-- Newly required nodes for `w`, starting from `pre`. -/
def missing (a : Table) (pre : Bytes) : Bytes → Nat
  | [] => 0
  | c :: cs => (if a.addr (pre ++ [c]) = 0 then 1 else 0) + missing a (pre ++ [c]) cs

structure Footprint (a b : Table) (pre w : Bytes) (m m' : Mem) (h k : Nat) : Prop where
  delta : k = h + 4 * missing a pre w
  reuse : k = h → b = a ∧ m' = m
  longer : ∀ u, (pre ++ w).length < u.length → b.addr u = a.addr u

variable {a b d : Table} {pre w : Bytes} {m m' m'' : Mem} {s t : St} {h k j c : Nat}

private theorem ancestor (trie : Trie m h a) (nz : a.addr (pre ++ w) ≠ 0) : a.addr pre ≠ 0 := by
  induction w generalizing pre with
  | nil => simpa using nz
  | cons c cs ih =>
    have p := ih (pre := pre ++ [c]) (by simpa using nz)
    exact trie.parent (trie.valid p)

theorem missing_zero (trie : Trie m h a) (nz : a.addr (pre ++ w) ≠ 0) : missing a pre w = 0 := by
  induction w generalizing pre with
  | nil => rfl
  | cons c cs ih =>
    have live : a.addr ((pre ++ [c]) ++ cs) ≠ 0 := by simpa using nz
    rw [missing,ite_eq_right (ancestor trie live),ih live]

private theorem missing_eq (same : ∀ u, pre.length < u.length → b.addr u = a.addr u) :
    missing b pre w = missing a pre w := by
  induction w generalizing pre with
  | nil => rfl
  | cons c cs ih =>
    rw [missing,missing,same _ (by simp),ih]
    intro u lt
    exact same u (by simp at lt; omega)

theorem Found.footprint (x : Found s t a b (pre ++ [c])) :
    Footprint a b pre [c] s.mem t.mem (s.regs R.heap) (t.regs R.heap) := by
  refine ⟨?_,?_,fun u lt => x.other u (fun eq => Nat.ne_of_gt lt (congrArg List.length eq))⟩
  · rcases x.effect with ⟨cond,_,eq,_⟩ | ⟨cond,_,eq,_⟩ <;> simp [missing,cond,eq]
  · intro same
    rcases x.effect with ⟨_,_,eq,_⟩ | ⟨_,table,_,mem⟩
    · omega
    exact ⟨table,mem⟩

theorem Footprint.cons (x : Footprint a b pre [c] m m' h k)
    (y : Footprint b d (pre ++ [c]) w m' m'' k j) : Footprint a d pre (c :: w) m m'' h j := by
  have next := y.delta
  rw [missing_eq x.longer] at next
  have first := x.delta
  rw [missing,missing,Nat.add_zero] at first
  refine ⟨by rw [missing]; omega,?_,?_⟩
  · intro same
    obtain ⟨left,mem⟩ := x.reuse (by omega)
    obtain ⟨right,mem'⟩ := y.reuse (by omega)
    exact ⟨right.trans left,mem'.trans mem⟩
  · intro u lt
    rw [y.longer u (by simpa using lt)]
    exact x.longer u (by simp at lt ⊢; omega)

end FormLang.Stage2.TermParserGuest.Trie
