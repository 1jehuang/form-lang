import FormLang.Stage2.TermParserGuestTrieAllocate

/-! Actual `find_child` execution by induction on the physical sibling
list. Both outcomes include the exact heap delta and memory footprint. -/
namespace FormLang.Stage2.TermParserGuest
open TermSource (Bytes)

variable {s t u : St} {m m' m'' : Mem} {h q : Nat} {f : Nat → Nat}

private theorem overwrite (s : St) (i : Fin 23) (x y : Nat) :
    setReg (setReg s i x) i y = setReg s i y := by
  refine NamedScalar.State.ext ?_ rfl
  funext j; by_cases eq : j = i <;> simp [setReg,eq]

/-- A zero result is returned only after reaching the actual null pointer.
Otherwise `slot` contains exactly the first matching node. -/
theorem Siblings.find (xs : Siblings m h q f) (s : St) (mem : s.mem = m) :
    Run B.find_child (setReg s R.slot q)
      (if f (s.regs R.ch) = 0 then B.new_child else B.child)
      (setReg s R.slot (f (s.regs R.ch))) := by
  induction xs with
  | nil => exact .yes rfl .refl
  | @cons q tail lo _ _ _ ih =>
    have nz : q ≠ 0 := by omega
    by_cases hit : s.regs R.ch = m (q+2)
    · rw [show Isa.upd tail (m (q+2)) q (s.regs R.ch) = q from ite_eq_left hit,ite_eq_right nz]
      rw [← mem] at hit
      exact .no (decide_eq_false nz) (.yes (decide_eq_true hit.symm) .refl)
    rw [show Isa.upd tail (m (q+2)) q (s.regs R.ch) = tail (s.regs R.ch) from ite_eq_right hit]
    have step : Run B.find_child (setReg s R.slot q) B.find_child (setReg s R.slot (m (q+1))) := by
      rw [← mem] at hit ⊢
      rw [← overwrite s R.slot q (s.mem (q+1))]
      exact .no (decide_eq_false nz) (.no (decide_eq_false (Ne.symm hit)) (.assign (.jump .refl)))
    exact step.trans ih

namespace Trie

/-- Lexer registers preserved across both interning and classification. -/
structure Saved (s t : St) : Prop where
  tok : t.regs R.tok = s.regs R.tok
  globals : t.regs R.globals = s.regs R.globals
  spaced : t.regs R.spaced = s.regs R.spaced
  budget : t.regs R.budget = s.regs R.budget

theorem Saved.trans (x : Saved s t) (y : Saved t u) : Saved s u :=
  ⟨y.tok.trans x.tok,y.globals.trans x.globals,y.spaced.trans x.spaced,y.budget.trans x.budget⟩

def Outside (m m' : Mem) : Prop := ∀ i, i < 4700000 ∨ 8000000 ≤ i → m' i = m i

theorem Outside.trans (x : Outside m m') (y : Outside m' m'') : Outside m m'' :=
  fun i hi => (y i hi).trans (x i hi)

private def fresh (s : St) : St :=
  let h := s.regs R.heap
  {setReg (setReg s R.slot h) R.heap (h+4) with mem := allocate s.mem (s.regs R.val) h (s.regs R.ch)}

private theorem new_child (s : St) : Run B.new_child (setReg s R.slot 0) B.child (fresh s) := by
  dsimp only [fresh]
  rw [← overwrite s R.slot 0 (s.regs R.heap)]
  exact .assign (.assign (.store (.store (.store (.store (.store (.label .refl)))))))

variable {a b : Table} {w : Bytes}

structure Found (s t : St) (a b : Table) (v : Bytes) : Prop where
  trie : Trie t.mem (t.regs R.heap) b
  ext : Extends a b
  valid : b.valid v
  slot : t.regs R.slot = b.addr v
  saved : Saved s t
  pc : t.regs R.pc = s.regs R.pc
  start : t.regs R.start = s.regs R.start
  key : t.regs R.key = s.regs R.key
  effect : (a.addr v = 0 ∧ b.addr v = s.regs R.heap ∧ t.regs R.heap = s.regs R.heap + 4 ∧
      t.mem = allocate s.mem (s.regs R.val) (s.regs R.heap) (s.regs R.ch)) ∨
    (a.addr v ≠ 0 ∧ b = a ∧ t.regs R.heap = s.regs R.heap ∧ t.mem = s.mem)
  frame : Outside s.mem t.mem
  other : ∀ u, u ≠ v → b.addr u = a.addr u

theorem Found.heap (x : Found s t a b w) :
    s.regs R.heap ≤ t.regs R.heap ∧ t.regs R.heap ≤ s.regs R.heap + 4 := by
  rcases x.effect with ⟨_,_,eq,_⟩ | ⟨_,_,eq,_⟩ <;> omega

/-- Full sibling search followed, on a miss only, by `new_child`. -/
theorem lookup (trie : Trie s.mem (s.regs R.heap) a) (room : s.regs R.heap + 4 ≤ 8000000)
    (live : a.addr w ≠ 0) (val : s.regs R.val = a.addr w) :
    ∃ t b, Run B.find_child (setReg s R.slot (s.mem (s.regs R.val))) B.child t ∧
      Found s t a b (w ++ [s.regs R.ch]) := by
  have path := (trie.links live).find s rfl
  rw [← val] at path
  by_cases miss : a.addr (w ++ [s.regs R.ch]) = 0
  · rw [ite_eq_left miss,miss] at path
    obtain ⟨b,next,ext,valid,addr,other⟩ := trie.insert room live miss
    rw [← val] at next
    refine ⟨fresh s,b,path.trans (new_child s),next,ext,valid,addr.symm,
      ⟨rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl,.inl ⟨miss,addr,rfl,rfl⟩,?_,other⟩
    have := trie.node live
    intro i hi
    exact allocate.out (by omega) (by omega)
  rw [ite_eq_right miss] at path
  exact ⟨_,a,path,trie,Extends.refl,trie.valid miss,rfl,⟨rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl,
    .inr ⟨miss,rfl,rfl,rfl⟩,fun _ _ => rfl,fun _ _ => rfl⟩

end Trie
end FormLang.Stage2.TermParserGuest
