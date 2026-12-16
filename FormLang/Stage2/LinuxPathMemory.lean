import FormLang.Stage2.HostPath
import FormLang.Stage2.LinuxPack
import FormLang.Stage2.LinuxMetadataCalls

/-! Physical words and exact, unpadded C strings for `bootstrap/files.form`.
`Layout` names aligned physical qwords, not pages in a contiguous array.
The caller's aligned stores are source effects, not x86 instructions. They
presuppose that the caller can access these words and that the layout
continues to name them. The command bank must use the *same* layout. -/
namespace FormLang.Stage2.LinuxPath
open Artifact (Bytes)
open Backend.X64 (XSt cell)
open LinuxPack (Layout Holds Patch byte ramWords addr_cell)
open LinuxPort (addr slot)

/-- Physical observation in the units of the host ABI. -/
def ram (l : Layout) (x : XSt) : HostPath.Memory := fun i => x.m.mem (l.phys (addr i))

/-- Coherence of the command page with the layout, not an identity map. -/
def Bank (l : Layout) (f : Nat) : Prop :=
  ∀ i, 9980 ≤ i → i ≤ 9999 → l.phys (addr i) = slot f i

variable {l : Layout} {x y z : XSt} {i j a n f : Nat} {bs cs : Bytes}

theorem distinct (diff : i ≠ j) : l.phys (addr i) ≠ l.phys (addr j) := by
  intro eq
  have same := l.distinct (a := addr i) (b := addr j) (by rw [addr_cell,addr_cell]; exact eq)
  rw [addr_cell,addr_cell] at same
  unfold addr at same
  omega

theorem Bank.outside (h : Bank l f) (away : i < 9980 ∨ 9999 < i) :
    LinuxFile.Outside f (l.phys (addr i)) := by
  intro j lo hi
  rw [← h j lo hi]
  exact distinct (by omega)

/-- Local noninterference over host words in `[lo,hi)`. -/
def Keeps (l : Layout) (x y : XSt) (lo hi : Nat) : Prop :=
  ∀ i, lo ≤ i → i < hi → ram l y i = ram l x i

theorem Keeps.trans {lo hi} (h : Keeps l x y lo hi) (g : Keeps l y z lo hi) : Keeps l x z lo hi :=
  fun k left right => (g k left right).trans (h k left right)

theorem words_eq (ok : ∀ j < n, ram l y (a+j) = ram l x (a+j)) :
    ramWords l y a n = ramWords l x a n := by
  apply List.map_congr_left
  exact fun j mem => ok j (List.mem_range.mp mem)

theorem words_cells (l x a n) : ramWords l x a n = HostPath.cells (ram l x) a n := rfl

private def stores (l : Layout) (mem : Nat → Nat) (a : Nat) : List Nat → Nat → Nat
  | [] => mem
  | w :: rest => stores l (X86.upd mem (l.phys (addr a)) w) (a+1) rest

/-- Source-level consecutive stores, in program order. -/
def copy (l : Layout) (x : XSt) (a : Nat) (ws : List Nat) : XSt :=
  { x with m := { x.m with mem := stores l x.m.mem a ws } }

private theorem stores_frame (ws : List Nat) (mem : Nat → Nat) (off : i < a ∨ a+ws.length ≤ i) :
    stores l mem a ws (l.phys (addr i)) = mem (l.phys (addr i)) := by
  induction ws generalizing a mem with
  | nil => rfl
  | cons v vs ih =>
    rw [List.length_cons] at off
    rw [stores,ih _ (by omega),X86.upd,ite_eq_right (distinct (by omega))]

theorem copy_frame (ws : List Nat) (off : i < a ∨ a+ws.length ≤ i) :
    ram l (copy l x a ws) i = ram l x i := stores_frame ws _ off

private theorem stores_get (ws : List Nat) (mem : Nat → Nat) (inside : i < ws.length) :
    stores l mem a ws (l.phys (addr (a+i))) = ws[i] := by
  induction ws generalizing a i mem with
  | nil => contradiction
  | cons v vs ih =>
    rw [stores]
    cases i with
    | zero => rw [Nat.add_zero,stores_frame _ _ (.inl (by omega)),X86.upd,Nat.add_zero,ite_eq_left rfl]; rfl
    | succ i =>
      rw [List.getElem_cons_succ,show a+(i+1) = a+1+i by omega]
      exact ih _ (Nat.lt_of_succ_lt_succ inside)

theorem copy_get (ws : List Nat) (inside : i < ws.length) :
    ram l (copy l x a ws) (a+i) = ws[i] := stores_get ws _ inside

theorem copy_slice (ws : List Nat) (inside : i+n ≤ ws.length) :
    ramWords l (copy l x a ws) (a+i) n = (ws.drop i).take n := by
  apply List.ext_getElem (by simp; omega)
  intro j hj _
  rw [LinuxPack.ramWords_length] at hj
  rw [List.getElem_take,List.getElem_drop]
  simp only [ramWords,List.getElem_map,List.getElem_range,Nat.add_assoc]
  exact copy_get ws (by omega)

theorem copy_words (ws : List Nat) : ramWords l (copy l x a ws) a ws.length = ws := by
  simpa only [Nat.zero_add,Nat.add_zero,List.drop_zero,List.take_length] using
    copy_slice (l := l) (x := x) (a := a) (i := 0) (n := ws.length) ws (by omega)

theorem patch_frame (h : Patch l x y a bs) (away : addr i + 8 ≤ a ∨ a+bs.length ≤ addr i) :
    ram l y i = ram l x i := by
  apply h.frame
  intro b low high eq
  have same := l.distinct (a := addr i) (b := b) (by rw [addr_cell]; exact eq)
  rw [addr_cell] at same
  unfold cell at same
  omega

/-- A byte address and *first* terminating zero, with no constraint on
stale bytes after it. In particular this is not just a prefix predicate. -/
structure CString (l : Layout) (x : XSt) (a : Nat) (bs : Bytes) : Prop where
  clean : 0 ∉ bs
  holds : Holds l x a (bs ++ [0])

theorem CString.terminal (h : CString l x a bs) : byte l x (a+bs.length) = 0 :=
  (Holds.append.mp h.holds).2 0 0 rfl

theorem CString.nonzero (h : CString l x a bs) (lt : i < bs.length) : byte l x (a+i) ≠ 0 := by
  rw [(Holds.append.mp h.holds).1 i _ (List.getElem?_eq_getElem lt)]
  exact fun eq => h.clean (eq ▸ List.getElem_mem lt)

theorem CString.unique (h : CString l x a bs) (g : CString l x a cs) : bs = cs := by
  have left : ¬ bs.length < cs.length := fun lt => g.nonzero lt h.terminal
  have right : ¬ cs.length < bs.length := fun lt => h.nonzero lt g.terminal
  exact (Holds.append.mp h.holds).1.unique (Holds.append.mp g.holds).1 (by omega)

theorem CString.keep {lo hi} (h : CString l x a bs) (frame : Keeps l x y lo hi)
    (start : addr lo ≤ a) (stop : a+bs.length < addr hi) : CString l y a bs := by
  refine ⟨h.clean,?_⟩
  intro j b hj
  have lt := (List.getElem?_eq_some_iff.mp hj).choose
  simp only [List.length_append,List.length_singleton] at lt
  let k := (a+j-268435456)/8
  have atWord : cell (a+j) = addr k := by unfold k addr cell; unfold addr at start; omega
  have same := frame k (by unfold k; unfold addr at start; omega)
    (by unfold k; unfold addr at start stop; omega)
  unfold ram at same
  rw [byte,atWord,same,← atWord]
  exact h.holds j b hj

end FormLang.Stage2.LinuxPath
