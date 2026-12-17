import FormLang.Stage2.HostedFileActions

/-!
# Slot 20: stage name construction

The checked execution from `stage_text` through `hex_end` reads the actual
unpacked bytes at 55100. Repeated subtraction, ASCII conversion, the two
stores per iteration and the decision to skip a leading dot are all source
steps. No uniqueness or entropy assumption is made about the input.
-/
namespace FormLang.Stage2.HostedFile.Open
open HostPort
open Artifact (Bytes codes)
open HostPath (cells)

/-- These are the only two start addresses possible at `pack_stage`. -/
def src (s : St) : Nat := if s.mem (s.regs R.name) = 46 then 56001 else 56000

/-- Only the leading byte of the basename matters to `stageName`. -/
def basename (s : St) : Bytes := if s.mem (s.regs R.name) = 46 then [46] else []

def stage (s : St) (r : Reply) : Bytes :=
  HostPath.stageName (basename s) (bytes r.words 55000 16)

theorem stage_eq (s : St) (r : Reply) (name : Bytes)
    (dot : s.mem (s.regs R.name) = 46 ↔ name.head? = some 46) :
    stage s r = HostPath.stageName name (bytes r.words 55000 16) := by
  unfold stage basename HostPath.stageName
  by_cases h : name.head? = some 46 <;> simp only [dot, h, ite_true, ite_false] <;> rfl

/-- The four registers the formatting loop is permitted to change. -/
def Live (i : Fin 21) : Prop := i ≠ R.p ∧ i ≠ R.q ∧ i ≠ R.ch ∧ i ≠ R.left

private def accum (s : St) (ch left : Nat) := setReg (setReg s R.ch ch) R.left left

private theorem accum_overwrite (s : St) (c l x y : Nat) :
    accum (accum s c l) x y = accum s x y := by
  refine NamedScalar.State.ext ?_ rfl
  funext i
  by_cases a : i = R.ch <;> by_cases b : i = R.left <;> simp [accum, setReg, a, b]

/-- The invariant also bounds the increment of `left` in every iteration. -/
private theorem quotient_run (s : St) (c l : Nat) (small : c + 16*l < 256) :
    Run B.quotient (accum s c l) B.digits (accum s (c%16) (l+c/16)) [] := by
  by_cases h : c < 16
  · rw [Nat.mod_eq_of_lt h, Nat.div_eq_of_lt h, Nat.add_zero]
    exact .yes (decide_eq_true h) .refl
  have inc : l + 1 < 2^64 := by omega
  refine .no (decide_eq_false h) (.assign (.assign' ⟨trivial,trivial,inc⟩ (.jump ?_)))
  change Run B.quotient (accum (accum s c l) (c-16) (l+1)) _ _ _
  rw [accum_overwrite, show c%16 = (c-16)%16 by omega,
      show l + c/16 = l + 1 + (c-16)/16 by omega]
  exact quotient_run s (c-16) (l+1) (by omega)
termination_by c
decreasing_by omega

private def adjust (n : Nat) := if n < 10 then n else n + 39

private theorem adjust_lt {n : Nat} (lt : n < 16) : adjust n < 55 := by
  unfold adjust; split <;> omega

private theorem digits_run (s : St) (c l : Nat) (lo : c < 16) (hi : l < 16) :
    Run B.digits (accum s c l) B.low (accum s (adjust c) (adjust l)) [] := by
  have first : Run B.digits (accum s c l) B.high (accum s c (adjust l)) [] := by
    by_cases h : l < 10
    · rw [adjust, ite_eq_left h]
      exact .yes (decide_eq_true h) .refl
    have inc : l + 39 < 2^64 := by omega
    rw [adjust, ite_eq_right h]
    refine .no (decide_eq_false h) (.assign' ⟨trivial,trivial,inc⟩ (.label ?_))
    have same : setReg (accum s c l) R.left (l+39) = accum s c (l+39) := by
      refine NamedScalar.State.ext ?_ rfl
      funext i; by_cases e : i = R.left <;> simp [accum, setReg, e]
    rw [← same]
    exact .refl
  apply first.thenSilent
  by_cases h : c < 10
  · rw [show adjust c = c from ite_eq_left h]
    exact .yes (decide_eq_true h) .refl
  have inc : c + 39 < 2^64 := by omega
  rw [show adjust c = c + 39 from ite_eq_right h]
  refine .no (decide_eq_false h) (.assign' ⟨trivial,trivial,inc⟩ (.label ?_))
  have same : setReg (accum s c (adjust l)) R.ch (c+39) = accum s (c+39) (adjust l) := by
    refine NamedScalar.State.ext ?_ rfl
    funext i; by_cases e : i = R.ch
    · subst i; rfl
    · simp [accum, setReg, e]
  rw [← same]
  exact .refl

private def advance (s : St) (c l : Nat) : St :=
  let u := store (store (accum s c l) (s.regs R.q) (l+48)) (s.regs R.q + 1) (c+48)
  setReg (setReg u R.p (s.regs R.p+1)) R.q (s.regs R.q+2)

private def next (p : Nat) : Cursor := if p < 55116 then B.hex else B.hex_end

private theorem low_run (s : St) (c l : Nat) (lo : c < 55) (hi : l < 55)
    (p : s.regs R.p < 55116) (q : 56010 ≤ s.regs R.q) (endq : s.regs R.q + 2 ≤ 56042) :
    Run B.low (accum s c l) (next (s.regs R.p+1)) (advance s c l) [] := by
  have lc : c + 48 < 2^64 := by omega
  have ll : l + 48 < 2^64 := by omega
  have pq : s.regs R.p + 1 < 2^64 := by omega
  have q1 : s.regs R.q + 1 < 2^64 := by omega
  have q2 : s.regs R.q + 2 < 2^64 := by omega
  have a : s.regs R.q ≠ 9999 := by omega
  have b : s.regs R.q + 1 ≠ 9999 := by omega
  have u : s.regs R.q < 33554432 := by omega
  have v : s.regs R.q + 1 < 33554432 := by omega
  refine .store' a ⟨trivial,⟨trivial,trivial,ll⟩,u⟩ ?_
  refine .store' b ⟨⟨trivial,trivial,q1⟩,⟨trivial,trivial,lc⟩,v⟩ ?_
  refine .assign' ⟨trivial,trivial,pq⟩ (.assign' ⟨trivial,trivial,q2⟩ ?_)
  unfold next
  split
  · rename_i h; exact .yes (decide_eq_true h) .refl
  · rename_i h; exact .no (decide_eq_false h) .refl

private theorem hex_step (s : St) (b : UInt8) (read : s.mem (s.regs R.p) = b.toNat)
    (p : s.regs R.p < 55116) (q : 56010 ≤ s.regs R.q) (endq : s.regs R.q + 2 ≤ 56042) :
    Run B.hex s (next (s.regs R.p+1))
      (advance s (adjust (b.toNat%16)) (adjust (b.toNat/16))) [] := by
  have small := b.toNat_lt
  have lo : b.toNat%16 < 16 := by omega
  have hi : b.toNat/16 < 16 := by omega
  have addr : s.regs R.p < 33554432 := by omega
  refine .assign' ⟨trivial,addr⟩ (.assign (.label ?_))
  change Run B.quotient (accum s (s.mem (s.regs R.p)) 0) _ _ _
  rw [read]
  have div := quotient_run s b.toNat 0 (by omega)
  rw [Nat.zero_add] at div
  exact (div.thenSilent (digits_run s _ _ lo hi)).thenSilent
    (low_run s _ _ (adjust_lt lo) (adjust_lt hi) p q endq)

private theorem digit_code (n : Nat) (lt : n < 16) :
    (if n < 10 then 48 + n else 87 + n).toUInt8.toNat = adjust n + 48 := by
  have fit : (if n < 10 then 48 + n else 87 + n) < UInt8.size := by
    change _ < 256
    split <;> omega
  rw [UInt8.toNat_ofNat_of_lt' fit, adjust]
  split <;> omega

private theorem hex_codes (b : UInt8) (bs : Bytes) :
    codes (HostPath.hex (b :: bs)) = (adjust (b.toNat/16) + 48) ::
      (adjust (b.toNat%16) + 48) :: codes (HostPath.hex bs) := by
  have small := b.toNat_lt
  change (if b.toNat/16 < 10 then 48 + b.toNat/16 else 87 + b.toNat/16).toUInt8.toNat ::
    (if b.toNat%16 < 10 then 48 + b.toNat%16 else 87 + b.toNat%16).toUInt8.toNat ::
    codes (HostPath.hex bs) = _
  rw [digit_code _ (by omega), digit_code _ (by omega)]

private theorem cells_head (m : Mem) (a n : Nat) :
    cells m a (n+1) = m a :: cells m (a+1) n := by
  simp only [cells, List.range_succ_eq_map, List.map_cons, Nat.add_zero, List.map_map]
  congr 1
  apply List.map_congr_left
  intro i _
  simp only [Function.comp_apply, Nat.succ_eq_add_one, Nat.add_right_comm a 1, Nat.add_assoc]

private theorem cells_split (m : Mem) (a n k : Nat) :
    cells m a (n+k) = cells m a n ++ cells m (a+n) k := by
  induction n generalizing a with
  | zero => rw [Nat.zero_add]; rfl
  | succ n ih =>
    rw [Nat.succ_add, cells_head, cells_head m a n, ih, List.cons_append,
      show a + 1 + n = a + (n + 1) by omega]

private theorem advance_mem (s : St) (c l : Nat) :
    (advance s c l).mem = Isa.upd (Isa.upd s.mem (s.regs R.q) (l+48))
      (s.regs R.q+1) (c+48) := rfl

private theorem advance_reg (s : St) (c l : Nat) (i : Fin 21) (live : Live i) :
    (advance s c l).regs i = s.regs i := by
  obtain ⟨p,q,ch,left⟩ := live
  simp [advance, accum, setReg, store, p, q, ch, left]

private structure Written (s t : St) (bs : Bytes) : Prop where
  reg : ∀ i, Live i → t.regs i = s.regs i
  frame : ∀ i, i < s.regs R.q ∨ 56042 ≤ i → t.mem i = s.mem i
  endq : t.regs R.q = 56042
  digits : cells t.mem (s.regs R.q) (2*bs.length) = codes (HostPath.hex bs)

/-- Read from the as-yet untouched suffix of the sixteen unpacked cells.
The false branch of `next` is reached exactly at the end of that suffix. -/
private theorem hex_run (s : St) (bs : Bytes)
    (input : cells s.mem (s.regs R.p) bs.length = codes bs)
    (p : s.regs R.p + bs.length = 55116) (q : 56010 ≤ s.regs R.q)
    (endq : s.regs R.q + 2*bs.length = 56042) :
    ∃ t, Run (next (s.regs R.p)) s B.hex_end t [] ∧ Written s t bs := by
  induction bs generalizing s with
  | nil =>
    rw [show s.regs R.p = 55116 from p]
    exact ⟨s,.refl,fun _ _ => rfl,fun _ _ => rfl,endq,rfl⟩
  | cons b bs ih =>
    rw [List.length_cons, cells_head] at input
    obtain ⟨head,tail⟩ := List.cons.inj input
    rw [List.length_cons] at p endq
    have more : s.regs R.p < 55116 := by omega
    let c := adjust (b.toNat%16)
    let l := adjust (b.toNat/16)
    let u := advance s c l
    have step := hex_step s b head more q (by omega)
    have pu : u.regs R.p = s.regs R.p + 1 := rfl
    have qu : u.regs R.q = s.regs R.q + 2 := rfl
    have rest : cells u.mem (u.regs R.p) bs.length = codes bs := by
      rw [pu, advance_mem, cells_upd (.inr (by omega)), cells_upd (.inr (by omega))]
      exact tail
    obtain ⟨t,run,h⟩ := ih u rest (by omega) (by omega) (by omega)
    rw [next, ite_eq_left more]
    refine ⟨t,step.thenSilent run, fun i hi => (h.reg i hi).trans (advance_reg s c l i hi),
      ?_,h.endq,?_⟩
    · intro i off
      rw [h.frame i (by omega), advance_mem, Isa.upd, ite_eq_right (by omega),
        Isa.upd, ite_eq_right (by omega)]
    · rw [List.length_cons, show 2*(bs.length+1) = 2*bs.length+1+1 by omega,
        cells_head, cells_head, hex_codes, h.frame _ (by omega), h.frame _ (by omega),
        advance_mem, Isa.upd, ite_eq_right (by omega), Isa.upd, ite_eq_left rfl,
        Isa.upd, ite_eq_left rfl, show s.regs R.q+1+1 = u.regs R.q from rfl, h.digits]

private def text (s : St) : St :=
  let a := store (store (store (store (store s 56000 46) 56001 97) 56002 114) 56003 116) 56004 105
  let b := store (store (store (store (store a 56005 102) 56006 97) 56007 99) 56008 116) 56009 45
  setReg (setReg b R.p 55100) R.q 56010

private theorem text_run (s : St) : Run B.stage_text s B.hex (text s) [] := by
  refine .slot (.slot (.slot (.slot (.slot ?_))))
  refine .slot (.slot (.slot (.slot (.slot ?_))))
  exact .assign (.assign (.label .refl))

private theorem text_frame (s : St) (i : Nat) (off : i < 56000 ∨ 56010 ≤ i) :
    (text s).mem i = s.mem i := by
  have other : ∀ j, 56000 ≤ j → j < 56010 → i ≠ j := by omega
  simp [text, setReg, store, Isa.upd, other]

private theorem text_reg (s : St) (i : Fin 21) (h : Live i) : (text s).regs i = s.regs i := by
  simp [text, setReg, store, h.1, h.2.1]

private def marked (s : St) := setReg (store s (s.regs R.q) 0) R.p 56000

private def finish (s : St) :=
  if (marked s).mem (s.regs R.name) = 46 then setReg (marked s) R.p 56001 else marked s

private theorem finish_run (s : St) (q : s.regs R.q = 56042) (hi : s.regs R.name < 10000000) :
    Run B.hex_end s B.pack_stage (finish s) [] := by
  have away : s.regs R.q ≠ 9999 := by omega
  have valid : s.regs R.q < 33554432 := by omega
  have load : s.regs R.name < 33554432 := by omega
  refine .store' away ⟨trivial,trivial,valid⟩ (.assign ?_)
  unfold finish
  split
  · rename_i h
    have miss : decide ((marked s).mem (s.regs R.name) ≠ 46) = false :=
      decide_eq_false (fun ne => ne h)
    have inc : 56000 + 1 < 2^64 := by decide
    exact .no' miss ⟨⟨trivial,load⟩,trivial⟩ (.assign' ⟨trivial,trivial,inc⟩ (.label .refl))
  · rename_i h
    exact .yes' (decide_eq_true h) ⟨⟨trivial,load⟩,trivial⟩ .refl

private theorem finish_mem (s : St) : (finish s).mem = Isa.upd s.mem (s.regs R.q) 0 := by
  unfold finish; split <;> rfl

private theorem finish_reg (s : St) (i : Fin 21) (off : i ≠ R.p) : (finish s).regs i = s.regs i := by
  unfold finish; split <;> simp [setReg, marked, store, off]

private theorem finish_p (s : St) (lo : 100000 ≤ s.regs R.name) (q : s.regs R.q = 56042) :
    (finish s).regs R.p = src s := by
  have name : (marked s).mem (s.regs R.name) = s.mem (s.regs R.name) :=
    ite_eq_right (by omega)
  rw [finish, name, src]; split <;> rfl

private theorem buf (s t : St) (bs : Bytes) (full : bs.length = 16)
    (h : Written (text s) t bs) :
    cells (finish t).mem 56000 43 = [46,97,114,116,105,102,97,99,116,45] ++
      codes (HostPath.hex bs) ++ [0] := by
  have stem : cells t.mem 56000 10 = cells (text s).mem 56000 10 := by
    apply cells_eq
    intro j hj
    exact h.frame _ (.inl (show 56000+j < 56010 by omega))
  have out := h.digits
  rw [full] at out
  rw [finish_mem, h.endq, cells_split _ _ 42 1, cells_upd (.inr (by decide)),
    cells_split _ _ 10 32, stem]
  change _ ++ cells t.mem ((text s).regs R.q) (2*16) ++ _ = _
  rw [out]
  rfl

private theorem stage_cells (s t : St) (bs : Bytes) (full : bs.length = 16)
    (h : Written (text s) t bs) :
    cells (finish t).mem (src s) (56042 - src s + 1) =
      codes (HostPath.stageName (basename s) bs ++ [0]) := by
  have all := buf s t bs full h
  unfold src basename HostPath.stageName
  split
  · rw [cells_head _ _ 42] at all
    simp only [codes, List.map_append]
    exact (List.cons.inj all).2
  · simp only [codes, List.map_append]
    exact all

structure Formatted (s t : St) (r : Reply) : Prop where
  reg : ∀ i, Live i → t.regs i = s.regs i
  frame : ∀ i, i < 56000 ∨ 56042 < i → t.mem i = s.mem i
  p : t.regs R.p = src s
  q : t.regs R.q = 56042
  data : cells t.mem (src s) (56042 - src s + 1) = codes (stage s r ++ [0])

/-- The consumed random bytes are precisely those in the two reply words,
not a separate choice of a candidate sibling. -/
theorem format_run (s : St) (r : Reply) (lo : 100000 ≤ s.regs R.name)
    (hi : s.regs R.name < 10000000)
    (input : cells s.mem 55100 16 = codes (bytes r.words 55000 16)) :
    ∃ t, Run B.stage_text s B.pack_stage t [] ∧ Formatted s t r := by
  let bs := bytes r.words 55000 16
  have full : bs.length = 16 := bytes_length ..
  have ins : cells (text s).mem 55100 bs.length = codes bs := by
    rw [full, ← show cells s.mem 55100 16 = codes bs from input]
    apply cells_eq
    intro j hj; exact text_frame s _ (by omega)
  obtain ⟨t,run,h⟩ := hex_run (text s) bs ins (by rw [full]; rfl) (by exact Nat.le_refl _)
    (by rw [full]; rfl)
  have reg (i : Fin 21) (live : Live i) : t.regs i = s.regs i :=
    (h.reg i live).trans (text_reg s i live)
  have name := reg R.name (by unfold Live; decide)
  have frame (i : Nat) (off : i < 56000 ∨ 56042 ≤ i) : t.mem i = s.mem i := by
    have q : (text s).regs R.q = 56010 := rfl
    exact (h.frame i (by omega)).trans (text_frame s i (by omega))
  have last := finish_run t h.endq (by omega)
  refine ⟨finish t, ((text_run s).thenSilent run).thenSilent last,
    fun i live => (finish_reg t i live.1).trans (reg i live), ?_, ?_,
    (finish_reg t _ (by decide)).trans h.endq, stage_cells s t bs full h⟩
  · intro i off
    rw [finish_mem, h.endq, Isa.upd, ite_eq_right (by omega), frame _ (by omega)]
  · rw [finish_p t (by omega) h.endq, src, name, frame _ (by omega)]
    rfl

end FormLang.Stage2.HostedFile.Open
