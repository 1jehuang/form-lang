import FormLang.Stage2.TermParserGuestContracts

/-!
Continuations and lexical slots of `bootstrap/parse.form`. The active part
of each stack is described top first. Only live cells have to survive an
operand, nested term, or quotation. Failed guards are eliminated using
prefix cancellation in the actual program.
-/
namespace FormLang.Stage2.TermParserGuest.Grammar
open NamedControl TermSource

structure Slot where
  kind : Nat
  peak : Nat
  arg : Nat
  op : Nat

abbrev Stack := List Slot

def sp (ks : Stack) := 10000 + 4 * ks.length
def top (l : Scope) := 20000 + l.length

@[simp] theorem sp_cons (k : Slot) (ks : Stack) : sp (k :: ks) = sp ks + 4 := by
  simp only [sp,List.length_cons]; omega

@[simp] theorem top_cons (x : Option Bytes) (l : Scope) : top (x :: l) = top l + 1 := by rfl

structure SlotAt (mem : Nat → Nat) (p : Nat) (k : Slot) : Prop where
  kind : mem p = k.kind
  peak : mem (p+1) = k.peak
  arg : mem (p+2) = k.arg
  op : mem (p+3) = k.op

def Saved (mem : Nat → Nat) : Stack → Prop
  | [] => True
  | k :: ks => SlotAt mem (sp ks) k ∧ Saved mem ks

/-- A zero entry matches no identifier. An ordinary slot matches exactly
its original spelling, not an arbitrary name with a matching numeric key. -/
def Locals (tab : Table) (mem : Mem) : Scope → Prop
  | [] => True
  | x :: l => (∀ n, tab.valid n → (mem (top l) = tab.addr n ↔ x = some n)) ∧ Locals tab mem l

variable {m m' : Nat → Nat} {ks : Stack} {l : Scope} {tab : Table}

theorem Saved.frame (h : Saved m ks) (keep : ∀ i, 10000 ≤ i → i < sp ks → m' i = m i) :
    Saved m' ks := by
  induction ks with
  | nil => trivial
  | cons k ks ih =>
    rw [sp_cons] at keep
    obtain ⟨f,rest⟩ := h
    have lo : 10000 ≤ sp ks := Nat.le_add_right _ _
    exact ⟨⟨(keep _ lo (by omega)).trans f.kind,
      (keep _ (by omega) (by omega)).trans f.peak,
      (keep _ (by omega) (by omega)).trans f.arg,
      (keep _ (by omega) (by omega)).trans f.op⟩,
      ih rest fun i low high => keep i low (by omega)⟩

theorem Locals.frame (h : Locals tab m l) (keep : ∀ i, 20000 ≤ i → i < top l → m' i = m i) :
    Locals tab m' l := by
  induction l with
  | nil => trivial
  | cons x l ih =>
    rw [top_cons] at keep
    obtain ⟨f,rest⟩ := h
    refine ⟨?_,ih rest fun i low high => keep i low (by omega)⟩
    rw [keep (top l) (Nat.le_add_right _ _) (by omega)]
    exact f

variable {p : Cursor} {s u : St} {a b : NamedScalar.Expr 23 true}

/-- Eliminate the common invalid-on-inequality guard. -/
theorem required (ok : Success (.branch ⟨a,.ne,b⟩ Label.invalid.bytes :: p) s u)
    (dirty : s.mem 524286 ≠ 0) : a.eval s = b.eval s ∧ Success p s u := by
  by_cases eq : a.eval s = b.eval s
  · exact ⟨eq,ok.after (.no (decide_eq_false (not_not_intro eq)) .refl)⟩
  · exact False.elim ((ok.after (q := B.invalid) (.yes (decide_eq_true eq) .refl)).invalid dirty)

theorem shallow (ok : Success (.branch ⟨a,.gt,b⟩ Label.deep.bytes :: p) s u) :
    a.eval s ≤ b.eval s ∧ Success p s u := by
  by_cases bad : a.eval s > b.eval s
  · exact False.elim (ok.after (q := B.deep) (.yes (decide_eq_true bad) .refl)).deep
  · exact ⟨Nat.le_of_not_gt bad,ok.after (.no (decide_eq_false bad) .refl)⟩

/-- The guest checks the budget at `returned`, not after every pair.
Each pending level can account for one atom, up to 128 further atoms
and 128 applications, and one open. This slack still separates all
unpublished writes from the token triples, even in hosted mode. -/
def allowance (mode : TermKernel.Mode) (ks : Stack) := mode.limit + 260 * ks.length

theorem allowance_next (mode : TermKernel.Mode) (k : Slot) (ks : Stack) :
    allowance mode (k :: ks) = allowance mode ks + 260 := by
  simp only [allowance,List.length_cons]; omega

theorem allowance_safe {mode : TermKernel.Mode} {n : Nat} (depth : sp ks ≤ 10516)
    (h : n ≤ allowance mode ks + 260) : n ≤ 600000 := by
  have limit : mode.limit ≤ 524288 := by cases mode <;> decide
  unfold sp at depth
  unfold allowance at h
  omega

private theorem same_slot (s : St) (p q : Nat) :
    setReg (setReg s R.slot p) R.slot q = setReg s R.slot q := by
  apply NamedScalar.State.ext
  · funext r; by_cases e : r = R.slot <;> simp [setReg,e]
  · rfl

def found (s : St) (p : Nat) :=
  setReg (setReg (setReg s R.slot p) R.tag 1) R.val (s.regs R.scope - p)

/-- The concrete, decreasing `lookup` loop. A hit is the nearest binder,
including shifts past anonymous arrows. A miss really reaches `global`. -/
theorem lookup {name : Bytes} (live : tab.valid name) (value : s.regs R.val = tab.addr name)
    (locals : Locals tab s.mem l)
    (ok : Success B.lookup (setReg s R.slot (top l)) u) :
    match l.idxOf? (some name) with
    | some i => Success B.write_atom (found s (top l - (i+1))) u
    | none => Success B.globalVar (setReg s R.slot 20000) u := by
  induction l with
  | nil => exact ok.after (.yes (decide_eq_true (Eq.refl 20000)) .refl)
  | cons x l ih =>
    obtain ⟨read,rest⟩ := locals
    have nz : top (x :: l) ≠ 20000 := by rw [top_cons]; unfold top; omega
    have down : setReg (setReg s R.slot (top (x :: l))) R.slot (top (x :: l) - 1) =
        setReg s R.slot (top l) := by rw [same_slot, top_cons, Nat.add_sub_cancel]
    have eq : s.mem (top l) = s.regs R.val ↔ x = some name := by rw [value]; exact read _ live
    rw [List.idxOf?_cons]
    by_cases hit : x = some name
    · have path : Run B.lookup (setReg s R.slot (top (x :: l))) B.write_atom (found s (top l)) := by
        refine .no (decide_eq_false nz) (.assign ?_)
        change Run _ (setReg (setReg s R.slot (top (x :: l))) R.slot (top (x :: l) - 1)) _ _
        rw [down]
        exact .no (decide_eq_false (not_not_intro (eq.mpr hit))) (.assign (.assign (.jump .refl)))
      simpa [hit] using ok.after path
    · have path : Run B.lookup (setReg s R.slot (top (x :: l))) B.lookup (setReg s R.slot (top l)) := by
        refine .no (decide_eq_false nz) (.assign ?_)
        change Run _ (setReg (setReg s R.slot (top (x :: l))) R.slot (top (x :: l) - 1)) _ _
        rw [down]
        exact .yes (decide_eq_true (mt eq.mp hit)) .refl
      have tail := ih rest (ok.after path)
      cases h : l.idxOf? (some name) <;> simp [hit,h] at tail ⊢ <;> exact tail

end FormLang.Stage2.TermParserGuest.Grammar
