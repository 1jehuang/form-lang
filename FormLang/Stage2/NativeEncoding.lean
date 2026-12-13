import FormLang.Stage2.SysCodegen
import FormLang.Backend.Rv64

/-!
# Arithmetic RV64 encoding in Sys

This stage constructs native words from runtime fields. Lean chooses the field
layout, but does not precompute the words. Registers 7 and 8 are the accumulator
and scratch. Source fields must not alias these two registers.
-/

namespace FormLang.Stage2.NativeEncoding
open Isa
open SysCodegen

private def li (r n : Nat) := Sys.setImm (Sys.arg r) n
private def add (d a b : Nat) := Sys.setAdd (Sys.arg d) (Sys.arg a) (Sys.arg b)
local infixr:30 " >>> " => thenBlock

/-- Runtime multiplication by a compile-time power of two. -/
def double : Nat → Sys.Sys Unit
  | 0 => Sys.emit .skip
  | n + 1 => double n >>> add 8 8 8

def doubleStmt : Nat → Stmt
  | 0 => .skip
  | n + 1 => .seq (doubleStmt n) (.basic (.add 8 8 8))

theorem double_code (n : Nat) : Emits (double n) (doubleStmt n) := by
  induction n with
  | zero => exact emit_ok _
  | succ n ih => exact seq_ok ih (emit_ok _)

theorem double_run (n : Nat) (st : MSt) :
    srun (doubleStmt n) st =
      {st with regs := upd st.regs 8 (st.regs 8 * 2^n)} := by
  induction n with
  | zero =>
    simp only [doubleStmt, srun, Nat.pow_zero, Nat.mul_one]
    have h : upd st.regs 8 (st.regs 8) = st.regs := by
      funext r
      by_cases hr : r = 8 <;> simp [upd, hr]
    rw [h]
  | succ n ih =>
    simp only [doubleStmt, srun, ih, execB, upd, ↓reduceIte]
    congr 1
    funext r
    by_cases h : r = 8
    · subst r
      simp [Nat.pow_succ, Nat.mul_add, Nat.mul_two]
    · simp [h]

/-- Add a biased runtime field to the native word at its specified bit offset. -/
def field (src shift bias : Nat) : Sys.Sys Unit :=
  li 8 bias >>> add 8 src 8 >>> double shift >>> add 7 7 8

def fieldStmt (src shift bias : Nat) : Stmt :=
  .seq (.basic (.li 8 bias))
    (.seq (.basic (.add 8 src 8))
      (.seq (doubleStmt shift) (.basic (.add 7 7 8))))

theorem field_code (src shift bias : Nat) :
    Emits (field src shift bias) (fieldStmt src shift bias) :=
  seq_ok (emit_ok _) (seq_ok (emit_ok _) (seq_ok (double_code _) (emit_ok _)))

/-- Every runtime field value is encoded, not just a fixed compiler fixture. -/
theorem field_run (src shift bias : Nat) (h8 : src ≠ 8) (st : MSt) :
    (srun (fieldStmt src shift bias) st).regs 7 =
      st.regs 7 + (st.regs src + bias) * 2^shift := by
  simp [fieldStmt, srun, execB, double_run, upd, h8]

theorem field_frame (src shift bias r : Nat) (h7 : r ≠ 7) (h8 : r ≠ 8) (st : MSt) :
    (srun (fieldStmt src shift bias) st).regs r = st.regs r := by
  simp [fieldStmt, srun, execB, double_run, upd, h7, h8]

/-- Three runtime fields, with fixed format bits. This serves R, I and S formats. -/
def pack (base sa sb sc ba bb bc : Nat) : Sys.Sys Unit :=
  li 7 base >>> field 4 sa ba >>> field 5 sb bb >>> field 6 sc bc

def packStmt (base sa sb sc ba bb bc : Nat) : Stmt :=
  .seq (.basic (.li 7 base))
    (.seq (fieldStmt 4 sa ba)
      (.seq (fieldStmt 5 sb bb) (fieldStmt 6 sc bc)))

theorem pack_code (base sa sb sc ba bb bc : Nat) :
    Emits (pack base sa sb sc ba bb bc) (packStmt base sa sb sc ba bb bc) :=
  seq_ok (emit_ok _) (seq_ok (field_code ..) (seq_ok (field_code ..) (field_code ..)))

theorem pack_gen (base sa sb sc ba bb bc alloc : Nat) :
    Sys.gen (pack base sa sb sc ba bb bc) alloc = packStmt base sa sb sc ba bb bc :=
  emits_gen (pack_code ..) alloc

/-- General arithmetic encoding contract, independent of the register values. -/
theorem pack_run (base sa sb sc ba bb bc : Nat) (st : MSt) :
    (srun (packStmt base sa sb sc ba bb bc) st).regs 7 =
      base + (st.regs 4 + ba) * 2^sa + (st.regs 5 + bb) * 2^sb +
        (st.regs 6 + bc) * 2^sc := by
  simp [packStmt, fieldStmt, srun, execB, double_run, upd]

/-- The arithmetic encoder really executes on the Form ISA at its exact cost. -/
theorem pack_exec (base sa sb sc ba bb bc : Nat) (st : MSt) :
    Steps (compile (Sys.gen (pack base sa sb sc ba bb bc))) 0 st
      (compile (Sys.gen (pack base sa sb sc ba bb bc))).length
      (srun (packStmt base sa sb sc ba bb bc) st)
      (scost (packStmt base sa sb sc ba bb bc)) := by
  rw [pack_gen]
  apply compile_run
  apply straight_eval
  simp [packStmt, fieldStmt, Straight]
  have hd : ∀ n, Straight (doubleStmt n) = true := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => simp [doubleStmt, Straight, ih]
  simp [hd]

/-- A runtime field descriptor: source register, bit offset, additive bias. -/
abbrev Field := Nat × Nat × Nat

def fields : List Field → Sys.Sys Unit
  | [] => Sys.emit .skip
  | (src, shift, bias) :: rest => field src shift bias >>> fields rest

def fieldsStmt : List Field → Stmt
  | [] => .skip
  | (src, shift, bias) :: rest => .seq (fieldStmt src shift bias) (fieldsStmt rest)

def value (st : MSt) : List Field → Nat
  | [] => 0
  | (src, shift, bias) :: fs => 2^shift * (st.regs src + bias) + value st fs

def Valid (fs : List Field) : Prop := ∀ f ∈ fs, f.1 ≠ 7 ∧ f.1 ≠ 8

theorem fields_code (fs : List Field) : Emits (fields fs) (fieldsStmt fs) := by
  induction fs with
  | nil => exact emit_ok _
  | cons f fs ih => rcases f with ⟨src, shift, bias⟩; exact seq_ok (field_code ..) ih

theorem value_frame (fs : List Field) (hv : Valid fs) (src shift bias : Nat) (st : MSt) :
    value (srun (fieldStmt src shift bias) st) fs = value st fs := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    rcases f with ⟨r, s, b⟩
    have hr := hv (r,s,b) (by simp)
    have ht : Valid fs := fun f hf => hv f (List.mem_cons_of_mem _ hf)
    simp only [value, field_frame src shift bias r hr.1 hr.2, ih ht]

theorem fields_run (fs : List Field) (hv : Valid fs) (st : MSt) :
    (srun (fieldsStmt fs) st).regs 7 = st.regs 7 + value st fs := by
  induction fs generalizing st with
  | nil => simp [fieldsStmt, srun, value]
  | cons f fs ih =>
    rcases f with ⟨src, shift, bias⟩
    have ht : Valid fs := fun f hf => hv f (List.mem_cons_of_mem _ hf)
    have hs : src ≠ 8 := (hv (src, shift, bias) (by simp)).2
    simp only [fieldsStmt, srun, ih ht, value_frame fs ht, field_run src shift bias hs]
    simp [value, Nat.add_assoc, Nat.mul_comm]

/-- General native word constructor. The layout is static, all fields are runtime values. -/
def word (base : Nat) (fs : List Field) : Sys.Sys Unit := li 7 base >>> fields fs

def wordStmt (base : Nat) (fs : List Field) : Stmt :=
  .seq (.basic (.li 7 base)) (fieldsStmt fs)

theorem word_code (base : Nat) (fs : List Field) : Emits (word base fs) (wordStmt base fs) :=
  seq_ok (emit_ok _) (fields_code _)

theorem word_gen (base : Nat) (fs : List Field) (alloc : Nat) :
    Sys.gen (word base fs) alloc = wordStmt base fs := emits_gen (word_code ..) _

theorem word_run (base : Nat) (fs : List Field) (hv : Valid fs) (st : MSt) :
    (srun (wordStmt base fs) st).regs 7 = base + value st fs := by
  simp only [wordStmt, srun, fields_run fs hv, execB]
  have hv' : value {st with regs := upd st.regs 7 base} fs = value st fs := by
    induction fs with
    | nil => rfl
    | cons f fs ih =>
      rcases f with ⟨r, s, b⟩
      have hr := hv (r,s,b) (by simp)
      have ht : Valid fs := fun f hf => hv f (List.mem_cons_of_mem _ hf)
      simp [value, upd, hr.1, ih ht]
  simp [upd, hv']

theorem fields_straight (fs : List Field) : Straight (fieldsStmt fs) = true := by
  have hd : ∀ n, Straight (doubleStmt n) = true := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => simp [doubleStmt, Straight, ih]
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    rcases f with ⟨src, shift, bias⟩
    simp [fieldsStmt, fieldStmt, Straight, hd, ih]

/-- Exact ISA execution, not merely a statement-generation theorem. -/
theorem word_exec (base : Nat) (fs : List Field) (st : MSt) :
    Steps (compile (Sys.gen (word base fs))) 0 st
      (compile (Sys.gen (word base fs))).length
      (srun (wordStmt base fs) st) (scost (wordStmt base fs)) := by
  rw [word_gen]
  exact compile_run (straight_eval _ (by simp [wordStmt, Straight, fields_straight]) st)

end FormLang.Stage2.NativeEncoding
