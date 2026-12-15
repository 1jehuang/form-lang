import FormLang.Hardware.Avx2Logic

/-!
Four independent 64-bit integer lanes, with lane zero at the lowest word
address. Operands are already resolved. Addresses count 64-bit words (not
bytes) and do not wrap. RAM is the Form data window with the UART page
excluded, as in `Stage2.NativeMapping.Mapped`. `some w` denotes an available
read/write word. Each transfer checks all four words before acting, with no
additional 256-bit alignment requirement. `none` rejects the instruction or
block, not a model of trap delivery or of rollback on physical hardware.

The x86 links below concern the existing YMM register projection under the
preconditions of `Hardware.RegisterFile` and `Hardware.Avx2Logic`. In
particular, multiplication and masked shifts are language operations, not
claims of single-instruction AVX2 lowering. No timing or concurrency model.
-/
namespace FormLang.Simd
open Hardware

abbrev Word := RegisterFile.Word
abbrev Reg := RegisterFile.Reg
abbrev Lane := Fin 4
abbrev Vec := RegisterFile.Ymm
abbrev Regs := RegisterFile.Vectors
abbrev Mem := Nat → Option Word

inductive Bin where
  | add | sub | mul | band | bor | bxor | shl | shr
  deriving DecidableEq, Repr

/-- Arithmetic is modulo 2^64. Both shifts are logical and use the low six
bits of the count in the corresponding lane. -/
def Bin.eval (op : Bin) (a b : Word) : Word :=
  match op with
  | .add => a + b
  | .sub => a - b
  | .mul => a * b
  | .band => a &&& b
  | .bor => a ||| b
  | .bxor => a ^^^ b
  | .shl => a <<< (b.toNat % 64)
  | .shr => a >>> (b.toNat % 64)

def Bin.evalVec (op : Bin) (a b : Vec) : Vec := fun i => op.eval (a i) (b i)

@[simp] theorem Bin.evalVec_lane (op : Bin) (a b : Vec) (i : Lane) :
    op.evalVec a b i = op.eval (a i) (b i) := rfl

/-- The scalar RAM predicate, separate from availability of the word in `m`. -/
abbrev Ram (a : Nat) : Prop := a < 0x1000000 ∧ (a < 0x1000 ∨ 0x1200 ≤ a)

def Mapped (m : Mem) (base : Nat) : Prop :=
  ∀ i : Lane, Ram (base + i.val) ∧ (m (base + i.val)).isSome = true

instance (m : Mem) (base : Nat) : Decidable (Mapped m base) := by
  unfold Mapped Ram
  infer_instance

def readVec (m : Mem) (base : Nat) (h : Mapped m base) : Vec :=
  fun i => (m (base + i.val)).get (h i).2

/-- Update the four consecutive words without allocating any missing words. -/
def writeVec (m : Mem) (base : Nat) (v : Vec) : Mem := fun a =>
  if h : base ≤ a ∧ a < base + 4 then
    (m a).map fun _ => v ⟨a - base, by omega⟩
  else m a

structure State where
  regs : Regs
  mem : Mem

def State.set (s : State) (d : Reg) (v : Vec) : State :=
  { s with regs := RegisterFile.put s.regs d v }

inductive Instr where
  | bin (op : Bin) (dst a b : Reg)
  | mov (dst src : Reg)
  | not (dst src : Reg)
  | splat (dst : Reg) (value : Word)
  | load (dst : Reg) (base : Nat)
  | store (base : Nat) (src : Reg)
  deriving DecidableEq, Repr

def Instr.Valid (i : Instr) (m : Mem) : Prop :=
  match i with
  | .load _ p | .store p _ => Mapped m p
  | _ => True

instance (i : Instr) (m : Mem) : Decidable (i.Valid m) := by
  cases i <;> simp only [Instr.Valid] <;> infer_instance

/-- Read all sources before committing the single destination. -/
def exec (s : State) : (i : Instr) → i.Valid s.mem → State
  | .bin op d a b, _ => s.set d (op.evalVec (s.regs a) (s.regs b))
  | .mov d a, _ => s.set d (s.regs a)
  | .not d a, _ => s.set d (fun j => ~~~(s.regs a j))
  | .splat d w, _ => s.set d (fun _ => w)
  | .load d p, h => s.set d (readVec s.mem p h)
  | .store p a, _ => { s with mem := writeVec s.mem p (s.regs a) }

def step (s : State) (i : Instr) : Option State :=
  if h : i.Valid s.mem then some (exec s i h) else none

def run (s : State) (block : List Instr) : Option State := block.foldlM step s

/-! ## Four-word transfer contracts -/

/-- Neither the UART hole nor the upper limit may be crossed by any lane. -/
theorem mapped_iff (m : Mem) (p : Nat) : Mapped m p ↔
    (p + 4 ≤ 0x1000 ∨ (0x1200 ≤ p ∧ p + 4 ≤ 0x1000000)) ∧
    ∀ i : Lane, (m (p + i.val)).isSome = true := by
  constructor
  · intro h
    have lo : Ram p := (h 0).1
    have hi : Ram (p + 3) := (h 3).1
    unfold Ram at lo hi
    exact ⟨by omega, fun i => (h i).2⟩
  · rintro ⟨hp, hm⟩ i
    exact ⟨by unfold Ram; omega, hm i⟩

theorem readVec_lane (m : Mem) (p : Nat) (h : Mapped m p) (i : Lane) :
    some (readVec m p h i) = m (p + i.val) := Option.some_get (h i).2

theorem writeVec_lane (m : Mem) (p : Nat) (v : Vec) (h : Mapped m p) (i : Lane) :
    writeVec m p v (p + i.val) = some (v i) := by
  rw [writeVec, dite_eq_left (by omega), ← Option.some_get (h i).2, Option.map_some]
  simp

theorem writeVec_frame (m : Mem) (p : Nat) (v : Vec) (a : Nat)
    (h : ¬ (p ≤ a ∧ a < p + 4)) : writeVec m p v a = m a := dite_eq_right h

@[simp] theorem writeVec_isSome (m : Mem) (p : Nat) (v : Vec) (a : Nat) :
    (writeVec m p v a).isSome = (m a).isSome := by
  unfold writeVec
  split <;> simp

theorem read_write (m : Mem) (p : Nat) (v : Vec) (h : Mapped m p)
    (hw : Mapped (writeVec m p v) p) : readVec (writeVec m p v) p hw = v := by
  funext i
  exact Option.some.inj ((readVec_lane _ _ hw i).trans (writeVec_lane _ _ _ h i))

theorem write_read (m : Mem) (p : Nat) (h : Mapped m p) :
    writeVec m p (readVec m p h) = m := by
  funext a
  by_cases ha : p ≤ a ∧ a < p + 4
  · let i : Lane := ⟨a - p, by omega⟩
    have he : p + i.val = a := by change p + (a - p) = a; omega
    rw [← he, writeVec_lane _ _ _ h, readVec_lane]
  · exact writeVec_frame _ _ _ _ ha

/-! ## Single-instruction effects -/

theorem step_eq_none {s : State} {i : Instr} : step s i = none ↔ ¬ i.Valid s.mem := by
  unfold step
  split <;> simp_all

theorem step_eq_some {s t : State} {i : Instr} :
    step s i = some t ↔ ∃ h : i.Valid s.mem, exec s i h = t := by
  unfold step
  split <;> simp_all

theorem step_load (s : State) (d : Reg) (p : Nat) (h : Mapped s.mem p) :
    step s (.load d p) = some (s.set d (readVec s.mem p h)) :=
  step_eq_some.mpr ⟨h, rfl⟩

theorem step_store (s : State) (p : Nat) (a : Reg) (h : Mapped s.mem p) :
    step s (.store p a) = some { s with mem := writeVec s.mem p (s.regs a) } :=
  step_eq_some.mpr ⟨h, rfl⟩

/-- No distinctness conditions: all three register numbers may coincide. -/
theorem bin_lane (s : State) (op : Bin) (d a b : Reg) (i : Lane) :
    (step s (.bin op d a b)).map (fun t => t.regs d i) =
      some (op.eval (s.regs a i) (s.regs b i)) := by
  simp [step, Instr.Valid, exec, State.set]

theorem bin_alias (s : State) (op : Bin) (d a : Reg) (i : Lane) :
    (step s (.bin op d d a)).map (fun t => t.regs d i) =
      some (op.eval (s.regs d i) (s.regs a i)) ∧
    (step s (.bin op d a d)).map (fun t => t.regs d i) =
      some (op.eval (s.regs a i) (s.regs d i)) := ⟨bin_lane .., bin_lane ..⟩

theorem mov_lane (s : State) (d a : Reg) (i : Lane) :
    (step s (.mov d a)).map (fun t => t.regs d i) = some (s.regs a i) := by
  simp [step, Instr.Valid, exec, State.set]

theorem not_lane (s : State) (d a : Reg) (i : Lane) :
    (step s (.not d a)).map (fun t => t.regs d i) = some (~~~(s.regs a i)) := by
  simp [step, Instr.Valid, exec, State.set]

theorem splat_lane (s : State) (d : Reg) (w : Word) (i : Lane) :
    (step s (.splat d w)).map (fun t => t.regs d i) = some w := by
  simp [step, Instr.Valid, exec, State.set]

theorem load_lane (s : State) (d : Reg) (p : Nat) (h : Mapped s.mem p) (i : Lane) :
    (step s (.load d p)).map (fun t => t.regs d i) = s.mem (p + i.val) := by
  simp [step_load s d p h, State.set, readVec_lane]

theorem store_lane (s : State) (p : Nat) (a : Reg) (h : Mapped s.mem p) (i : Lane) :
    (step s (.store p a)).bind (fun t => t.mem (p + i.val)) = some (s.regs a i) := by
  rw [step_store s p a h, Option.bind_some]
  exact writeVec_lane _ _ _ h i

def Instr.dst? : Instr → Option Reg
  | .bin _ d .. | .mov d _ | .not d _ | .splat d _ | .load d _ => some d
  | .store .. => none

def Instr.Writes (i : Instr) (a : Nat) : Prop :=
  match i with
  | .store p _ => p ≤ a ∧ a < p + 4
  | _ => False

theorem step_reg_frame {s t : State} {i : Instr} (h : step s i = some t)
    (r : Reg) (hr : some r ≠ i.dst?) : t.regs r = s.regs r := by
  obtain ⟨hv, rfl⟩ := step_eq_some.mp h
  cases i <;> simp [Instr.dst?, exec, State.set] at hr ⊢ <;> simp [hr]

theorem step_mem_frame {s t : State} {i : Instr} (h : step s i = some t)
    (a : Nat) (ha : ¬ i.Writes a) : t.mem a = s.mem a := by
  obtain ⟨hv, rfl⟩ := step_eq_some.mp h
  cases i <;> first | rfl | exact writeVec_frame _ _ _ _ ha

@[simp] theorem mapped_write {m : Mem} {p q : Nat} {v : Vec} :
    Mapped (writeVec m p v) q ↔ Mapped m q := by simp [Mapped]

/-- Stores change contents but not the domain of any later access. -/
theorem valid_exec (s : State) (i j : Instr) (h : i.Valid s.mem) :
    j.Valid (exec s i h).mem ↔ j.Valid s.mem := by
  cases i <;> cases j <;> simp [Instr.Valid, exec, State.set]

@[simp] theorem run_nil (s : State) : run s [] = some s := rfl

theorem run_cons (s : State) (i : Instr) (is : List Instr) :
    run s (i :: is) = (step s i).bind fun t => run t is := rfl

theorem run_append (s : State) (xs ys : List Instr) :
    run s (xs ++ ys) = (run s xs).bind fun t => run t ys := by
  induction xs generalizing s with
  | nil => rfl
  | cons i xs ih => simp [run_cons, ih, Option.bind_assoc]

theorem run_success_iff (s : State) (block : List Instr) :
    (run s block).isSome = true ↔ ∀ i ∈ block, i.Valid s.mem := by
  induction block generalizing s with
  | nil => simp
  | cons i is ih =>
    rw [run_cons, List.forall_mem_cons, step]
    split
    · rename_i h; simp [ih, valid_exec, h]
    · rename_i h; simp [h]

theorem store_load (s : State) (p : Nat) (src dst : Reg) (h : Mapped s.mem p) :
    run s [.store p src, .load dst p] = some
      { s.set dst (s.regs src) with mem := writeVec s.mem p (s.regs src) } := by
  rw [run_cons, step_store s p src h, Option.bind_some, run_cons,
    step_load _ _ _ (mapped_write.mpr h), Option.bind_some, run_nil, read_write _ _ _ h]
  rfl

theorem load_store (s : State) (p : Nat) (dst : Reg) (h : Mapped s.mem p) :
    run s [.load dst p, .store p dst] = some (s.set dst (readVec s.mem p h)) := by
  rw [run_cons, step_load s dst p h, Option.bind_some, run_cons,
    step_store (s.set dst (readVec s.mem p h)) p dst h]
  simp [State.set, write_read]

/-! ## Existing register-only x86 contracts -/

theorem step_vpaddq256 (s : State) (d a b : Reg) :
    step s (.bin .add d a b) = some {s with regs := RegisterFile.vpaddq256 s.regs d a b} := by
  exact step_eq_some.mpr ⟨trivial, rfl⟩

def Bin.avx2Gate : Bin → Option Avx2Logic.Gate
  | .band => some .band
  | .bor => some .bor
  | .bxor => some .bxor
  | _ => none

theorem execute_avx2_logic (s : State) (f : Avx2Logic.Features) (op : Bin)
    (d a b : Reg) {g} (supported : op.avx2Gate = some g) (enabled : Avx2Logic.enabled f) :
    Avx2Logic.execute f s.regs (Avx2Logic.encode ⟨g,d,a,b⟩) =
      (step s (.bin op d a b)).map State.regs := by
  rw [Avx2Logic.execute_encoded, ite_eq_left enabled]
  cases op <;> simp [Bin.avx2Gate] at supported <;> subst g <;> rfl

end FormLang.Simd
