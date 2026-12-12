import FormLang.Sys.Exec

/-!
# Verified binary encoding and loading

Instructions are encoded as fixed-width records of four machine words
(`opcode, a, b, c`), with signed jump offsets as (sign, magnitude). A program
image is the concatenation of its records.

* `decode_encode`: decoding an encoded program gives back exactly the program
  (the assembler is a verified inverse of the disassembler).
* `fetchW_load`: a machine that fetches instruction `pc` by decoding the four
  words at `base + 4 * pc` of memory sees exactly `fetch C pc`.
* `StepsF.of_steps`: hence every ISA run of `C`, including its exact cost, is a
  run of the machine executing from the loaded binary image. Combined with
  `compile_correct`, source cost = machine cost from the bytes in memory.
-/

set_option linter.deprecated false

namespace FormLang.Isa

def encInt (d : Int) : Nat × Nat := if 0 ≤ d then (0, d.toNat) else (1, (-d).toNat)
def decInt (s m : Nat) : Int := if s = 0 then (m : Int) else -(m : Int)

theorem decInt_encInt (d : Int) : decInt (encInt d).1 (encInt d).2 = d := by
  unfold encInt decInt; split <;> simp <;> omega

def encSW : SW → Nat | .b1 => 0 | .b2 => 1 | .b4 => 2
def decSW : Nat → Option SW | 0 => some .b1 | 1 => some .b2 | 2 => some .b4 | _ => none

def encode : Instr → List Nat
  | .basic (.li rd n) => [0, rd, n, 0]
  | .basic (.add rd a b) => [1, rd, a, b]
  | .basic (.sub rd a b) => [2, rd, a, b]
  | .basic (.ld rd ra) => [3, rd, ra, 0]
  | .basic (.st ra rs) => [4, ra, rs, 0]
  | .basic .fence => [5, 0, 0, 0]
  | .basic (.ldw k rd ra) => [8, rd, ra, encSW k]
  | .basic (.stw k ra rs) => [9, ra, rs, encSW k]
  | .bz r d => [6, r, (encInt d).1, (encInt d).2]
  | .jmp d => [7, (encInt d).1, (encInt d).2, 0]

def decode1 (op a b c : Nat) : Option Instr :=
  match op with
  | 0 => some (.basic (.li a b))
  | 1 => some (.basic (.add a b c))
  | 2 => some (.basic (.sub a b c))
  | 3 => some (.basic (.ld a b))
  | 4 => some (.basic (.st a b))
  | 5 => some (.basic .fence)
  | 6 => some (.bz a (decInt b c))
  | 7 => some (.jmp (decInt a b))
  | 8 => (decSW c).map fun k => .basic (.ldw k a b)
  | 9 => (decSW c).map fun k => .basic (.stw k a b)
  | _ => none

theorem decode1_encode (i : Instr) :
    decode1 ((encode i)[0]!) ((encode i)[1]!) ((encode i)[2]!) ((encode i)[3]!) = some i := by
  rcases i with (b | ⟨r, d⟩ | d)
  · cases b <;> (try rename_i k _ _; cases k) <;> rfl
  · simp [encode, decode1, decInt_encInt]
  · simp [encode, decode1, decInt_encInt]

theorem encode_length (i : Instr) : (encode i).length = 4 := by
  rcases i with (b | _ | _) <;> (try cases b) <;> rfl

/-- The binary image of a program. -/
def assemble (C : List Instr) : List Nat := C.flatMap encode

def decodeAll : List Nat → Option (List Instr)
  | op :: a :: b :: c :: rest => do
    let i ← decode1 op a b c
    let is ← decodeAll rest
    return i :: is
  | [] => some []
  | _ => none

theorem encode_eq (i : Instr) : ∃ op a b c, encode i = [op, a, b, c] := by
  rcases i with (b | _ | _) <;> (try cases b) <;> exact ⟨_, _, _, _, rfl⟩

/-- **Assembler correctness**: decoding the image recovers the program exactly. -/
theorem decode_assemble : ∀ C : List Instr, decodeAll (assemble C) = some C
  | [] => rfl
  | i :: C => by
    obtain ⟨op, a, b, c, he⟩ := encode_eq i
    have hd := decode1_encode i
    rw [he] at hd
    simp only [assemble, List.flatMap_cons, he] at *
    simp only [List.cons_append, List.nil_append, decodeAll]
    simp at hd
    rw [hd]
    have := decode_assemble C
    simp only [assemble] at this
    simp [this]

/-! ## Fetching from memory -/

/-- Load an image into memory at `base`. -/
def loadImg (mem : Nat → Nat) (base : Nat) (img : List Nat) : Nat → Nat :=
  fun a => if base ≤ a ∧ a < base + img.length then img[a - base]! else mem a

/-- The machine's fetch: decode the 4-word record of instruction `pc`. -/
def fetchW (mem : Nat → Nat) (base len : Nat) (pc : Int) : Option Instr :=
  if 0 ≤ pc ∧ pc.toNat < len then
    let a := base + 4 * pc.toNat
    decode1 (mem a) (mem (a + 1)) (mem (a + 2)) (mem (a + 3))
  else none

theorem assemble_get (C : List Instr) (k j : Nat) (hk : k < C.length) (hj : j < 4) :
    (assemble C)[4 * k + j]! = (encode C[k])[j]! := by
  induction C generalizing k with
  | nil => simp at hk
  | cons i C ih =>
    obtain ⟨op, a, b, c, he⟩ := encode_eq i
    cases k with
    | zero =>
      simp only [assemble, List.flatMap_cons, he, Nat.mul_zero, Nat.zero_add, List.getElem_cons_zero]
      rcases j with _ | _ | _ | _ | j <;> first | rfl | omega
    | succ k =>
      have h := ih k (by simp at hk; omega)
      simp only [assemble] at h
      simp only [assemble, List.flatMap_cons, he, List.getElem_cons_succ]
      have : 4 * (k + 1) + j = (4 * k + j) + 4 := by omega
      rw [this]
      simpa using h

theorem assemble_length (C : List Instr) : (assemble C).length = 4 * C.length := by
  induction C with
  | nil => rfl
  | cons i C ih =>
    simp [assemble, encode_length] at *; rw [ih]; omega

/-- **Loader correctness**: fetching from the loaded image is exactly `fetch C`. -/
theorem fetchW_load (mem : Nat → Nat) (base : Nat) (C : List Instr) (pc : Int) :
    fetchW (loadImg mem base (assemble C)) base C.length pc = fetch C pc := by
  unfold fetchW fetch
  by_cases h0 : 0 ≤ pc
  · by_cases hl : pc.toNat < C.length
    · simp only [h0, hl, and_self, if_true]
      have L := assemble_length C
      have g : ∀ j, j < 4 → loadImg mem base (assemble C) (base + 4 * pc.toNat + j)
          = (encode C[pc.toNat])[j]! := by
        intro j hj
        unfold loadImg
        rw [if_pos (by omega)]
        have : base + 4 * pc.toNat + j - base = 4 * pc.toNat + j := by omega
        rw [this, assemble_get C _ _ hl hj]
      have g0 := g 0 (by omega); have g1 := g 1 (by omega)
      have g2 := g 2 (by omega); have g3 := g 3 (by omega)
      simp only [Nat.add_zero] at g0
      rw [g0, g1, g2, g3, decode1_encode]
      simp [hl]
    · simp only [h0, hl, and_false, if_false, if_true]
      simp; omega
  · simp [h0]

/-! ## Execution from any fetch function -/

inductive StepsF (fe : Int → Option Instr) : Int → MSt → Int → MSt → Cost Res → Prop where
  | refl {pc s} : StepsF fe pc s pc s 0
  | step {pc s i pc' s' c pc'' s'' c'} :
      fe pc = some i → stepI i pc s = (pc', s', c) →
      StepsF fe pc' s' pc'' s'' c' → StepsF fe pc s pc'' s'' (c + c')

theorem StepsF.of_steps {C : List Instr} {fe : Int → Option Instr} (hf : ∀ pc, fe pc = fetch C pc)
    {a b : Int} {s s' : MSt} {c : Cost Res} (h : Steps C a s b s' c) : StepsF fe a s b s' c := by
  induction h with
  | refl => exact .refl
  | step h1 h2 _ ih => exact .step (by rw [hf]; exact h1) h2 ih

/-- **Source to bytes, exactly.** A source run is a run of the machine that
fetches and decodes the assembled binary from memory, with the same final state
and exactly the same cost vector. Instruction memory is separate from data memory (a
Harvard layout), so stores never modify the image. -/
theorem source_to_binary {s : Stmt} {st st' : MSt} {c : Cost Res} (h : Eval s st st' c)
    (base : Nat) :
    StepsF (fetchW (loadImg st.mem base (assemble (compile s))) base (compile s).length)
      0 st (compile s).length st' c :=
  StepsF.of_steps (fetchW_load _ _ _) (compile_run h)

end FormLang.Isa
