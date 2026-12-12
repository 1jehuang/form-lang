import FormLang.Cost

/-!
# A small ISA with exact per-instruction costs

Registers and memory are `Nat → Nat`. Code is a flat list of instructions with
a program counter and relative jumps, as on real hardware. Every instruction
reports its exact resource vector: instructions retired, loads, stores, branches.

* `Steps`: multi-step execution accumulating exact cost.
* `Steps.shift`: code runs the same inside any larger code image (linking).
* `Steps.det`: execution to a halting pc is deterministic in state and cost.
-/

set_option linter.deprecated false

namespace FormLang.Isa

/-- `flush`: ordering fences / TLB-coherence flushes (the `sfence` in `snapshot`). -/
inductive Res | instr | load | store | branch | flush deriving DecidableEq

def mk (i l s b : Nat) (f : Nat := 0) : Cost Res :=
  ⟨fun | .instr => i | .load => l | .store => s | .branch => b | .flush => f⟩

/-- Sub-word access width: 1, 2 or 4 bytes. -/
inductive SW | b1 | b2 | b4 deriving DecidableEq, Repr

def SW.bytes : SW → Nat | .b1 => 1 | .b2 => 2 | .b4 => 4

/-- Bytes `[o, o + k)` of the little-endian word `w`. -/
def getB (w o k : Nat) : Nat := w / 256 ^ o % 256 ^ k

/-- `w` with bytes `[o, o + k)` replaced by the low `k` bytes of `v`. -/
def putB (w o k v : Nat) : Nat := w - getB w o k * 256 ^ o + v % 256 ^ k * 256 ^ o

inductive Basic where
  | li (rd n : Nat)
  | add (rd a b : Nat)
  | sub (rd a b : Nat)
  | ld (rd ra : Nat)
  | st (ra rs : Nat)
  /-- Memory/translation fence: no data effect, costs one flush. -/
  | fence
  /-- Sub-word load, zero-extended. `regs ra` is a *byte* address `x`: byte `x` is
  byte `x % 8` of the little-endian word `x / 8`. -/
  | ldw (k : SW) (rd ra : Nat)
  /-- Sub-word store of the low `k` bytes of `rs` at byte address `regs ra`. -/
  | stw (k : SW) (ra rs : Nat)

inductive Instr where
  | basic (b : Basic)
  | bz (r : Nat) (d : Int)
  | jmp (d : Int)

structure MSt where
  regs : Nat → Nat
  mem : Nat → Nat

def upd (f : Nat → Nat) (k v : Nat) : Nat → Nat := fun j => if j = k then v else f j

def execB : Basic → MSt → MSt
  | .li rd n, s => { s with regs := upd s.regs rd n }
  | .add rd a b, s => { s with regs := upd s.regs rd (s.regs a + s.regs b) }
  | .sub rd a b, s => { s with regs := upd s.regs rd (s.regs a - s.regs b) }
  | .ld rd ra, s => { s with regs := upd s.regs rd (s.mem (s.regs ra)) }
  | .st ra rs, s => { s with mem := upd s.mem (s.regs ra) (s.regs rs) }
  | .fence, s => s
  | .ldw k rd ra, s =>
    { s with regs := upd s.regs rd (getB (s.mem (s.regs ra / 8)) (s.regs ra % 8) k.bytes) }
  | .stw k ra rs, s =>
    let x := s.regs ra
    { s with mem := upd s.mem (x / 8) (putB (s.mem (x / 8)) (x % 8) k.bytes (s.regs rs)) }

def bcost : Basic → Cost Res
  | .ld .. | .ldw .. => mk 1 1 0 0
  | .st .. | .stw .. => mk 1 0 1 0
  | .fence => mk 1 0 0 0 1
  | _ => mk 1 0 0 0

/-- Cost of a branch or jump. -/
def brC : Cost Res := mk 1 0 0 1

def fetch (C : List Instr) (pc : Int) : Option Instr :=
  if 0 ≤ pc then C[pc.toNat]? else none

/-- One instruction: next pc, next state, exact cost. Jumps are relative. -/
def stepI : Instr → Int → MSt → Int × MSt × Cost Res
  | .basic b, pc, s => (pc + 1, execB b s, bcost b)
  | .bz r d, pc, s => (if s.regs r = 0 then pc + d else pc + 1, s, brC)
  | .jmp d, pc, s => (pc + d, s, brC)

inductive Steps (C : List Instr) : Int → MSt → Int → MSt → Cost Res → Prop where
  | refl {pc s} : Steps C pc s pc s 0
  | step {pc s i pc' s' c pc'' s'' c'} :
      fetch C pc = some i → stepI i pc s = (pc', s', c) →
      Steps C pc' s' pc'' s'' c' → Steps C pc s pc'' s'' (c + c')

namespace Steps
variable {C : List Instr}

theorem cast {a b a' b' : Int} {s s' : MSt} {c c' : Cost Res} (h : Steps C a s b s' c)
    (ha : a = a') (hb : b = b') (hc : c = c') : Steps C a' s b' s' c' := by
  subst ha hb hc; exact h

theorem trans {a b d : Int} {s1 s2 s3 : MSt} {c1 c2 : Cost Res}
    (h1 : Steps C a s1 b s2 c1) (h2 : Steps C b s2 d s3 c2) : Steps C a s1 d s3 (c1 + c2) := by
  induction h1 with
  | refl => rw [Cost.zero_add]; exact h2
  | step hf hs _ ih => rw [Cost.add_assoc]; exact .step hf hs (ih h2)

theorem single {pc : Int} {s : MSt} {i : Instr} (hf : fetch C pc = some i) :
    Steps C pc s (stepI i pc s).1 (stepI i pc s).2.1 (stepI i pc s).2.2 := by
  have := Steps.step (C := C) hf rfl (Steps.refl (pc := (stepI i pc s).1) (s := (stepI i pc s).2.1))
  rwa [Cost.add_zero] at this

end Steps

/-! ## Code placement and linking -/

/-- `D` sits at offset `pos` inside code image `C`. -/
def CodeAt (C : List Instr) (pos : Int) (D : List Instr) : Prop :=
  ∃ pre post, C = pre ++ (D ++ post) ∧ (pre.length : Int) = pos

theorem codeAt_self (D : List Instr) : CodeAt D 0 D := ⟨[], [], by simp, rfl⟩

theorem CodeAt.left {C : List Instr} {pos : Int} {A B : List Instr} (h : CodeAt C pos (A ++ B)) :
    CodeAt C pos A := by
  obtain ⟨pre, post, rfl, hp⟩ := h
  exact ⟨pre, B ++ post, by simp, hp⟩

theorem CodeAt.right {C : List Instr} {pos : Int} {A B : List Instr} (h : CodeAt C pos (A ++ B)) :
    CodeAt C (pos + A.length) B := by
  obtain ⟨pre, post, rfl, hp⟩ := h
  exact ⟨pre ++ A, post, by simp, by simp; omega⟩

theorem fetch_some {D : List Instr} {k : Int} {i : Instr} (h : fetch D k = some i) :
    0 ≤ k ∧ k.toNat < D.length ∧ D[k.toNat]? = some i := by
  unfold fetch at h
  split at h
  · refine ⟨by assumption, ?_, h⟩
    apply Classical.byContradiction; intro hn
    rw [List.getElem?_eq_none (by omega)] at h; cases h
  · cases h

theorem CodeAt.fetch {C D : List Instr} {pos k : Int} {i : Instr} (hc : CodeAt C pos D)
    (h : Isa.fetch D k = some i) : Isa.fetch C (pos + k) = some i := by
  obtain ⟨pre, post, rfl, hp⟩ := hc
  obtain ⟨h0, hlt, hget⟩ := fetch_some h
  unfold Isa.fetch
  rw [if_pos (show (0:Int) ≤ _ by omega)]
  have : (pos + k).toNat = pre.length + k.toNat := by omega
  rw [this, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
    List.getElem?_append_left hlt]
  exact hget

theorem fetch_mem {D : List Instr} {k : Int} {i : Instr} (h : fetch D k = some i) : i ∈ D := by
  obtain ⟨_, hlt, hget⟩ := fetch_some h
  rw [List.getElem?_eq_getElem hlt] at hget
  cases hget; exact List.getElem_mem hlt

theorem fetch_end (D : List Instr) : fetch D D.length = none := by
  unfold fetch; rw [if_pos (show (0:Int) ≤ _ by omega)]; simp

theorem stepI_shift (i : Instr) (pos pc : Int) (s : MSt) :
    stepI i (pos + pc) s = (pos + (stepI i pc s).1, (stepI i pc s).2.1, (stepI i pc s).2.2) := by
  cases i with
  | basic b => simp only [stepI]; refine Prod.ext ?_ rfl; show _ = _; omega
  | bz r d =>
    simp only [stepI]; split
    · refine Prod.ext ?_ rfl; show _ = _; omega
    · refine Prod.ext ?_ rfl; show _ = _; omega
  | jmp d => simp only [stepI]; refine Prod.ext ?_ rfl; show _ = _; omega

/-- **Linking.** A run of `D` is a run of any code image containing `D`, shifted. -/
theorem Steps.shift {C D : List Instr} {pos : Int} (hc : CodeAt C pos D) {a b : Int}
    {s s' : MSt} {c : Cost Res} (h : Steps D a s b s' c) : Steps C (pos + a) s (pos + b) s' c := by
  induction h with
  | refl => exact .refl
  | @step pc s i pc' s' c pc'' s'' c' hf hs _ ih =>
    refine .step (hc.fetch hf) ?_ ih
    rw [stepI_shift, hs]

/-- **Determinism.** Runs from the same configuration to a halting pc agree on
final state and exact cost. -/
theorem Steps.det {C : List Instr} {a e : Int} {s s1 s2 : MSt} {c1 c2 : Cost Res}
    (hend : fetch C e = none) (h1 : Steps C a s e s1 c1) (h2 : Steps C a s e s2 c2) :
    s1 = s2 ∧ c1 = c2 := by
  induction h1 generalizing c2 with
  | refl =>
    cases h2 with
    | refl => exact ⟨rfl, rfl⟩
    | step hf _ _ => rw [hend] at hf; cases hf
  | step hf hs _ ih =>
    cases h2 with
    | refl => rw [hend] at hf; cases hf
    | step hf' hs' h' =>
      rw [hf] at hf'; cases hf'
      rw [hs] at hs'; cases hs'
      obtain ⟨e1, e2⟩ := ih hend h'
      exact ⟨e1, by rw [e2]⟩

end FormLang.Isa
