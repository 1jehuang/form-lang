import FormLang.Sys.KReady
import FormLang.Backend.X64Invoke

/-! The shipped `form_ready(N,D)` is the usual x86-64 SysV wrapper around
`KReady.schedule`. Rename registers before lowering: unused argument homes
RDX, RCX and R8 hold the three extra temporaries, and the result lives in RAX.
The swaps are a permutation, so no source-level liveness assumption is needed. -/
namespace FormLang.Sys.KReady.X64
open Isa Backend.X64

def base : Nat := 0x600000

def reg : Nat → Nat
  | 2 => 22 | 22 => 2
  | 3 => 23 | 23 => 3
  | 4 => 24 | 24 => 4
  | 16 => 20 | 20 => 16
  | r => r

private theorem involution (r : Nat) : reg (reg r) = r := by
  generalize e : reg r = q
  unfold reg at e
  split at e <;> subst q <;> first | rfl | (unfold reg; split <;> simp_all)

private def renameB : Basic → Basic
  | .li d n => .li (reg d) n
  | .add d a b => .add (reg d) (reg a) (reg b)
  | .sub d a b => .sub (reg d) (reg a) (reg b)
  | .ld d a => .ld (reg d) (reg a)
  | .st a b => .st (reg a) (reg b)
  | .fence => .fence
  | .ldw k d a => .ldw k (reg d) (reg a)
  | .stw k a b => .stw k (reg a) (reg b)

private def renameI : Instr → Instr
  | .basic b => .basic (renameB b)
  | .bz r d => .bz (reg r) d
  | .jmp d => .jmp d

def perm (s : MSt) : MSt := ⟨s.regs ∘ reg, s.mem⟩

private theorem perm_write (f : Nat → Nat) (r v : Nat) :
    upd (f ∘ reg) (reg r) v = upd f r v ∘ reg := by
  funext q
  have h : q = reg r ↔ reg q = r :=
    ⟨fun e => by rw [e, involution], fun e => by rw [← e, involution]⟩
  simp [upd, h]

private theorem perm_step (i : Instr) (pc : Int) (s : MSt) :
    stepI (renameI i) pc (perm s) =
      ((stepI i pc s).1, perm (stepI i pc s).2.1, (stepI i pc s).2.2) := by
  cases i with
  | basic b => cases b <;> simp [renameI, renameB, stepI, execB, bcost, perm, involution, perm_write]
  | bz => simp [renameI, stepI, perm, involution]
  | jmp => rfl

private theorem perm_steps {C a s b t c} (h : Steps C a s b t c) :
    Steps (C.map renameI) a (perm s) b (perm t) c := by
  induction h with
  | refl => exact .refl
  | @step pc s i _ _ _ _ _ _ hf hs _ ih =>
    refine .step (i := renameI i) ?_ ?_ ih
    · obtain ⟨pos, _, ix⟩ := fetch_some hf
      simp [fetch, pos, ix]
    · rw [perm_step, hs]

def code := (compile (gen schedule)).map renameI

/-- Both branches retain the source execution's exact Form ISA costs. -/
theorem remapped {s t c} (h : Ran s t c) :
    Steps code 0 (perm s) code.length (perm t) c ∧
    (perm t).regs 16 = t.regs 20 ∧ (perm t).mem = t.mem := by
  exact ⟨(perm_steps h.2).cast rfl (by simp [code]) rfl, rfl, rfl⟩

def program := (fnCode code base).toOption.getD []
theorem lower_ok : fnCode code base = .ok program := rfl

def readyObject := object "form_ready" code base

-- Reference .text only. The producer always lowers `schedule`, never this list.
def expected : List UInt8 := [
  0x53, 0x55, 0x41, 0x54, 0x41, 0x55, 0x41, 0x56, 0x41, 0x57, 0x49, 0xbf,
  0x00, 0x00, 0x60, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0xbd, 0x3c, 0x00,
  0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x4d, 0x8d, 0x34, 0xef, 0x4d, 0x8b,
  0x16, 0x49, 0xbb, 0x03, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48,
  0xbb, 0x01, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x00,
  0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x4c, 0x8d, 0x24, 0x07, 0x4d,
  0x85, 0xe4, 0x0f, 0x84, 0x54, 0x00, 0x00, 0x00, 0x4b, 0x8d, 0x14, 0x1a,
  0x4d, 0x8d, 0x34, 0xd7, 0x4d, 0x8b, 0x16, 0x49, 0x8d, 0x0c, 0x32, 0x4d,
  0x8d, 0x34, 0xcf, 0x4d, 0x8b, 0x06, 0x4d, 0x85, 0xc0, 0x0f, 0x84, 0x20,
  0x00, 0x00, 0x00, 0x4d, 0x8d, 0x34, 0xef, 0x4d, 0x89, 0x16, 0x48, 0xb8,
  0x01, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x49, 0xbc, 0x00, 0x00,
  0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0xe9, 0x10, 0x00, 0x00, 0x00, 0x4d,
  0x89, 0xe6, 0x45, 0x31, 0xed, 0x49, 0x29, 0xde, 0x4d, 0x0f, 0x42, 0xf5,
  0x4d, 0x89, 0xf4, 0xe9, 0xa3, 0xff, 0xff, 0xff, 0x41, 0x5f, 0x41, 0x5e,
  0x41, 0x5d, 0x41, 0x5c, 0x5d, 0x5b, 0xc3]

set_option maxRecDepth 4096 in
theorem encoded : encFrom program 0 program = .ok expected := rfl

theorem decoded : Invoke.Decodes program expected := by
  obtain ⟨len, instr⟩ := object_decodes lower_ok encoded
  exact ⟨len, fun k hk => ⟨(instr k hk).1, fun _ h => relAt_target h (instr k hk).2⟩⟩

theorem exactObject : readyObject = .ok (elfObj "form_ready" ⟨expected.toArray⟩) := by
  simp only [readyObject, object, lower_ok, bind, Except.bind, encodeAll, encoded]
  rfl

end FormLang.Sys.KReady.X64
