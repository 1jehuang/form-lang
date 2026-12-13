import Lean.Elab.Tactic.Basic
import FormLang.Stage2.NativeEntry
import FormLang.Stage2.NativeDecode

/-! Straight-line M-mode prefix of the generated image. The model assumes
uninterrupted retirement, implemented and writable boot CSRs (including the
emitted PMP and Sv39 settings), and a reset machine with MPP=M. Only MPP is
observed in mstatus. Translation, fetch from bytes and trap handling are
separate from this register-level contract. -/
namespace FormLang.Stage2.NativeBootStub
open Isa Backend.Rv64

structure State where
  cpu : RSt
  pc : Nat
  supervisor : Bool
  csr : Nat → Nat
  retired : Nat

def reset (s : RSt) (counter : Nat) : State :=
  ⟨s, RAM, false, fun a => if a = CSR_MSTATUS then 0x1800 else 0, counter⟩

private def systemStep (w : Nat) (s : State) : Option State := do
  let a := w >>> 20
  let f := (w >>> 12) % 8
  let rs := (w >>> 15) % 32
  let rd := (w >>> 7) % 32
  let x := s.cpu.rd rs
  let old := if a = CSR_MINSTRET then s.retired % W else s.csr a
  let v ← match f with
    | 1 => some x
    | 2 => some (old ||| x)
    | 3 => some (old &&& (x ^^^ (W - 1)))
    | _ => none
  let write := f == 1 || rs != 0
  guard (!write || a != CSR_MINSTRET)
  return { s with cpu := s.cpu.set rd old, csr := if write then upd s.csr a v else s.csr }

/-- Reject anything outside straight-line integer initialization, CSR access
and a final MRET to S-mode. `retired` counts without wrapping until read. -/
def step (w : Nat) (s : State) : Option State := do
  guard (!s.supervisor && w < 2^32)
  let t ← if w = mret then do
      guard ((s.csr CSR_MSTATUS &&& 0x1800) == 0x800)
      pure { s with supervisor := true, pc := s.csr CSR_MEPC, csr := upd s.csr CSR_MSTATUS 0 }
    else do
      let next := { s with pc := s.pc + 4 }
      if w % 128 = 0x73 then systemStep w next
      else
        let i ← NativeDecode.decode w
        match i with
        | .addi .. | .addiw .. | .lui .. | .slli .. =>
          pure { next with cpu := exec1 i s.cpu }
        | _ => none
  return { t with retired := s.retired + 1 }

def run (words : List Nat) (s : State) : Option State :=
  -- Only the 32 architectural register slots are exported.
  (words.foldlM (fun t w => step w t) s).map fun t =>
    { t with cpu := { t.cpu with x := fun r => if r < 32 then t.cpu.x r else s.cpu.x r } }

structure Ready (s : RSt) (t : State) : Prop where
  supervisor : t.supervisor = true
  pc : t.pc = PAYLOAD
  mem : t.cpu.mem = s.mem
  gp : t.cpu.rd GP = GP_VA
  clear : ∀ i < 27, t.cpu.rd (5+i) = 0
  tp : t.cpu.rd TP = 0
  vector : t.csr CSR_MTVEC = RAM + 0x800
  satp : t.csr CSR_SATP = (8 <<< 60) ||| (ROOT >>> 12)
  pmpAddr : t.csr CSR_PMPADDR0 = 0x3fffffffffffff
  pmpCfg : t.csr CSR_PMPCFG0 = 0x1f
  sample : t.csr CSR_MSCRATCH = (t.retired - 4) % W

  untouched : ∀ r, r < 3 ∨ 32 ≤ r → t.cpu.x r = s.x r

-- Construct reflexivity proofs directly. The kernel checks conversion on the
-- actual generated words, avoiding repeated elaborator normalization.
open Lean Elab Tactic in
local elab "kernel_refl" : tactic => do
  let some (_, lhs, _) := (← instantiateMVars (← getMainTarget)).consumeMData.eq? | throwError "expected equality"
  closeMainGoal `kernel_refl (← Meta.mkEqRefl lhs)

theorem boot_correct (s : RSt) (counter : Nat) :
    ∃ t, run (boot (RAM + 0x800)) (reset s counter) = some t ∧ Ready s t := by
  let t := (run (boot (RAM + 0x800)) (reset s counter)).getD (reset s counter)
  refine ⟨t, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  case refine_12 =>
    rw [show t.retired = counter + 60 by kernel_refl]
    rw [Nat.add_sub_assoc (by decide : 4 ≤ 60)]
    kernel_refl
  all_goals first | kernel_refl | skip
  · have h : (List.range 27).all (fun i => t.cpu.rd (5+i) == 0) = true := by kernel_refl
    exact fun i hi => eq_of_beq (List.all_eq_true.mp h i (List.mem_range.mpr hi))

  · intro r hr
    rcases hr with h | h
    · have cases : r = 0 ∨ r = 1 ∨ r = 2 := by omega
      rcases cases with rfl | rfl | rfl <;> kernel_refl
    · let u := ((boot (RAM + 0x800)).foldlM (fun t w => step w t) (reset s counter)).getD (reset s counter)
      have eq : t.cpu.x r = if r < 32 then u.cpu.x r else s.x r := by kernel_refl
      exact eq.trans (ite_eq_right (by omega))

open NativeBootstrap

def cold (text : List Nat) : RSt := ⟨fun _ => 0, (initialTarget text).mem⟩

theorem Ready.entry {text : List Nat} {t : State} (h : Ready (cold text) t) :
    t.cpu = initialTarget text := by
  have hx : t.cpu.x = (initialTarget text).x := by
    funext r
    by_cases hr : r < 3 ∨ 32 ≤ r
    · rw [h.untouched r hr]; simp [cold, initialTarget, GP, show r ≠ 3 by omega]
    by_cases hg : r = 3
    · subst r; exact h.gp
    by_cases ht : r = 4
    · subst r; exact h.tp
    have hz := h.clear (r-5) (by omega)
    rw [show 5 + (r-5) = r by omega] at hz
    simpa [RSt.rd, initialTarget, GP, hg, show r ≠ 0 by omega] using hz
  have hm : t.cpu.mem = (initialTarget text).mem := h.mem
  change RSt.mk t.cpu.x t.cpu.mem = _
  rw [hx, hm]

end FormLang.Stage2.NativeBootStub
