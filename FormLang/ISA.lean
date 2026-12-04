import FormLang.Core

/-!
# A formal ISA model (RISC-V subset) with an explicit cost model

The bottom of every tower. State: integer registers, physical memory, and the
TLB (a cache of page-table entries). The page table lives in memory at
addresses `≥ PT`. Instructions (RV64 names):

* `li rd v`    load immediate
* `addi rd rs v`
* `ld rd rs`   load from memory at `x[rs]`
* `sd rs1 rs2` store `x[rs2]` to memory at `x[rs1]`
* `sfence`     `sfence.vma`: flush the TLB

Costs are counted per resource: retired instructions, memory accesses (cache
lines touched; one per aligned load/store), loads, page-table writes (stores into
the page-table region), and TLB flushes. Stores do not update the TLB: only
`sfence` does, which is exactly why page-table changes need a flush.
-/

namespace FormLang.ISA

inductive Res | insn | line | load | ptWrite | flush deriving DecidableEq

def PT : Nat := 1 <<< 20

structure MSt where
  reg : Nat → Nat
  mem : Nat → Nat
  tlb : Nat → Option Nat

def upd (f : Nat → Nat) (a v : Nat) : Nat → Nat := fun x => if x = a then v else f x

inductive Insn
  | li (rd v : Nat)
  | addi (rd rs v : Nat)
  | ld (rd rs : Nat)
  | sd (rs1 rs2 : Nat)
  | sfence

def cv (insn line load ptw flush : Nat) : Cost Res :=
  ⟨fun | .insn => insn | .line => line | .load => load | .ptWrite => ptw | .flush => flush⟩

def step : Insn → MSt → MSt × Cost Res
  | .li rd v, s => ({ s with reg := upd s.reg rd v }, cv 1 0 0 0 0)
  | .addi rd rs v, s => ({ s with reg := upd s.reg rd (s.reg rs + v) }, cv 1 0 0 0 0)
  | .ld rd rs, s => ({ s with reg := upd s.reg rd (s.mem (s.reg rs)) }, cv 1 1 1 0 0)
  | .sd rs1 rs2, s => ({ s with mem := upd s.mem (s.reg rs1) (s.reg rs2) },
      cv 1 1 0 (if PT ≤ s.reg rs1 then 1 else 0) 0)
  | .sfence, s => ({ s with tlb := fun _ => none }, cv 1 0 0 0 1)

abbrev Machine : Iface Res := ⟨Insn, MSt, step⟩

/-! Facts every lower bound uses. -/

/-- No flush ⇒ TLB unchanged. -/
theorem noflush_tlb (o : Insn) (s : MSt) (h : (step o s).2.get .flush = 0) :
    (step o s).1.tlb = s.tlb := by
  cases o <;> first | rfl | (simp [step, cv] at h)

/-- No page-table write ⇒ page table unchanged. -/
theorem noptw_pt (o : Insn) (s : MSt) (h : (step o s).2.get .ptWrite = 0) :
    ∀ a, PT ≤ a → (step o s).1.mem a = s.mem a := by
  intro a ha
  cases o with
  | sd rs1 rs2 =>
    simp only [step, cv] at h ⊢
    split at h
    · cases h
    · simp only [upd]; split
      · omega
      · rfl
  | _ => rfl

/-- Every page-table write is a memory access. -/
theorem ptw_le_line (o : Insn) (s : MSt) : (step o s).2.get .ptWrite ≤ (step o s).2.get .line := by
  cases o <;> simp only [step, cv] <;> (try split) <;> omega

/-- Every flush is an instruction. -/
theorem flush_le_insn (o : Insn) (s : MSt) : (step o s).2.get .flush ≤ (step o s).2.get .insn := by
  cases o <;> simp [step, cv]

end FormLang.ISA
