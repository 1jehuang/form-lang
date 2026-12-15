import FormLang.Architecture.ServicePilotProbeStart
import FormLang.Architecture.ServicePilotInitialArena
import FormLang.Architecture.ServicePilotFinalScan

/-! Startup probe operands and the trusted projection of a CALL from aligned
RSP 0x11b020. No stack translation, execution history or retirement claim. -/
namespace FormLang.Architecture.ServicePilotProbeSetup
open Backend.X64
open BootPair (token)
open ServicePilotWitnessElf (pilot)
open Sys.KBootPages (le)

/-- Absolute MOV prefixes, destinations and immediates at the three PCs,
then both near CALLs and their common four XORs and short JMP. -/
abbrev Sites : Prop :=
    let p := pilot.extract 0x13a7 0x13d6
    let f := pilot.extract 0x13f7 0x140f
    [0x1003a7,0x1003b8,0x1003c9].map (fun pc =>
      let i := pc - 0x1003a7
      (le p i 4, le p (i+4) 4, le p (i+8) 4, le p (i+12) 1)) =
      [(0x2504c748,0x117000,6,0xe8),(0x2504c748,0x117000,32,0xe8),
       (0x2504c748,0x117000,129,0xe8)] ∧
    0x1003b8 + le p 13 4 = 0x100405 ∧ 0x1003c9 + le p 30 4 = 0x100405 ∧
    le f (0x100405-0x1003f7) 8 = 0xc931d231f631ff31 ∧
    le f 22 1 = 0xeb ∧ 0x10040f + le f 23 1 = 0x10040f

theorem linked : Sites := by
  unfold Sites
  have ok := ServicePilotFinalScan.checks.1
  simp only [ServicePilotStart.check, Bool.and_eq_true, beq_iff_eq] at ok
  simp only [ok.1.1.1.1, ok.1.1.2]
  decide +kernel

def prepare (x : XSt) (v ra : Nat) : XSt :=
  let s := ((x.setM 0x117000 v).set RSP (0x11b020 - 8)).setM (0x11b020 - 8) ra
  (((s.set 7 0).set 6 0).set 2 0).set 1 0

theorem sp (x : XSt) (v ra : Nat) : (prepare x v ra).r RSP = 0x11b018 := rfl

theorem ret (x : XSt) (v ra : Nat) : (prepare x v ra).m.mem 0x11b018 = ra := rfl

theorem idle (x : XSt) (v ra : Nat) :
    (prepare x v ra).m.mem 0x113000 = x.m.mem 0x113000 := rfl

theorem counter (x : XSt) (v ra : Nat) :
    ServicePilotRecurring.counter (prepare x v ra) = ServicePilotRecurring.counter x := rfl

private theorem keep (x : XSt) (v ra a : Nat) (hv : a ≠ 0x117000) (hr : a ≠ 0x11b018) :
    (prepare x v ra).m.mem a = x.m.mem a := by
  change X86.upd (X86.upd x.m.mem 0x117000 v) 0x11b018 ra a = _
  simp [X86.upd,hv,hr]

theorem text {m x} (v ra : Nat) (h : ServicePilotLiveDecode.Text m x) :
    ServicePilotLiveDecode.Text m (prepare x v ra) := by
  intro a lo hi
  exact (keep x v ra a (by omega) (by omega)).trans (h a lo hi)

theorem setup {x v ra} (source : ServicePilotFrameMachine.Source pilot x)
    (peer : x.m.mem (token false + 16) = token true) :
    ServicePilotProbeStart.Input (prepare x v ra) v := by
  refine ⟨source.transport ?_ rfl, peer, rfl, ?_, rfl, rfl, rfl, rfl⟩
  · intro a cell
    have := ServicePilotTableRun.cell_range cell
    exact keep x v ra a (by omega) (by omega)
  · constructor <;> rw [sp] <;> decide

#print axioms linked
#print axioms setup
#print axioms sp
#print axioms ret
#print axioms idle
#print axioms counter
#print axioms text
end FormLang.Architecture.ServicePilotProbeSetup
