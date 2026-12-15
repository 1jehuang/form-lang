import FormLang.Architecture.ServicePilotPrefixTimer
import FormLang.Architecture.ServicePilotExitBridge

/-! From an installed probe trap to the success edge of end_service. No
assumption on trap origin or continuation validity, and no delivery claim. -/
namespace FormLang.Architecture.ServicePilotProbeRetire
open Backend.X64 BootPair BootInterrupt
open ServicePilotPrefixTimer (supervisor)
open ServicePilotWitnessElf (pilot)
open ServicePilotRetirement (pilot_checks)
open ServicePilotDeliveredAD (OffTables primeAD_off primeAD_root primeAD_peer deliverA_of)
open ServicePilotFetchResidue (primeAD)
open ServicePilotExitBridge (ProbeCall primed_warm issued_probe)

def irq (y : XSt) (tr : Trap) := install (supervisor y) false tr

structure Retired (y : XSt) (tr : Trap) (z : XSt) : Prop where
  handler : ServicePilotHandler.handle pilot (irq y tr) =
    some ⟨.retire, decide (tr.vector = 32), if tr.vector = 6 then 3 else 0⟩
  call : ProbeCall pilot (irq y tr) z
  allowed : ServicePilotTerminal.allowed z
  branch : ServicePilotTerminal.branch pilot z = some 0x10057b
  keep : ∀ a, OffTables a → a ≠ current → a ≠ token false + 40 →
    (a < 0x10cf48 ∨ 0x10d000 ≤ a) → z.m.mem a = y.m.mem a

private theorem off {a : Nat} (h : a = 0x117000 ∨ a = token false + 40 ∨
    a = 0x107000 ∨ a = 0x108ff8) : OffTables a := by
  intro t
  rcases h with rfl | rfl | rfl | rfl <;> cases t <;>
    simp [ServicePilotDenied.TableByte, Sys.KBootPages.root, token]

theorem retire {y : XSt} {tr : Trap} (ready : BootCacheWalk.Ready pilot .a y.m)
    (root : y.m.mem (token false + 8) = y.m.cr3)
    (peer : y.m.mem (token false + 16) = token true)
    (kind : tr.vector = 6 ∨ tr.vector = 32) (expected : y.m.mem 0x117000 = tr.vector)
    (budget : y.m.mem (token false + 40) = if tr.vector = 6 then 3 else 1)
    (data : y.m.mem 0x107000 = 1) (stack : y.m.mem 0x108ff8 = 1) : ∃ z, Retired y tr z := by
  obtain ⟨sup, ctx⟩ := primed_warm ready
  have r := primeAD_root ready false root
  have p := primeAD_peer ready false peer
  have inc : Incoming (irq y tr) false := (installed ctx r p tr).1
  obtain ⟨saved, run⟩ := ServicePilotHandler.incoming pilot_checks.handler inc
  have vec : (irq y tr).m.mem ((irq y tr).r RSP) = tr.vector := by
    simp [irq, install, XSt.r, X86.upd, current, ServicePilotDenied.frame_val]
  have trace : (irq y tr).m.mem 0x117000 = tr.vector :=
    (ServicePilotDenied.install_mem (supervisor y) tr _ (by decide) (by decide)).trans
      ((primeAD_off ready false (off (.inl rfl))).trans expected)
  have ticks : (irq y tr).m.mem (token false + 40) = if tr.vector = 6 then 3 else 1 :=
    (ServicePilotDenied.install_mem (supervisor y) tr _ (by decide) (by decide)).trans
      ((primeAD_off ready false (off (.inr (.inl rfl)))).trans budget)
  have handler : ServicePilotHandler.handle pilot (irq y tr) =
      some ⟨.retire, decide (tr.vector = 32), if tr.vector = 6 then 3 else 0⟩ := by
    rw [run, vec, trace, ticks]
    rcases kind with h | h <;> rw [h] <;> rfl
  obtain ⟨z, call⟩ := issued_probe (irq := irq y tr) pilot_checks.handler (sup.saved ctx tr) saved handler
  have same := (deliverA_of (t := .a) (s' := primeAD false y)
    ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ (fun _ _ => rfl) ctx r p tr).2.2
  have keep : ∀ a, OffTables a → a ≠ current → a ≠ token false + 40 →
      (a < 0x10cf48 ∨ 0x10d000 ≤ a) → z.m.mem a = y.m.mem a := by
    intro a free nc nb outside
    rw [call.memory a (by omega) nb]
    have untouched : ¬ ServicePilotDenied.Writable .a a := by
      rintro (table | cur | inside)
      · exact free .a table
      · exact nc cur
      · rw [ServicePilotDenied.frame_val] at inside
        omega
    unfold irq supervisor
    exact (same a untouched).trans (primeAD_off ready false free)
  have marker := (keep 0x117000 (off (.inl rfl)) (by decide) (by decide) (by decide)).trans expected
  have pass : ServicePilotTerminal.allowed z := by
    refine ⟨?_, call.job, .inr ⟨?_, ?_, ?_⟩⟩
    · rw [call.sp, marker, call.memory _ (by decide) (by decide)]
      rw [show (0x10cf48 : Nat) + 128 = frame false + 120 + 0 by decide]
      exact (saved.fields 0).trans vec
    · exact (keep _ (off (.inr (.inr (.inl rfl)))) (by decide) (by decide) (by decide)).trans data
    · exact (keep _ (off (.inr (.inr (.inr rfl)))) (by decide) (by decide) (by decide)).trans stack
    · rw [marker]
      rcases kind with h | h
      · exact .inl (by omega)
      · right
        change z.m.mem (token false + 40) = 0
        rw [call.ticks, vec, ticks, h]
        rfl
  exact ⟨z, handler, call, pass, by rw [ServicePilotTerminal.destination pilot_checks.term, ite_eq_left pass], keep⟩

#print axioms retire
end FormLang.Architecture.ServicePilotProbeRetire
