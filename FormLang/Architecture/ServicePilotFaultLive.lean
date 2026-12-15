import FormLang.Architecture.ServicePilotFaultFootprint
import FormLang.Architecture.ServicePilotFaultTrap
import FormLang.Architecture.ServicePilotPrefixTimer

/-! Conditional page-fault path from the *same* live, potentially warm user
state. The denied attempt is an alternative to the pending instruction. We
assume successful hardware delivery of vector 14 with the supplied error
word. Neither the exception class nor that word is inferred from a miss.
The terminal projection has the RAM, port and control assumptions of
ServicePilotTickFailTail. -/
namespace FormLang.Architecture.ServicePilotFaultLive
open Backend.X64 BootInterrupt
open BootPair (token)
open Sys.X86Trap (St)
open ServicePilotWitnessElf (pilot)
open ServicePilotPrefixTimer (Prefix view supervisor)
open ServicePilotFaultTrap (trap invoke Frame)
open ServicePilotRawDenied (Fault Outcome)
open ServicePilotFetchResidue (primeAD fetchStep)
open ServicePilotDeliveredAD (OffTables primeAD_off primeAD_root primeAD_peer)

abbrev entry (f : XSt) (v : St) (err : Nat) (gf : Nat → Nat) :=
  install (supervisor f) false (trap v err gf)

structure Refusal (x f : XSt) (v : St) (credit err : Nat) (gf : Nat → Nat) (z : XSt) : Prop where
  attempt : Fault pilot false x f
  normalized : invoke (supervisor f) v err gf = some (entry f v err gf)
  memory : Outcome false x.m.mem (primeAD false f) (trap v err gf)
  saved : Frame v err (save (entry f v err gf))
  handled : ServicePilotHandler.handle pilot (entry f v err gf) = some ⟨.failed,false,credit⟩
  refused : ServicePilotFaultTrace.Refused (entry f v err gf) z
  footprint : ServicePilotFaultFootprint.Footprint x z

variable {mem : BootByteWalk.Bytes} {u : St} {x f : XSt} {pc k credit : Nat}

private theorem record (s : XSt) (t : Trap) :
    (install s false t).m.mem 0x117000 = s.m.mem 0x117000 ∧
    (install s false t).m.mem (token false+40) = s.m.mem (token false+40) := by
  simp [install, current, token, ServicePilotDenied.frame_val]

private theorem finish {v : St} (a : Fault pilot false x f) (cs : v.cs = 0x23)
    (top : 8*v.rsp0 = 0x10d000) (expected : x.m.mem 0x117000 = 129)
    (ticks : x.m.mem (token false+40) = credit) (err : Nat) (gf : Nat → Nat) :
    ∃ z, Refusal x f v credit err gf z := by
  have ctx := (ServicePilotExitBridge.primed_warm (x := f) a.ready).2
  have inc := (installed ctx (primeAD_root a.ready false a.root)
    (primeAD_peer a.ready false a.peer) (trap v err gf)).1
  have outcome := a.outcome ctx (trap v err gf)
  have keep (addr : Nat) (off : OffTables addr) : (supervisor f).m.mem addr = x.m.mem addr :=
    (primeAD_off a.ready false off).trans (a.off _ (fun c => off _ c.table))
  have recs := record (supervisor f) (trap v err gf)
  have e : (entry f v err gf).m.mem 0x117000 = 129 :=
    recs.1.trans ((keep _ (by intro t; cases t <;>
      simp [ServicePilotDenied.TableByte, Sys.KBootPages.root])).trans expected)
  have budget : (entry f v err gf).m.mem (token false+40) = credit :=
    recs.2.trans ((keep _ (by intro t; cases t <;>
      simp [ServicePilotDenied.TableByte, Sys.KBootPages.root, token])).trans ticks)
  have vec : (entry f v err gf).m.mem ((entry f v err gf).r RSP) = 14 := rfl
  obtain ⟨handle,z,refused⟩ := ServicePilotFaultTrace.reject (irq := entry f v err gf) inc
    (by rw [vec]; decide) (by rw [vec, e]; decide)
  rw [budget] at handle
  exact ⟨z, a, ServicePilotFaultTrap.normalized cs top _ err gf, outcome,
    ServicePilotFaultTrap.saved cs outcome.saved, handle, refused,
    ServicePilotFaultFootprint.footprint (x := x) outcome refused⟩

/-- An attempted load or store saves the interrupted instruction's RIP. -/
theorem data (p : Prefix mem u x pc k credit) {op : X86.Insn} {ra : Nat} {wr : Bool}
    (acc : ServicePilotDenied.target op = some (ra,wr))
    (deny : (X86.xlate x.m (x.m.reg ra) wr).1 = none) (err : Nat) (gf : Nat → Nat) :
    ∃ z, Refusal x (ServicePilotDenied.access x op) (view mem u x pc) credit err gf z :=
  finish (ServicePilotRawDenied.fault_data (i := false) p.ready p.root p.peer acc deny)
    p.cs p.top p.expected p.budget err gf

/-- A denied fetch saves the attempted RIP, not the original pending PC. -/
theorem fetch (p : Prefix mem u x pc k credit) {rip : Nat}
    (deny : (fetchStep x.m rip).1 = none) (err : Nat) (gf : Nat → Nat) :
    ∃ z, Refusal x (ServicePilotDeliveredAD.fetchX x rip) (view mem u x rip) credit err gf z :=
  finish (v := view mem u x rip) (ServicePilotRawDenied.fault_fetch (i := false) p.ready p.root p.peer deny)
    p.cs p.top p.expected p.budget err gf

#print axioms data
#print axioms fetch
end FormLang.Architecture.ServicePilotFaultLive
