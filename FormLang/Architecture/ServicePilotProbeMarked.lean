import FormLang.Architecture.ServicePilotProbePoint
import FormLang.Architecture.ServicePilotActiveOnly

namespace FormLang.Architecture.ServicePilotProbeMarked
open Backend.X64
open BootPair (token)
open ServicePilotWitnessElf (pilot)
open ServicePilotLoadedRun (load)
open ServicePilotRetirement (snapshot flags)
open ServicePilotDeliveredAD (OffTables root_off peer_off)
open ServicePilotProbePoint (pc)
open ServicePilotEnter (request)
open ServicePilotCallerFrame (before)

private theorem high {a : Nat} (lo : 0x113000 ≤ a) : OffTables a := by
  intro t; cases t <;> simp only [ServicePilotDenied.TableByte, Sys.KBootPages.root] <;> omega

private theorem irq {ram x v scratch u y} (kind : v = 6 ∨ v = 32)
    (s : ServicePilotProbeStart.Started x v scratch u)
    (p : ServicePilotProbeBytes.Path ram v (ServicePilotNormal.guest pilot x u) y) :
    ServicePilotPrefixTimer.IRQReady (load pilot ram) u y (pc v) 3 := by
  have r := p.result
  have budget : OffTables (token false + 40) := by
    intro t; cases t <;> simp [ServicePilotDenied.TableByte, Sys.KBootPages.root, token]
  refine ⟨r.ready, by rcases kind with rfl | rfl <;> decide, by rw [r.sp]; decide, ?_,
    s.selected, ?_, s.initial.cs, s.initial.ss, ?_,
    (r.frame _ (root_off false) (by decide) (by decide)).trans (s.prepared.root.trans r.cr3.symm),
    (r.frame _ (peer_off false) (by decide) (by decide)).trans s.peer,
    (r.frame _ budget (by decide) (by decide)).trans s.budget, r.cr3.trans s.job⟩
  · change 8 * (y.r RSP / 8) = y.r RSP
    rw [r.sp]
  · rw [ServicePilotPrefixTimer.view, snapshot, BootTSS.planned_readback]
    change 8 * ((token false + 16384) / 8) = 0x10d000
    decide
  · refine ⟨s.initial.user, ?_⟩
    change (flags y / 512 % 2 == 1) = true ∧ ServicePilotAcceptStep.iopl (flags y) = 0
    unfold flags
    cases y.cf <;> cases y.zf <;> cases y.df <;> decide

private theorem peer_frame {b x r u} (small : ServicePilotFrame.Request.count r ≤ 256) :
    (ServicePilotFrameMachine.user b x r u).m.mem 0x113000 = x.m.mem 0x113000 := by
  have keep (a : Nat) (off : ¬ ServicePilotKeptMasked.Masked a) :
      (ServicePilotFrameMachine.user b x r u).m.mem a = (ServicePilotFrame.build x r).m.mem a :=
    ServicePilotIretReady.view_off off
  exact (keep 0x113000 (by decide)).trans (ServicePilotRecordLink.build_frame x r small _ (by decide))

/-- Live boundary after the probe stores, before the terminal instruction. -/
theorem marked {ram x v scratch u y} (h : ServicePilotProbeStart.Input x v)
    (kind : v = 6 ∨ v = 32) (idle : x.m.mem 0x113000 = 0)
    (s : ServicePilotProbeStart.Started x v scratch u)
    (p : ServicePilotProbeBytes.Path ram v (ServicePilotNormal.guest pilot x u) y) :
    ServicePilotProbePoint.Point ram x v 3 u y := by
  have r := p.result
  have keep (a : Nat) (lo : 0x113000 ≤ a) := r.frame a (high lo) (by omega) (by omega)
  refine ⟨irq kind s p, ?_, (keep _ (by decide)).trans s.vector, r.data, r.stack, ?_, r.key,
    fun a lo => (keep a (by omega)).trans (s.prepared.controller a lo), p.text, p.fetch, ?_⟩
  · have small : (request x).count ≤ 256 := by simp [request, h.len]
    exact (keep _ (by decide)).trans ((peer_frame (b := pilot) (x := before x) (u := u) small).trans
      ((s.saved.below _ (by decide) (by decide) (by decide)).trans idle))
  · intro tag ne
    have active : X86.pcid (ServicePilotNormal.guest pilot x u).m = 0 := by
      rw [X86.pcid, s.job, ServicePilotSupContext.pilot_cr3]; rfl
    have same : X86.pcid y.m = X86.pcid (ServicePilotNormal.guest pilot x u).m := by
      unfold X86.pcid; rw [r.cr3]
    apply ServicePilotActiveOnly.prime_inactive (x := y) r.ready tag (by rwa [same, active])
    exact (r.inactive tag (by rwa [active])).trans (congrFun s.prepared.ht tag)
  · unfold pc
    rw [← p.pc]
    exact p.terminal

#print axioms marked
end FormLang.Architecture.ServicePilotProbeMarked
