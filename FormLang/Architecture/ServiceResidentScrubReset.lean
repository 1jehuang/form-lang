import FormLang.Architecture.ServicePilotPeerIdle
import FormLang.Architecture.ServicePilotProbeReset

namespace FormLang.Architecture.ServiceResidentWipe.Scrub
open Backend.X64 Backend.X64.Scrub Sys.KService Sys.KServiceMailbox
open BootByteWalk (Bytes)
open Sys.X86Trap (St)
open Dispatch.Low (Hit)
open ServicePilotReset (suspended Ready enter)
open ServicePilotReturn (order prepared leave cleanup finish)
open ServicePilotWitnessElf (pilot)

private theorem away {a : Nat} (ha : a < 0x101000) : ServicePilotDeliveredAD.OffTables a := by
  intro t; cases t <;> simp only [ServicePilotDenied.TableByte, Sys.KBootPages.root] <;> omega

/-- Match the actual reset witness before using the scrub frame and final POPs. -/
private theorem reset_low {x y out : XSt} {b : ByteArray} (ok : ServicePilotRetirement.Checks b) (h : Ready x)
    (hits : ∀ k, k < 6 → Hit x.m (suspended x+8*k) false)
    (run : XSteps Backend.X64.Scrub.reset 0 (enter x) 28 y 11283) {target : Nat}
    (done : finish b y = some (target,out)) (a : Nat) (ha : a < 0x101000) :
    out.m.mem a = x.m.mem a := by
  obtain ⟨_,_,run',ret,sp,_,_,_,_,_,r⟩ := ServicePilotReset.execute ok.reset h
  obtain ⟨rfl,_⟩ := ret_det ret run run'
  obtain ⟨_,store,_,_,st,_⟩ := ServicePilotReset.enter_stack h
  have room := h.room
  have ptr : (prepared y).r RSP = suspended x := by change y.r RSP+16 = _; omega
  have pop (k : Nat) (hk : k < order.length) :
      Hit (prepared y).m ((prepared y).r RSP+8*k) false := by
    rw [ptr]; exact (st.trans r.stable).hit (hits k hk)
  obtain ⟨_,_,_,mem,_⟩ := Dispatch.Low.pops order (prepared y) (by decide) (by decide) pop
  have eq : (leave (execL (order.map .pop) (prepared y))).2 = out := by
    unfold finish at done
    split at done
    · exact congrArg Prod.snd (Option.some.inj done)
    · cases done
  have leave_mem (v : XSt) : (leave v).2.m.mem = v.m.mem := rfl
  have result : out.m.mem = cleanup y.m.mem :=
    (congrArg (fun v : XSt => v.m.mem) eq.symm).trans ((leave_mem _).trans mem)
  have base : Low.first .a = 0x107000/8 := rfl
  rw [result,cleanup,ite_eq_right (by omega),ite_eq_right (by omega),
    r.frame _ (.inl (by omega)) (by intro i hi; omega),store,X86.upd,ite_eq_right (by omega)]

theorem at_low {b q x z u mem gf out} (ok : ServicePilotRetirement.Checks b)
    (c : ServicePilotRetirement.Context x) (p : ServicePilotRetirement.Endpoint b q x z)
    (h : ServicePilotRetirement.Completed b q x z u mem gf out) (a : Nat) (ha : a < 0x101000) :
    out.m.mem a = z.m.mem a := by
  have t := h.terminal
  have ptr : suspended (ServicePilotGuestDecode.leave z) = suspended x :=
    p.controller 0x117010 (by decide)
  have sp := t.suspended.trans ptr
  obtain ⟨ready,hits⟩ := ServicePilotResetHits.ready t.live t.psc t.cpl t.sp
    (by rw [sp]; exact c.room) (by rw [sp]; exact c.limit) (by rw [sp]; exact c.align)
  obtain ⟨w,run,_,done⟩ := h.returned.reset
  have keep := ServicePilotResetHits.preserved t.live t.psc
  exact (reset_low ok ready hits run done a ha).trans ((keep.off a (away ha)).trans
    (t.memory a (away ha) (by unfold BootInterrupt.current; omega) (.inl (by omega))))

theorem probe_low {x out} (s : ServicePilotExitBridge.Supervisor pilot x)
    (sp : x.r RSP = 0x10cf48) (room : 0x117020+64 ≤ suspended x)
    (limit : suspended x + 56 ≤ 0x11b020) (align : suspended x % 16 = 8)
    (h : ServicePilotProbeReset.Finished x out) (a : Nat) (ha : a < 0x101000) :
    out.m.mem a = x.m.mem a := by
  obtain ⟨ready,hits⟩ := ServicePilotResetHits.ready s.live s.psc s.cpl sp room limit align
  obtain ⟨w,run,_,done⟩ := h.reset
  exact (reset_low ServicePilotRetirement.pilot_checks ready hits run done a ha).trans
    ((ServicePilotResetHits.preserved s.live s.psc).off a (away ha))

#print axioms at_low
#print axioms probe_low
end FormLang.Architecture.ServiceResidentWipe.Scrub
