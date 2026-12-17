import FormLang.Architecture.ServiceResidentWeaveState

namespace FormLang.Architecture.ServiceResidentWitnessElf.Weave
open Backend.X64
open Sys.KService (Request)
open Sys.X86Trap (St)
open BootByteWalk (Bytes)
open ServicePilotLiveDecode (bytes)
open ServicePilotLoadedText (decodeAt)
open ServicePilotInvokeSafety (SafeCall entryState)
open ServicePilotTickRound (Pattern)
open ServicePilotTickSwitch (Tick Switch)
open ServicePilotTickSync (Sync)
open ServicePilotTickCold (Fresh)
open ServicePilotTickPoint (Point Inactive)
open ServicePilotWitnessElf (pilot)
open ServicePilotLoadedRun (load)
open ServicePilotPrefixTimer (view entry)
open ServiceResidentDma (reserved)
open Preemption (Device)
open Fence (Outside Alike Probes)
open Interrupt (Mark Line Change Track Cut Visit Observed Sound Located)
open Burst (put)
variable {ram mem : Bytes} {s : ServicePilotHistory.Setup} {q : Request} {u v : St}
  {c next z o out x y w : XSt} {dev : Device} {b n k pc i j left : Nat}
  {tick : Tick} {a h e : Mark} {cl : SafeCall ram s c q next b u z o n}

theorem pending (loc : Located cl a) (eq : a.index = n) :
    a.pc = 0x2001a1 ∧ decodeAt (bytes a.cpu) 0x2001a1 = some (.ret,1) ∧
    Guest.RetAccess.destination a.cpu = some 0x200005 ∧
    ServicePilotGuestDecode.decodeInt
      (ServicePilotLoadedText.ingress (bytes (ServicePilotGuestDecode.leave a.cpu)))
      (Guest.RetAccess.destination a.cpu) = some (129,0x200007) ∧
    (∀ i, i < 16 → a.cpu.r i = z.r i) := by
  obtain ⟨_, last, run, result⟩ := loc.remaining
  rw [eq, Nat.sub_self] at run
  change some (a.pc, a.cpu) = some (0x2001a1, last) at run
  obtain ⟨pcEq, cpuEq⟩ := Prod.mk.inj (Option.some.inj run)
  subst last
  refine ⟨pcEq, ?_⟩
  rcases result with quiet | sync
  · rw [quiet]
    exact ⟨cl.decoded.run.ret, cl.decoded.run.target, cl.decoded.run.int, fun _ _ => rfl⟩
  · have e := ServicePilotTickRet.run cl.execution.run
      sync.agrees sync.ready sync.valid sync.key
      (sync.text (cl.decoded.run.every_prefix cl.decoded.run.invoke).text) sync.privateEq
    exact ⟨e.ret, e.target, e.decoded, sync.agrees.regs⟩

#print axioms pending
end FormLang.Architecture.ServiceResidentWitnessElf.Weave
