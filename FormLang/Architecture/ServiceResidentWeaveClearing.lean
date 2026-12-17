import FormLang.Architecture.ServiceResidentWeaveShutdown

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
variable {t : Action} {ps qs : List Action} {ds es : List Hardware.ServiceDma.Reply}
variable {pulses : List ServiceResidentBus.Pulse} {answers : List Hardware.ServiceDma.Reply}
  {nonce : Nat} {item : Sys.KResident.Entry} {rep : Resume.Report} {stop : XSt}
  {job : Visit ram dev q rep.target.cpu out n u z next o v w}

/-- At the exact scrub frontier, the history includes even device pulses after OUT. -/
theorem Paid.cleared (call : Paid (rep := rep) pulses answers nonce item job)
    (path : Play ram dev.setup (Interrupt.start dev.setup rep.target.cpu q u) ps h ds)
    {irr : Nat → Bool} (gate : Expiration.AtGate ram dev.setup h irr stop)
    (ie : Bool) (after : List ServiceResidentBus.Pulse)
    (full : ServiceResidentBus.ticks after = 20521) :
    let restored := ServicePilotRestoreRaw.raw stop rep.target.cpu.m.mem
    ∃ r m rs, ServiceResidentBus.executeAt restored 0x100629 ie ServiceResidentBus.faithful after =
      some (r,m,rs) ∧ r.out = some (0xf4,0x11) ∧ Bootstrap.CleanCPU false r ∧
      ServiceResidentWipe.Cleared m ∧ Probes ram (history pulses ps ++ after) (answers ++ ds ++ rs) m ∧
      ∀ more : List (Hardware.ServiceDma.Request reserved),
        ServiceResidentWipe.Cleared (Hardware.ServiceDma.run more m).1 := by
  have cert := (call.shutdown path gate).reset
  obtain ⟨_,finish,only⟩ := ServiceResidentBus.faithful_run cert.toMapped ie after
  have done := finish full
  have result := only _ _ _ done
  obtain ⟨clean,clear,_⟩ := (Expiration.exact_run cert ie after).2.2 _ _ _ done (result.1.mpr full)
  have snap := Expiration.snapshot cert done
  exact ⟨_,_,_,done,(result.2 full).1,clean,clear,snap.probes,Expiration.intact snap (by omega)⟩

#print axioms Paid.cleared

end FormLang.Architecture.ServiceResidentWitnessElf.Weave
