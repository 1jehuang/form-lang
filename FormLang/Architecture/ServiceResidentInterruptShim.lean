import FormLang.Architecture.ServiceResidentInterruptVisit

namespace FormLang.Architecture.ServiceResidentWitnessElf.Interrupt
open Backend.X64
open Sys.KService (Request)
open Sys.X86Trap (St)
open BootByteWalk (Bytes)
open ServicePilotLiveDecode renaming Trace → Live
open ServicePilotInvokeSafety (SafeCall entryState attempt Checked Private)
open ServicePilotTickReplay (Segment Match)
open ServicePilotTickSync (Sync)
open ServicePilotTickRound (Pattern)
open ServicePilotTickSwitch (Tick Switch)
open ServicePilotTickPrefix (One Two)
open ServicePilotNormal (guest)
open ServiceResidentWipe
open ServiceResidentDma (reserved)
open Preemption (Device Invocation Template Path Reference)
open Fence (Outside Alike Probes)
open ServicePilotTickPoint (Point Inactive)
open ServicePilotLiveDecode (Text bytes)
open ServicePilotGuestDecode (leave decodeInt)
open ServicePilotCallWarm (prime)
open ServicePilotLoadedText (decodeAt ingress)
variable {ram : Bytes} {q : Request} {u v : St} {c next z o out w : XSt} {dev : Device} {n : Nat}

theorem Visit.shim (job : Visit ram dev q c out n u z next o v w) :
    let g := guest resident c u
    Outside c (prime g) ∧ ServiceResidentCalls.Fetch resident ram (prime g) ∧
    Guest.Shim.Run (ingress (bytes (prime g))) 0x200000 (prime g) 0x200030
      (start dev.setup c q u).cpu 1 ∧ Outside c (start dev.setup c q u).cpu := by
  have frame := enter job.entry
  refine ⟨?_, job.entry.decoded.call, ?_, frame.trans (begin_at job.call).2⟩
  · rw [job.entry.entry] at frame
    obtain ⟨_, run⟩ := job.entry.uninterrupted
    have h := run.start.entry.ready
    intro p hp
    refine Eq.trans (ServicePilotDeliveredAD.fillAD_off h.live h.psc 0x201000 false ?_) (frame p hp)
    unfold reserved at hp
    intro t
    cases t <;> simp only [ServicePilotDenied.TableByte, Sys.KBootPages.root] <;> omega
  · unfold start
    rw [job.entry.entry]
    exact job.entry.decoded.run.call

#print axioms Visit.shim

end FormLang.Architecture.ServiceResidentWitnessElf.Interrupt
