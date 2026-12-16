import FormLang.Architecture.ServiceResidentRelayAvailable
import FormLang.Architecture.ServiceResidentRelayPaths
import FormLang.Architecture.ServiceResidentInterleaveStopped

namespace FormLang.Architecture.ServiceResidentWitnessElf.Relay
open Backend.X64
open ServicePilotWirePoll (Status)
open ServiceResidentWipe ServiceResidentBus
open Enroll (S machine)
open Done (State)
open Done.Bus (install memory merge)
open Enroll.Fabric (overlay)
open BootByteWalk (Bytes)
open Sys.KResident hiding State Bytes
open Sys.KResident.Review (Book)
open ServiceResident.Grant

/-- Exact empty STOP supply and scrubbed reply on the fixed 64-bit relay projection. -/
structure Stopped (ram : Bytes) (x : XSt) (inputs : Controller.Inputs)
    (st d : Status) (j : Nat) (h : Header) (tr : Stream.Trace) (u : Sys.KResident.State)
    (book : Book) (s : S) (lo hi : Nat) : Prop extends
    Done.Bus.Stopped ram x inputs st d j h tr u book s lo hi where
  enabled : ∀ ie f, (∃ q v rs, execute x ie st d f q = some (v,rs) ∧ Terminal v) ↔
    Mask.Enough f s.reads (lo-s.reads-1)
  result : ∀ f, Mask.Enough f s.reads (lo-s.reads-1) →
    ∃ t, Done.Reply x st d f s (Done.stopCost s.reads lo hi j st) j true (Traffic.send (done 0)) t ∧
    ∀ ie, let n := Enroll.price s.reads h + (Done.stopCost s.reads lo hi j st + 20524)
          let v := State.scrub t (Done.last t true)
          Limit x ie st d f n v ∧ ∀ q, ticks q = n →
            let z := Nonce.Shared.traffic x q
            let r := install z.1 v
            execute x ie st d f q = some (r,z.2) ∧ Terminal r ∧
            Done.Bus.output x r = some (0xf4,Scrub.codeFor true) ∧ Done.reads r = j ∧
            Done.cursor r = (Traffic.stream false (Traffic.schedule h [])).length ∧
            Done.Bus.sent r = Traffic.stream true (Traffic.schedule h []) ∧
            memory r = wipe resident z.1 ∧ Cleared (memory r)

theorem stopped {ram c plan x inputs st d j h tr u book s lo hi}
    (boot : Startup.Run ram c plan x)
    (a : Done.Bus.Stopped ram x inputs st d j h tr u book s lo hi) :
    Stopped ram x inputs st d j h tr u book s lo hi := by
  refine ⟨a,?_,?_⟩
  · intro ie f
    constructor
    · rintro ⟨q,z,rs,run,done⟩
      obtain ⟨v,seg⟩ := cut boot run
      obtain ⟨k,w,_,path,last⟩ := prior boot seg.path (seg.done.mp done)
      have lim := Done.Bus.limit boot (Done.finished path last)
      exact (a.available ie f).mp ⟨_,(lim.first _).mpr (count k)⟩
    · intro enough
      obtain ⟨t,_,go⟩ := a.reply f enough
      have trace := (go ie).1.trace
      have lim := limit boot (initial boot trace.actual) trace.done
      exact ⟨_,(lim.first _).mpr (count _)⟩
  · intro f supply
    obtain ⟨t,ans,go⟩ := a.reply f supply
    refine ⟨t,ans,?_⟩
    intro ie n v
    have trace := (go ie).1.trace
    have lim := limit boot (initial boot trace.actual) trace.done
    refine ⟨lim,?_⟩
    intro q time z r
    exact ⟨lim.finish q time,((go ie).2 q time).2⟩

#print axioms Stopped
#print axioms stopped

end FormLang.Architecture.ServiceResidentWitnessElf.Relay
