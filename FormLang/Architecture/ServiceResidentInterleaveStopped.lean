import FormLang.Architecture.ServiceResidentInterleaveAttain
import FormLang.Architecture.ServiceResidentInterleaveExit

namespace FormLang.Architecture.ServiceResidentWitnessElf.Done.Bus
open Backend.X64
open ServicePilotWirePoll (Status)
open ServiceResidentWipe ServiceResidentBus
open BootByteWalk (Bytes)
open Nonce.Shared (backing fill blend)
open Enroll (S Core machine point)
open Enroll.Fabric (overlay)

open Sys.KResident hiding State Bytes
open Sys.KResident.Review (Book)
open ServiceResident.Grant

/-- A stopped empty stream owes the whole DONE/count reply. Supply is
necessary for *any* terminal pulse schedule, not an assumption inferred
from the UART receipt. The successful cost includes the scrub. -/
structure Stopped (ram : Bytes) (x : XSt) (inputs : Controller.Inputs)
    (st d : Status) (j : Nat) (h : Header) (tr : Stream.Trace) (u : Sys.KResident.State)
    (book : Book) (s : S) (lo hi : Nat) : Prop extends
    Done.Paid ram x inputs st d j h tr u book s lo hi where
  available : ∀ ie f, (∃ q v rs, execute x ie st d f q = some (v,rs) ∧ Terminal v) ↔
    Mask.Enough f s.reads (lo-s.reads-1)
  reply : ∀ f, Mask.Enough f s.reads (lo-s.reads-1) →
    ∃ t, Done.Reply x st d f s (stopCost s.reads lo hi j st) j true (Traffic.send (done 0)) t ∧
    ∀ ie, let n := Enroll.price s.reads h + (stopCost s.reads lo hi j st + 20524)
          let v := State.scrub t (last t true)
          Limit x ie st d f n v ∧ ∀ q, ticks q = n →
            let z := Nonce.Shared.traffic x q
            let r := install z.1 v
            execute x ie st d f q = some (r,z.2) ∧ Terminal r ∧
            output x r = some (0xf4,Scrub.codeFor true) ∧ reads r = j ∧
            cursor r = (Traffic.stream false (Traffic.schedule h [])).length ∧
            Bus.sent r = Traffic.stream true (Traffic.schedule h []) ∧
            memory r = wipe resident z.1 ∧ Cleared (memory r)

theorem stopped {ram cpu plan x inputs st d j h tr u book s lo hi}
    (boot : Startup.Run ram cpu plan x) (p : Done.Paid ram x inputs st d j h tr u book s lo hi) :
    Stopped ram x inputs st d j h tr u book s lo hi := by
  refine ⟨p,fun ie f => (attainable boot).trans (p.iff_irq f ie),?_⟩
  intro f supply
  obtain ⟨t,ans,rx,tx,fin⟩ := p.sent f supply
  refine ⟨t,ans,?_⟩
  intro ie n v
  have l := limit boot (fin ie)
  refine ⟨l,?_⟩
  intro q time z r
  obtain ⟨a,b,c,e,g,k,scrub⟩ := endpoint boot l q time
  have code : output x v = some (0xf4,Scrub.codeFor true) := ans.out
  exact ⟨a,b,c.trans code,e.trans ans.cursor,g.trans rx,k.trans tx,
    scrub (by rw [code]; exact Option.some_ne_none _)⟩

#print axioms Stopped
#print axioms stopped

end FormLang.Architecture.ServiceResidentWitnessElf.Done.Bus
