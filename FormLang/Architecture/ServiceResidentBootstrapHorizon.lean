import FormLang.Architecture.ServiceResidentBootstrapRun

namespace FormLang.Architecture.ServiceResidentWitnessElf.Bootstrap
open Backend.X64
open ServicePilotWirePoll (Status)
open Enroll (S machine)
open Packet (Code)
open Sys.KService (Bank)
open Sys.KResident (Header Batch Entry State play Store History play_history)
open Sys.KReady.Progress (Call Round Drain Fragment Invocation drain_play maskFlag)
open ServicePilotRecurring (counter)
open ServicePilotLiveDecode (bytes)
open Sys.KService (Request)
open Sys.KServiceSession (Frame)
open Repeat (Channels)
open Resume (Work Report)
open Circulate (Boundary Credit BatchRun Row End invoice)
open ServiceResidentWipe
open Roundtrip (Port Ready Turn Session Safe Final records Leg)
open ServiceResidentBus (Pulse ticks)
open Enroll.Fabric (overlay)
open Roundtrip (Result)
variable {ram : BootByteWalk.Bytes} {cpu x : XSt} {plan : ServicePilotProbeBoot.Plan}
variable {ie : Bool} {st d : Status} {irq : Mask.Supply} {q : List Pulse}
variable {h : Header} {b : Batch} {s y v : S} {j n : Nat}
variable {f : Controller.Inputs} {rows : List Row} {out : End}
variable {xs : List Leg} {dst : Result}

private theorem firstDebit {i cpu io}
    (r : BatchRun ram x h f 15 0 (Sys.KResident.bank h.accounts) s st d b j y v rows (.next i cpu io)) :
    ∃ a bank, History 0 (Sys.KResident.bank h.accounts) (rows.map Row.entry) rows.length a ∧
      (∀ i, i < 16 → bank i = a i) ∧ Ready ram x h ⟨i,rows.length,bank,cpu,io⟩ := by
  obtain ⟨bank,hist,live⟩ := Roundtrip.drained r rfl
  rw [Nat.zero_add] at hist live
  obtain ⟨a,start,same⟩ := Roundtrip.rebase hist (fun e he => (Roundtrip.enabled r e he).1)
    (fun i hi => Repeat.account 15 0 (Sys.KResident.bank h.accounts) hi)
  exact ⟨a,bank,start,same,live⟩

/-- A new turn is possible only after the last ACK of a complete drain.
Bound the number of *later* turns, not the idle low-byte poll within one. -/
theorem Source.horizon (r : Source ram x ie st d irq q v h b s j y)
    (f : Controller.Inputs) (n : Nat) :
    ∃ rows out xs dst, Run ram x ie st d irq q v h b s j y f rows out xs dst ∧
      xs.length ≤ n ∧ (Final dst ∨ xs.length = n) := by
  obtain ⟨rows,out,path⟩ := Circulate.batch r.credit r.ready f
  cases out with
  | next =>
    obtain ⟨_,_,hist,agree,port⟩ := firstDebit path
    obtain ⟨_,_,later,size,stop⟩ := Roundtrip.horizon port f st d irq n
    exact ⟨_,_,_,_,⟨r,path,.drained hist agree later⟩,size,stop⟩
  | full first c t =>
    have maxed := (path.path.volume.2.2.1 first c t rfl).2
    obtain ⟨pub,cap,_⟩ := path.budget
    omega
  | refused last =>
    obtain ⟨_,_,rfl,_⟩ := path.path.ending.2
    exact ⟨_,_,_,_,⟨r,path,.refused⟩,Nat.zero_le _,.inl trivial⟩

theorem Run.safe (r : Run ram x ie st d irq q v h b s j y f rows out xs dst) : Safe ram x h st d irq dst := by
  obtain ⟨_,first,ending⟩ := r
  cases ending with
  | drained _ _ later => exact later.safe
  | refused =>
    obtain ⟨_,_,eq,erase⟩ := first.path.ending.2
    cases eq
    exact erase

#print axioms Source.horizon
#print axioms Run.safe

end FormLang.Architecture.ServiceResidentWitnessElf.Bootstrap
