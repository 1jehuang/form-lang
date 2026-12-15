import FormLang.Architecture.ServiceResidentRaw

/-! The pre-wipe resident bank at the last decision. Every cut comes either
from a complete service sweep (whether or not NEXT was sent) or from an
individual publication. No successful future echo is required. -/
namespace FormLang.Architecture.ServiceResident.Charge
open Backend.X64 Sys.KResident ServiceResidentWitnessElf
open ServiceResidentWitnessElf.Traffic (Op Walk)
open ServicePilotWirePoll (Status)
open Sys.KReady.Progress (Round)

variable {ram : BootByteWalk.Bytes} {x y v : XSt} {f : Controller.Inputs} {h : Header}
  {input output : Bytes} {bs : List Batch} {rs : List Round} {es pre post : List Entry}
  {s : State} {k : Nat} {b : Batch} {e : Entry} {status : Status} {i j : Nat} {xs : List Op}
variable {raw wire bad : Bytes} {front ops : List Op} {d : Nat → UInt8} {pass : Bool}

open ServiceResidentCalls (work)
open ServicePilotRecurring (counter)

inductive At (ram : BootByteWalk.Bytes) (x : XSt) (f : Controller.Inputs) (h : Header) :
    List Entry → XSt → Prop where
  | boundary {input output bs rs es s y k : _}
      (path : Online ram x f h input output bs rs es s y k) : At ram x f h es y
  | publication {input output bs rs es s y k b pre e post v : _}
      (path : Online ram x f h input output bs rs es s y k) (ok : Batch.Valid h s b)
      (prefixEq : (play s b).entries = pre ++ e::post)
      (cut : Abort.Cut ram x f h es y b pre e post v) : At ram x f h (es ++ (pre ++ [e])) v

structure Snapshot (ram : BootByteWalk.Bytes) (x : XSt) (h : Header) (es : List Entry) (v : XSt) : Prop where
  armed : Startup.Armed ram x
  valid : h.Valid
  state : ∃ t fs, History 0 (bank h.accounts) es es.length t ∧
    Controller.Live ram h.nonce es.length t fs v
  clean : Controller.CleanStage v
  meter : Controller.Measured (Controller.start x h) es v (es.map billed).sum
  channels : ∀ e ∈ es, e.frame.owner < 16 ∧ h.enabled.testBit e.frame.owner ∧ e.frame.packet.length ≤ 268

theorem Snapshot.online (p : Online ram x f h input output bs rs es s y k) :
    Snapshot ram x h es y := by
  have done := p.close
  have tr := done.wire.history
  have eq : s.count = es.length := by simpa using tr.numbers.1
  refine ⟨done.armed,p.state.2.1,⟨bank s.accounts,[],?_,?_⟩,p.vacant.stage,?_,done.wire.channels⟩
  · rwa [← eq]
  · rw [← eq]; exact done.run.live
  · rw [billed_total,← done.price_exact.1]; exact done.run.measure

theorem At.snapshot (a : At ram x f h es v) : Snapshot ram x h es v := by
  cases a with
  | boundary p => exact .online p
  | @publication _ _ _ _ prev _ _ _ _ left current right _ p ok eq cut =>
    have before := Snapshot.online p
    obtain ⟨t,tr,live,_⟩ := cut.ledger
    have len : current.number = (prev ++ (left ++ [current])).length := by simpa using tr.numbers.1
    refine ⟨before.armed,before.valid,⟨t,right.map Entry.frame,?_,?_⟩,cut.clean.stage,?_,?_⟩
    · rwa [← len]
    · rw [← len]; exact live
    · rw [List.map_append,List.sum_append]; exact before.meter.append cut.meter
    · refine List.forall_mem_append.mpr ⟨before.channels,?_⟩
      intro e he
      apply ok.channel
      rw [eq,← List.singleton_append (x := current) (l := right),← List.append_assoc]
      exact List.mem_append_left _ he

theorem Snapshot.numbered (a : Snapshot ram x h es v) :
    v.m.mem 0x11b400 = es.length ∧ v.m.mem 0x11b408 = h.nonce ∧
    counter v = (es.filterMap work).length := by
  obtain ⟨_,_,_,live⟩ := a.state
  exact ⟨live.seq,live.boot,by rw [a.meter.count,(Controller.boot a.valid a.armed).2.2,Nat.zero_add]⟩

theorem Snapshot.rows (a : Snapshot ram x h es v) (i : Nat) (hi : i < 16) :
    let row := Admission.account Admission.bankLayout v i
    row.fuel + ((owned i es).map Entry.charge).sum = (bank h.accounts i).fuel ∧
    row.epoch = (bank h.accounts i).epoch +
      ((owned i es).map fun t => Sys.KServiceLedger.tickets t.response).sum := by
  obtain ⟨_,_,tr,live⟩ := a.state
  dsimp only
  rw [live.held i hi]
  exact tr.accounting i

#print axioms Snapshot.online
#print axioms At.snapshot
#print axioms Snapshot.numbered
#print axioms Snapshot.rows
end FormLang.Architecture.ServiceResident.Charge
