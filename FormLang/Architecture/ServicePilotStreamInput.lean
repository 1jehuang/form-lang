import FormLang.Architecture.ServicePilotProbeStream
import FormLang.Architecture.ServicePilotRejectionBytes

namespace FormLang.Architecture.ServicePilotProbeStream
open Backend.X64 (XSt)
open ServicePilotHistory (Schedule)
open ServicePilotTickHistory (Plans)
open ServicePilotProbeBoot (Plan)
open ServicePilotWireWindow (Bytes Block)
open ServicePilotWirePoll (Status account)
open ServicePilotPollRejected (front)
open ServicePilotCutBytes (rxBytes rx_ops)
open ServicePilotWireCut (received)
open ServicePilotFinalScan (Output)

private theorem prefixRx (s : Status) (log : List Block) :
    rxBytes (front s log).moved <+: received log := by
  have a := account s 1000000 0 (ServicePilotPollStop.plan log)
  have pre : (front s log).moved <+: ServicePilotPollStop.plan log := by
    cases ok : (front s log).success with
    | true => exact ⟨[], by rw [List.append_nil]; exact a.exact.mp ok⟩
    | false =>
      obtain ⟨bad,rest,eq⟩ := a.stop ok
      exact ⟨bad :: rest,eq.symm⟩
  have rx : rxBytes (front s log).moved <+: rxBytes (ServicePilotPollStop.plan log) :=
    pre.filterMap (fun (op : ServicePilotWirePoll.ByteOp) => if op.1 then none else some op.2)
  rw [ServicePilotPollStop.plan,rx_ops] at rx
  exact rx

variable {ram : BootByteWalk.Bytes} {x b mid y : XSt} {p : Plan} {f : Schedule} {plans : Plans}
  {s : Status} {bs : Bytes} {r : ServicePilotWirePoll.Result} {n d : Nat} {o : Output}

theorem Result.input (h : Result ram x p b f plans s bs r mid y n d o) :
    rxBytes r.moved <+: bs ∧ (rxBytes r.moved).length ≤ 1626 := by
  cases h with
  | @parsed dlg ps _ _ _ _ _ parsed =>
    have pre : rxBytes (ServicePilotSession.exchange s dlg).moved <+: received dlg.log :=
      prefixRx s dlg.log
    rw [parsed.wire.2.2.2,(ServicePilotWireCut.released parsed.protocol.window 6 []).1] at pre
    have bound := ServicePilotSerialSupply.peer_bound ps
    rw [parsed.wire.1] at bound
    exact ⟨pre.trans ⟨dlg.unread,parsed.wire.2.2.1.symm⟩,Nat.le_trans pre.length_le bound⟩
  | @rejected c log _ _ _ _ _ _ _ _ reached _ =>
    exact ⟨reached.bytes.1,Nat.le_trans (prefixRx s log).length_le
      (Nat.le_trans (Nat.le_add_right _ _) (ServicePilotSerialSupply.bound reached.wire))⟩

private theorem mappedByte {xs : Bytes} {data : Nat → UInt8} {k i : Nat}
    (pre : xs <+: (List.range k).map data) (hi : i < xs.length) : xs[i] = data i := by
  rw [pre.getElem hi,List.getElem_map,List.getElem_range]

theorem Result.byte {data : Nat → UInt8}
    (h : Result ram x p b f plans s (supply data) r mid y n d o) {i : Nat}
    (hi : i < (rxBytes r.moved).length) : (rxBytes r.moved)[i] = data i :=
  mappedByte (xs := rxBytes r.moved) (data := data) (k := 1626) h.input.1 hi

#print axioms Result.input
#print axioms Result.byte
end FormLang.Architecture.ServicePilotProbeStream
