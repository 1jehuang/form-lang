import FormLang.Architecture.ServicePilotCutTx

namespace FormLang.Architecture.ServicePilotCutFinalHeader
open Sys.KService (Response)
open Sys.KServiceABI (Words)
open Sys.KServiceWindow (Window Packet)
open Sys.KServiceFraming (receive size incomplete)
open ServicePilotWireWindow (Bytes traffic)
open ServicePilotWirePoll (ByteOp bytes ops hello)
open ServicePilotWireStop (Refused)
open ServicePilotCutBytes (rxBytes rx_ops tx_ops)
open ServicePilotCapture (txBytes)
open ServicePilotWireCut (released replies)

private theorem truncated {xs : Bytes} {i : Nat}
    (short : receive xs = none ∨ ∃ lo hi, xs = [lo,hi] ∧ 268 < size lo hi)
    (lt : i < xs.length) : receive (xs.take i) = none := by
  match xs, i with
  | [], _ | [_], _+1 => simp at lt
  | [_], 0 | _ :: _ :: _, 0 | _ :: _ :: _, 1 => rfl
  | lo :: hi :: rest, j+2 =>
    simp only [List.length_cons] at lt
    rcases short with h | ⟨_,_,e,_⟩
    · simp only [receive] at h
      split at h
      · split at h
        · contradiction
        · simp only [List.take_succ_cons]
          apply incomplete _ _ _ (by assumption)
          simp only [List.length_take] at *
          omega
      · contradiction
    · cases e; simp at lt; omega

private theorem rx_append (a b : List ByteOp) : rxBytes (a ++ b) = rxBytes a ++ rxBytes b :=
  List.filterMap_append

private theorem tx_append (a b : List ByteOp) : txBytes (a ++ b) = txBytes a ++ txBytes b :=
  List.filterMap_append

/-- Interrupting the final read before even an overflow can be recognized
leaves only the earlier window paid, with every earned reply sent. -/
theorem recover {n : Nat} {w t : Words} {qs : List Packet} {rs : List (Nat × Response)}
    {xs : Bytes} {here tail : List ByteOp} {bad : ByteOp}
    (win : Window w qs rs t) (bound : qs.length < n) (room : n ≤ w.slots.toNat)
    (credit : n ≤ w.aSlots.toNat) (small : w.aSlots.toNat ≤ 256)
    (short : receive xs = none ∨ ∃ lo hi, xs = [lo,hi] ∧ 268 < size lo hi)
    (eq : bytes (.rx xs) = here ++ bad :: tail) :
    let moved := bytes hello ++ (ops (traffic w.aSlots.toNat qs rs) ++ here)
    Refused n w (rxBytes moved) ⟨qs,.short⟩ ∧ ServicePilotCutTx.Balance w ⟨qs,.short⟩ moved bad := by
  intro moved
  have lt : here.length < xs.length := by
    have len := congrArg List.length eq
    simp [bytes] at len
    omega
  have pre : here = (bytes (.rx xs)).take here.length := by rw [eq,List.take_left]
  have mem : bad ∈ bytes (.rx xs) := by rw [eq]; simp
  rw [bytes,List.mem_map] at mem
  obtain ⟨_,_,rfl⟩ := mem
  obtain ⟨input,output⟩ := released win w.aSlots.toNat []
  constructor
  · unfold moved
    rw [ServicePilotCutRx.skip,rx_append,rx_ops,input]
    refine ⟨bound,rs,t,xs.take here.length,win,?_,truncated short lt⟩
    rw [pre]
    simp [rxBytes,bytes,← List.map_take,Function.comp_def,Nat.min_eq_left (Nat.le_of_lt lt)]
  · have quiet : txBytes here = [] := by
      rw [pre]; simp [txBytes,bytes,← List.map_take,Function.comp_def]
    have receipts := (ServicePilotMailWindow.realizes win (Nat.le_trans (Nat.le_of_lt bound) room)
      (Nat.le_trans (Nat.le_of_lt bound) credit) small).2.2
    rw [List.append_nil,replies,List.append_nil] at output
    have full : txBytes moved = ServicePilotCutTx.owed w ⟨qs,.short⟩ := by
      unfold moved
      rw [tx_append,tx_append,quiet,List.append_nil,tx_ops,← output,ServicePilotCutTx.owed]
      simp only [ServicePilotMailStop.events,ServicePilotMailStop.trailing,List.append_nil,
        ServicePilotMailStop.start,receipts]
      rfl
    exact ⟨⟨[],by rw [List.append_nil,full]⟩,iff_of_true full rfl,by rw [full]; simp⟩

#print axioms recover
end FormLang.Architecture.ServicePilotCutFinalHeader
