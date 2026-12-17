import FormLang.Architecture.ServiceResidentRejoinFrame

namespace FormLang.Architecture.ServiceResidentWitnessElf.Rejoin
open Backend.X64
open Sys.KService (Bank Request)
open Sys.KResident (Entry)
open Sys.X86Trap (St)
open BootByteWalk (Bytes)
open ServicePilotLiveDecode (bytes)
open ServiceResidentDma (reserved)
open ServicePilotRestoreRaw (raw)
open Preemption (Device)
open Fence (Outside Probes)
open Interrupt (Mark Visit)
open Burst (put)
open ServiceResidentStage (Op Addr)

private theorem exec (m : Bytes) {i fall : Nat} {q : Request} {x : XSt} {op : Op}
    (owner : i < 16) (size : q.code.length ≤ 256) (h : Transfer.Permit i q x op) :
    op.exec (put m x) fall = put m (op.exec x fall) := by
  have addr (a : Addr) : a.eval (put m x) = a.eval x := by cases a <;> rfl
  cases op <;> try rfl
  case movzx rd a =>
    have hp : reserved (a.eval x) := by
      unfold reserved
      rcases h with e | ⟨k, hk, e⟩ <;> unfold Packet.data at e <;> omega
    rw [Op.exec, addr, byte m x hp]
    rfl
  case store64 a rs =>
    have hp : reserved (a.eval x) := by
      unfold reserved
      rcases h.1 with e | e | e | e | ⟨k, _, hk, e⟩ <;> omega
    rw [Op.exec, addr, store m x hp]
    rfl
  case store8 a rs =>
    have hp : reserved (cell (a.eval x)) := by
      rw [show a.eval x = 0x11afb7 from h]
      exact ⟨by decide, by decide⟩
    simp only [Op.exec, addr, word m x hp, store m x hp]
    rfl
  case call target =>
    have hp : reserved (x.r RSP - 8) := by rw [h.1]; exact ⟨by decide, by decide⟩
    exact store m (x.set RSP (x.r RSP - 8)) hp fall

theorem path (m : Bytes) {i p pc n : Nat} {q : Request} {x y : XSt}
    (owner : i < 16) (size : q.code.length ≤ 256) (r : Transfer.Path i q p x pc y n) :
    ServiceResidentStage.Trace p (put m x) pc (put m y) n := by
  induction r with
  | done => exact .done
  | @step p x op fall dest _ _ _ fetch rip permit _ ih =>
    refine .step (p' := dest) fetch ?_ ?_
    · cases op <;> exact rip
    · rw [exec m owner size permit]
      exact ih

#print axioms path

end FormLang.Architecture.ServiceResidentWitnessElf.Rejoin
