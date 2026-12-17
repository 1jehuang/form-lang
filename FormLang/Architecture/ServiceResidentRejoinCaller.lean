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
open ServicePilotReturn (order)
open ServicePilotFrame
variable {c : XSt}

private def push (r : Nat) (x : XSt) : XSt :=
  let p := x.r RSP - 8
  (x.set RSP p).setM p (x.r r)

private theorem pushes (m : Bytes) (r : ServicePilotCallerFrame.Stack c)
    (rs : List Nat) (h : rs.length ≤ 6) :
    rs.foldr push (put m c) = put m (rs.foldr push c) ∧
    (rs.foldr push c).r RSP = c.r RSP - 8 * rs.length := by
  induction rs with
  | nil => simp
  | cons a rs ih =>
    rw [List.length_cons] at h
    obtain ⟨eq, sp⟩ := ih (by omega)
    let y := rs.foldr push c
    have hp : reserved (y.r RSP - 8) := by
      obtain ⟨lo, hi, _⟩ := r
      unfold reserved y
      omega
    rw [List.foldr_cons, eq, List.foldr_cons]
    constructor
    · exact store m (y.set RSP (y.r RSP - 8)) hp (y.r a)
    · simp only [push, setM_r, set_r, ite_true, sp, List.length_cons]
      omega

private def writes (y : XSt) : XSt :=
  ((y.setM 0x117010 (y.r RSP)).setM 0x109028 3).setM 0x109000 (BootPair.token false)

open ServicePilotEnter (imm) in
private theorem layout (x : XSt) : ServicePilotCallerFrame.before x =
    writes (order.foldr push x) := by
  unfold ServicePilotCallerFrame.before ServicePilotCallerFrame.publish ServicePilotCallerFrame.prologue
  rw [show imm ServicePilotEnter.bytes 0x440 = 0x117010 by decide +kernel,
      show imm ServicePilotEnter.bytes 0x4e8 = 0x109028 by decide +kernel,
      show imm ServicePilotEnter.bytes 0x4ec = 3 by decide +kernel,
      show imm ServicePilotEnter.bytes 0x4f4 = 0x109000 by decide +kernel,
      show imm ServicePilotEnter.bytes 0x4f8 = BootPair.token false by decide +kernel]
  rfl

theorem before (m : Bytes) (r : ServicePilotCallerFrame.Stack c) :
    ServicePilotCallerFrame.before (put m c) = put m (ServicePilotCallerFrame.before c) := by
  rw [layout, layout, (pushes m r order (by decide)).1]
  unfold writes
  rw [store m _ (show reserved 0x117010 by unfold reserved; omega),
      store m _ (show reserved 0x109028 by unfold reserved; omega),
      store m _ (show reserved 0x109000 by unfold reserved; omega)]
  rfl

#print axioms before
end FormLang.Architecture.ServiceResidentWitnessElf.Rejoin
