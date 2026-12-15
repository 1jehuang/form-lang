import FormLang.Architecture.ServicePilotWireStop

/-! Buffered inputs from `scripts/proof-witness/serial_pilot.py`, starting
after MAIL. A short input ends at the modeled cutoff. These are wire model
regressions, not claims about UART delivery, timing or physical execution. -/
namespace FormLang.Architecture.ServicePilotStopExamples
open Sys.KServiceWindow (Packet)
open ServicePilotMailExamples (serial regular)
open ServicePilotWireWindow (Bytes loop peer)
open ServicePilotWireStop (Cut stop)

/-- Paid packets count committed slots, including a reply still awaiting
its echo. They need not all be guest invocations. -/
structure Rejected (bs : Bytes) (c : Cut) (ps : List Packet) (n : Nat) : Prop where
  cut : stop 6 serial bs = some c
  rejected : loop 6 serial bs = none
  paid : c.paid = ps
  length : c.paid.length = n

private theorem from_cut {bs : Bytes} {c : Cut} {ps : List Packet} {n : Nat}
    (h : stop 6 serial bs = some c) (paid : c.paid = ps) (length : c.paid.length = n) :
    Rejected bs c ps n :=
  ⟨h,(ServicePilotWireStop.sound h (by decide) (by decide) (by decide)).1,paid,length⟩

/-- INC in CASES, with its independent little-endian length and payload below. -/
def inc : Packet := regular[0]'(by decide)
def incFrame : Bytes := [13,0, 0,0,0,0,0,0,0,0, 0,41,1,0,1]
def stale : Bytes := incFrame ++ [5] ++ incFrame ++ [5]

theorem partial_frame : Rejected [12,0,0] ⟨[],.short⟩ [] 0 :=
  from_cut rfl rfl rfl

theorem oversized_header : Rejected [13,1] ⟨[],.oversized⟩ [] 0 :=
  from_cut rfl rfl rfl

theorem missing_ack : Rejected incFrame ⟨[],.missing inc⟩ [inc] 1 :=
  from_cut rfl rfl rfl

/-- The second reply needs ticket 4. No queued bytes can repair the replay. -/
theorem stale_ack_suffix (suffix : Bytes) :
    Rejected (stale ++ suffix) ⟨[inc],.wrong inc 5⟩ [inc,inc] 2 :=
  from_cut rfl rfl rfl

theorem stale_ack : Rejected stale ⟨[inc],.wrong inc 5⟩ [inc,inc] 2 :=
  stale_ack_suffix []

/-- Keep all six CASES frames and tickets 5 through 1, omitting only the
final 0 echo for the cancellation. All six slots are already paid. -/
theorem missing_last_ack : Rejected (peer 6 regular).dropLast
    ⟨regular.take 5,.missing (regular[5]'(by decide))⟩ regular 6 :=
  from_cut rfl rfl rfl

#print axioms partial_frame
#print axioms oversized_header
#print axioms missing_ack
#print axioms stale_ack_suffix
#print axioms stale_ack
#print axioms missing_last_ack

end FormLang.Architecture.ServicePilotStopExamples
