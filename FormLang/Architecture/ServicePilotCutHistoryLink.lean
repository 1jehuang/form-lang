import FormLang.Architecture.ServicePilotBootWindow
import FormLang.Architecture.ServicePilotMailStop

/-! A paid packet prefix locates the stopped machine in a completed guest history.
The mailbox can still owe a release at the very same guest endpoint. -/
namespace FormLang.Architecture.ServicePilotCutHistoryLink
open Backend.X64 (XSt)
open Sys.KServiceMailbox
open Sys.KServiceABI (Words)
open Sys.KServiceWindow (Packet)
open BootByteWalk (Bytes)
open ServicePilotHistory (History Schedule)
open ServicePilotRecurring (counter Cleared)
open ServicePilotMailbox (calls replies)
open ServicePilotMailExamples (serial)
open ServicePilotWireStop (Cut)
open ServicePilotMailStop (events)
open ServicePilotBootWindow (Prefix offered port)

variable {c : Cut} {ps : List Packet}

private theorem go_append (n : Nat) (as bs : List Packet) :
    ServicePilotMailWindow.events.go n (as ++ bs) =
      ServicePilotMailWindow.events.go n as ++ ServicePilotMailWindow.events.go (n - as.length) bs := by
  induction as generalizing n with
  | nil => simp [ServicePilotMailWindow.events.go]
  | cons p as ih => simp [ServicePilotMailWindow.events.go, ih, Nat.sub_sub, Nat.add_comm]

theorem events_prefix (hp : c.paid <+: ps) : events serial c <+: offered ps := by
  obtain ⟨bs,rfl⟩ := hp
  have eq := go_append serial.aSlots.toNat c.paid bs
  change offered (c.paid ++ bs) = ServicePilotMailWindow.events serial c.paid ++ _ at eq
  rw [eq, ServicePilotMailStop.schedule, List.append_assoc]
  exact ⟨_,rfl⟩

variable {ram : Bytes} {x w mid y w' mid' y' : XSt} {f : Schedule} {u : Words}
  {k l k' l' : Nat}

theorem link (cut : Prefix ram x f (events serial c) w mid y k l)
    (run : ServicePilotBootWindow.Run ram x f ps u w' mid' y' k' l') (hp : c.paid <+: ps) :
    w = w' ∧ mid = mid' ∧ k = k' ∧ counter y = 4 + (calls port (events serial c)).length ∧
    Cleared y ∧ ∃ bs b, offered ps = events serial c ++ bs ∧ l' = l + b ∧
      let d := (events serial c).foldl act port
      History ram f (counter y) y (calls d bs) (replies d bs) y' b := by
  obtain ⟨bs, split⟩ := events_prefix hp
  have full := run.toPrefix
  obtain ⟨rfl,_⟩ := Backend.X64.ret_det cut.reset.ret cut.reset.steps full.reset.steps
  obtain ⟨_,rfl,rfl⟩ := cut.first.unique full.first
  rw [← split] at full
  obtain ⟨z,a,b,left,right,sum,count,clean⟩ := full.at_cut
  obtain ⟨_,rfl,rfl⟩ := cut.second.unique left
  exact ⟨rfl,rfl,rfl,count,clean,bs,b,split.symm,sum,right⟩

/-- A final release changes no guest calls, even when it is still outstanding. -/
theorem endpoint (cut : Prefix ram x f (events serial c) w mid y k l)
    (run : ServicePilotBootWindow.Run ram x f ps u w' mid' y' k' l') (heq : c.paid = ps) :
    w = w' ∧ mid = mid' ∧ y = y' ∧ k = k' ∧ l = l' := by
  apply cut.agree run.toPrefix
  rw [← heq, offered, ServicePilotMailStop.schedule, ServicePilotMailbox.calls_append]
  have silent (d : Device) (t : UInt64) : calls d [.release false t] = [] := rfl
  have idle (d : Device) : calls d [] = [] := rfl
  cases c.reason <;> simp [ServicePilotWireStop.Reason.extra, silent, idle]

end FormLang.Architecture.ServicePilotCutHistoryLink
