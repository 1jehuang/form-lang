import FormLang.Architecture.ServiceResidentReusePlan

namespace FormLang.Architecture.ServiceResident.Grant.Restart.Reuse
open Backend.X64 (XSt)
open ServiceResidentWitnessElf
open Sys.KResident Sys.KResident.Review
open Sys.KResident.Rate (Snapshot Record)
open ServiceResidentBus (Pulse ticks events)
open Hardware.ServiceDma (Reply)
open ServiceResidentDma (Event)
open ServicePilotLiveDecode (bytes)

open BootByteWalk renaming Bytes → Ram

/-- Exact CPU pulse budget for a first-ready successful opening. -/
def opening (h : Header) := 1960 + 234*h.accounts.length

def state (y : XSt) := Return.afterRet (returnState y 0x21)

/-- A real output of the projected terminal interpreter. Both windows
use the same visit plan, from the supplied RAM to its actual wiped bytes. -/
structure Run (w : Plan) (ram : Ram) (h : Header) (bs : List Batch) (t : Stream.Trace)
    (u : Sys.KResident.State) (n : Book) (x : XSt) (s : Enroll.S) (y : XSt)
    (m : Ram) (rs : List Reply) : Prop where
  boot : Startup.Run ram w.cpu w.setup x
  receipt : Raw.Receipt ram x w.inputs (fun _ => 0x21) (offered t.input w.tail) (bs.length+1)
    (t.input.length + t.output.length) (Traffic.schedule h bs) .stopped
  body : ∃ front rounds k back,
    Enroll.Fabric.execute x w.enter (fun _ => 0x21) (offered t.input w.tail) (w.front (opening h)) =
      some (.header s,front) ∧
    Outer.Served ram x w.inputs (fun _ => 0x21) (t.input.length + t.output.length) h bs t u n
      (w.front (opening h)) s front rounds y k ∧
    ServiceResidentBus.executeAt (state y) 0x1003da w.leave ServiceResidentBus.faithful w.back =
      some (ServiceResidentWipe.Scrub.final resident (state y).r true,m,back) ∧ rs = front ++ back
  cleared : ServiceResidentWipe.Cleared m
  device : Outer.Trace ram w.actions m rs

/-- The row is identified by the recovered principal slot on this boot.
Snapshots, including bucket evidence, remain external. -/
def One (w : Plan) (ram : Ram) (b : Visit) (a z : Snapshot)
    (m : Ram) (rs : List Reply) (es : List Entry) : Prop :=
  ∃ h init bs t u n x s y, start? b.header b.initial = some (h,init) ∧
    init.lookup b.slot = some a ∧ Approved h h.start init b.turns u n ∧
    Verified h init b.turns u n bs t ∧ z = view n b.slot ∧ es = owned b.slot t.entries ∧
    Run w ram h bs t u n x s y m rs

#print axioms Run
#print axioms One

end FormLang.Architecture.ServiceResident.Grant.Restart.Reuse
