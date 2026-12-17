import FormLang.Architecture.ServiceResidentRoundtripPort

namespace FormLang.Architecture.ServiceResidentWitnessElf.Roundtrip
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
/-- The first input to this writer is the absolute state of both streams,
not the origin of a newly sampled driver. -/
abbrev Write (origin : XSt) (p : Port) (u w : Status) :=
  Notify.Finish origin p.cpu p.count u w p.io.reads p.io.rx p.io.sent

/-- The reader stops at the *actual* packet-search instruction. Keep the
mask cost separate; its low poll has no fixed deadline. -/
inductive Admit (origin : XSt) (u w : Status) (irq : Mask.Supply) (p : Port) :
    Nat → Nat → S → Prop where
  | search {k s lo t} (sent : Write origin p u w k (.send s))
      (pick : Done.Choice u w irq s lo t) (nz : Mask.pair w s ≠ 0) :
      Admit origin u w irq p k (Mask.acceptedCost (lo-s.reads) (t.reads-lo)) t

/-- Only the next live port permits further service. A silent mask input
has unbounded finite cuts; a missing interrupt has a last defined cut.
Neither of those cases is an executed OUT. -/
inductive Result where
  | next (q : Port)
  | quiet (s : S)
  | parked (s : S) (n : Nat) (t : S)
  | exit (ok : Bool) (base : S) (wipe : Scrub.S)

/-- Interpret the continuation of the last ACK, or the two failure
branches. The new bank comes from the exact history of this CALL. -/
inductive Arrive (ram : BootByteWalk.Bytes) (origin : XSt) (h : Header)
    (p : Port) (rows : List Row) : End → Result → Prop where
  | drained {i cpu io bank}
      (history : History p.count (Sys.KResident.bank (Repeat.snapshot p.index p.count p.bank).accounts)
        (rows.map Row.entry) (p.count + rows.length) bank)
      (ready : Ready ram origin h ⟨i,p.count+rows.length,bank,cpu,io⟩) :
      Arrive ram origin h p rows (.next i cpu io) (.next ⟨i,p.count+rows.length,bank,cpu,io⟩)
  | exhausted {first c t} : Arrive ram origin h p rows (.full first c t) (.exit false t (Done.last t false))
  | refused {t z} : Arrive ram origin h p rows (.refused (.post (.scrub t z))) (.exit false t z)

/-- The two charges are non-wait work and the variable mask-reader clock
(respectively). For a quiet input we charge through arrival at the reader;
for a missing wake, through the last defined step. The guest component of
an invoice is a certified reference charge, not hardware cycles. -/
inductive Turn (ram : BootByteWalk.Bytes) (origin : XSt) (h : Header) (f : Controller.Inputs)
    (u w : Status) (irq : Mask.Supply) (p : Port) : List Row → Nat → Nat → Result → Prop where
  | broken {k t z} (failed : Write origin p u w k (Notify.post (.scrub t z))) :
      Turn ram origin h f u w irq p [] k 0 (.exit false t z)
  | quiet {k s} (sent : Write origin p u w k (.send s)) (idle : Mask.Forever u w irq s) :
      Turn ram origin h f u w irq p [] k 0 (.quiet s)
  | parked {k s n t} (sent : Write origin p u w k (.send s)) (miss : Mask.Stuck u w irq s n t) :
      Turn ram origin h f u w irq p [] k n (.parked s n t)
  | stop {k s n t} (sent : Write origin p u w k (.send s))
      (read : Renew.Decision origin p.count u w irq s n t) (ret : t.pc = 0x1003da) :
      Turn ram origin h f u w irq p [] (k + Done.extra t) n
        (.exit (decide (t.ax = 1)) t (Done.last t (decide (t.ax = 1))))
  | declined {k m s n t z} (input : Admit origin u w irq p k m s)
      (read : Refill.Outcome ram origin h p.index p.count p.bank s u w n (.scrub t z)) :
      Turn ram origin h f u w irq p [] (k+n) m (.exit false t z)
  | served {k m s b j y v rows out dst} (input : Admit origin u w irq p k m s)
      (run : BatchRun ram origin h f p.index p.count p.bank s u w b j y v rows out)
      (last : Arrive ram origin h p rows out dst) :
      Turn ram origin h f u w irq p rows (k + (Submit.price b s.reads j + invoice rows out)) m dst

#print axioms Write
#print axioms Admit
#print axioms Result
#print axioms Arrive
#print axioms Turn

end FormLang.Architecture.ServiceResidentWitnessElf.Roundtrip
