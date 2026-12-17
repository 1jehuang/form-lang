import FormLang.Architecture.ServiceResidentRoundtripSession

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
/-- Local cuts of the turn invoice. Search and packet reads keep their
actual incoming CPUs. For a service cut, 'run.path.cut' supplies the
row-local selector, admission, service, publication and wire evidence,
or the terminal path. The billing index has no transition surcharge. -/
inductive Cut (ram : BootByteWalk.Bytes) (origin : XSt) (h : Header) (f : Controller.Inputs)
    (ie : Bool) (u w : Status) (irq : Mask.Supply) (p : Port) (rows : List Row) : Nat → Prop where
  | writer {k target i ph view} (path : Write origin p u w k target) (le : i ≤ k)
      (slice : Notify.Slice origin p.cpu p.count ie u p.io.reads p.io.rx p.io.sent i (k-i) ph view) :
      Cut ram origin h f ie u w irq p rows i
  | reader {k s n t i ph q} (sent : Write origin p u w k (.send s))
      (read : Renew.Decision origin p.count u w irq s n t) (le : i ≤ n + Done.extra t)
      (slice : Renew.Slice origin p.count ie u w irq s i (n+Done.extra t-i) ph q) :
      Cut ram origin h f ie u w irq p rows (k+i)
  | asleep {k s n t i v} (sent : Write origin p u w k (.send s))
      (miss : Mask.Stuck u w irq s n t) (le : i ≤ n)
      (path : Mask.Path u w irq i s v) (rx : v.rx = s.rx) (live : ¬Mask.exit v.pc) :
      Cut ram origin h f ie u w irq p rows (k+i)
  | packet {k m s n endAt i t q} (a : Admit origin u w irq p k m s)
      (path : Refill.Outcome ram origin h p.index p.count p.bank s u w n endAt)
      (le : i ≤ n) (slice : Refill.Slice origin ie u w s i (n-i) t q) :
      Cut ram origin h f ie u w irq p rows (k+m+i)
  | service {k m s b j y v out i} (a : Admit origin u w irq p k m s)
      (run : BatchRun ram origin h f p.index p.count p.bank s u w b j y v rows out) (le : i ≤ invoice rows out) :
      Cut ram origin h f ie u w irq p rows (k+m+Submit.price b s.reads j+i)

variable {ram : BootByteWalk.Bytes} {origin : XSt} {h : Header} {f : Controller.Inputs}
variable {p q : Port} {s t y v : S} {u w : Status} {irq : Mask.Supply}
variable {i j k m n lo : Nat} {b : Batch} {bank : Bank} {ops : List Traffic.Op}
variable {rows : List Row} {out : End}
variable {dst : Result} {ok : Bool} {z : Scrub.S}
variable {xs ys : List Leg} {a : Leg}
variable {ie : Bool}

theorem writing {target} (path : Write origin p u w k target) (le : i ≤ k) :
    Cut ram origin h f ie u w irq p rows i := by
  obtain ⟨_,_,seen⟩ := path.reached ie le
  exact .writer path le seen

theorem reading (sent : Write origin p u w k (.send s))
    (read : Renew.Decision origin p.count u w irq s n t) (le : i ≤ k+(n+Done.extra t)) :
    Cut ram origin h f ie u w irq p rows i := by
  by_cases early : i < k
  · exact writing sent (Nat.le_of_lt early)
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt early)
  have within := Nat.le_of_add_le_add_left le
  obtain ⟨_,_,seen⟩ := read.slice ie within
  exact .reader sent read within seen

#print axioms Cut
#print axioms writing
#print axioms reading

end FormLang.Architecture.ServiceResidentWitnessElf.Roundtrip
