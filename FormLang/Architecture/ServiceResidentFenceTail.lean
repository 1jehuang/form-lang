import FormLang.Architecture.ServiceResidentFenceOverflow
import FormLang.Architecture.ServiceResidentFenceScanCut

namespace FormLang.Architecture.ServiceResidentWitnessElf.Fence
open Backend.X64
open Enroll (S machine)
open Sys.KResident (Header Batch Entry)
open Sys.KService (Bank)
open Sys.KServiceSession (Frame)
open ServicePilotWirePoll (Status)
open ServicePilotLiveDecode (bytes)
open ServiceResidentDma (reserved)
open ServiceResidentBus (Pulse ticks)
open ServiceResidentWipe
open Circulate (Row End Boundary BatchRun Attempt Chain)
open Roundtrip (Port Turn Session Leg Result Admit Arrive)
open Repeat (Channels)
open Resume (Work Report)
variable {ram : BootByteWalk.Bytes} {cpu origin x y z : XSt} {plan : ServicePilotProbeBoot.Plan}
variable {ie : Bool} {st d : Status} {irq : Mask.Supply} {q : List Pulse}
variable {h : Header} {b : Batch} {s t v w : S} {i j k l m n r nonce : Nat}
variable {f : Controller.Inputs} {bank : Bank} {e : Entry} {es : List Entry} {a : Report}
variable {rows : List Row} {out : End} {io : Channels} {first : Bool}
variable {xs : List Leg} {dst : Result} {p : Port} {u : Scrub.S}

inductive Tail (origin : XSt) (ie : Bool) (st d : Status) (irq : Mask.Supply)
    (l : Circulate.Link) : End → Nat → BootByteWalk.Bytes → Prop where
  | vacant {i y j q : _} (first : l.first = false) (le : j ≤ 286)
      (run : Advance.run j (Circulate.start false l.cpu) = some q)
      (keep : Advance.Keeps l.cpu q.cpu)
      (rest : Advance.run (286-j) q = some (.caller ⟨0x11eb26,y⟩)) :
      Tail origin ie st d irq l (.next i y l.io) j (bytes q.cpu)
  | selector {c b sel j q : _} (pick : Circulate.Selection l.first l.cpu sel c)
      (lt : j < Circulate.cost l.first c)
      (run : Advance.run j (Circulate.start l.first l.cpu) = some q) :
      Tail origin ie st d irq l (.full l.first c b) j (bytes q.cpu)
  | recovery {c b sel k ph y : _} (pick : Circulate.Selection l.first l.cpu sel c)
      (le : k ≤ 20536)
      (run : Repeat.drive origin ie st d irq k (.issue l.io (Packet.entry sel)) = some ph)
      (seen : Repeat.view ph = some ⟨l.io.reads,l.io.rx,l.io.sent,y⟩)
      (mem : y.m.mem = sel.m.mem) (wipe : Repeat.cleanup (20536-k) ph) :
      Tail origin ie st d irq l (.full l.first c b) (Circulate.cost l.first c + k)
        (repeatImage ph ⟨l.io.reads,l.io.rx,l.io.sent,y⟩)

theorem tail {l : Circulate.Link} {mem} (c : Tail origin ie st d irq l out j mem) :
    Alike (bytes l.cpu) mem := by
  cases c with
  | vacant _ _ _ keep _ => exact (scan keep).byte
  | selector pick lt run =>
    obtain ⟨q, eq, keep⟩ := select_at pick lt
    cases Option.some.inj (eq.symm.trans run)
    exact keep.byte
  | recovery pick _ _ seen mem wipe =>
    exact ((scheduler pick.pick.frame).trans (Outside.same mem)).byte.trans (repeat_at seen wipe)

theorem ending {l : Circulate.Link}
    (c : Circulate.Ending ram origin h st d n es (some l) out) (ie : Bool)
    (irq : Mask.Supply) (le : j ≤ out.extra) : ∃ mem, Tail origin ie st d irq l out j mem := by
  have cut := Circulate.tail_cut c ie irq le
  cases out with
  | next i y dst =>
    obtain ⟨x,s,q,eq,run,keep,_,rest⟩ := cut
    cases Option.some.inj eq
    exact ⟨_, .vacant rfl le run keep rest⟩
  | full first c b =>
    obtain ⟨x,s,io,sel,eq,pick,_,_,part⟩ := cut
    cases Option.some.inj eq
    rcases part with ⟨lt,q,run,_⟩ | ⟨k,ph,rfl,cap,run,y,seen,mem,wipe⟩
    · exact ⟨_, .selector pick lt run⟩
    · exact ⟨_, .recovery pick cap run seen mem wipe⟩
  | refused last => exact absurd cut.2.1 (by simp)

#print axioms tail
#print axioms ending
end FormLang.Architecture.ServiceResidentWitnessElf.Fence
