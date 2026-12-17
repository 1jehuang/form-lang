import FormLang.Architecture.ServiceResidentFenceChain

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

theorem cursor {l : Circulate.Link} (c : Chain ram origin h f st d n bank es first x io rows out)
    (seen : rows.foldl Circulate.follow (some ⟨first,x,io,bank⟩) = some l) : Outside x l.cpu := by
  induction c with
  | done | full =>
    simp only [List.foldl_nil, Option.some.injEq] at seen
    subst l
    exact Outside.same rfl
  | refused _ erased =>
    obtain ⟨_,_,rfl,_⟩ := erased
    contradiction
  | more att _ ih => exact (posted att).wire.trans (ih seen)

theorem batch_cursor {l : Circulate.Link}
    (c : BatchRun ram origin h f i n bank s st d b j t v rows out)
    (seen : rows.foldl Circulate.follow (some ⟨true,machine t,Repeat.channels v,
      Sys.KResident.bank (Repeat.snapshot i n bank).accounts⟩) = some l) : Outside (machine s) l.cpu :=
  (loaded c.loaded).1.trans (cursor c.path seen)

#print axioms cursor
#print axioms batch_cursor

end FormLang.Architecture.ServiceResidentWitnessElf.Fence
