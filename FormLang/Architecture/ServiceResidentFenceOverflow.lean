import FormLang.Architecture.ServiceResidentFenceObserve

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

theorem repeat_at {ph left y} (seen : Repeat.view ph = some y) (wipe : Repeat.cleanup left ph) :
    Alike (bytes y.base) (repeatImage ph y) := by
  cases ph with
  | prior p => exact image (ph := Refill.phase p) (left := left) seen wipe
  | failed q =>
    cases q with
    | post t =>
      cases t with
      | scrub src u =>
        obtain ⟨_, _, pref, _⟩ := wipe
        simp only [Repeat.view, Refusal.view, Option.some.injEq] at seen
        subst y
        simp only [repeatImage, response, pref.mem]
        exact partial_wipe src u.stores.length
      | _ => exact fun _ _ => rfl
    | _ => exact fun _ _ => rfl
  | _ => exact fun _ _ => rfl

theorem overflow_at {bad} (ov : Repeat.Overflow ram origin nonce bank e es x bad)
    (recov : Refusal.Recovery origin bad st d io.reads io.rx io.sent s)
    (ie : Bool) (irq : Mask.Supply) (le : k ≤ 20536) :
    ∃ ph y, Repeat.drive origin ie st d irq k (.issue io (Packet.entry x)) = some ph ∧
      Repeat.view ph = some y ∧ Alike (bytes x) (repeatImage ph y) := by
  obtain ⟨ph, run, y, seen, mem, wipe⟩ := Circulate.overflow_cut ov recov ie irq le
  refine ⟨ph, _, run, seen, ?_⟩
  have same : bytes x = bytes y := by
    funext addr
    simp only [bytes, Scrub.Low.byte, mem]
  rw [same]
  exact repeat_at seen wipe

#print axioms repeat_at
#print axioms overflow_at

end FormLang.Architecture.ServiceResidentWitnessElf.Fence
