import FormLang.Architecture.ServiceResidentConformCompat

namespace FormLang.Architecture.ServiceResidentWitnessElf.Conform
open Backend.X64
open ServicePilotWirePoll (Status)
open Enroll (S machine)
open Sys.KResident (Header Batch Entry)
open Circulate (Row End invoice)
open Roundtrip (Port Turn Session Safe Final Leg Result)
open ServiceResidentBus (Pulse ticks)
open Bootstrap (Source log Endpoint Released)
open ServiceResidentWipe
open Sys.KResident (Dialogue play readBatch readBatch_iff readHeader readHeader_iff bank)
open Sys.KServiceSession (Frame)
open Sys.KService (Bank)
open Sys.KReady.Progress (maskOrder_perm)
variable {ram : BootByteWalk.Bytes} {cpu x : XSt} {plan : ServicePilotProbeBoot.Plan}
variable {ie : Bool} {st d : Status} {irq : Mask.Supply} {q : List Pulse}
variable {h : Header} {b : Batch} {s y v : S} {j n : Nat}
variable {f : Controller.Inputs} {rows : List Row} {out : End}
variable {xs : List Leg} {dst : Result}
variable {p r : Port} {k m : Nat} {t : S} {z : Scrub.S}
variable {u w : Sys.KResident.State} {input output : List UInt8} {bs : List Batch} {es : List Entry}

/-- Reuse the framing parser for a *syntactic* comparison. This does not
claim the whole new batch would fit in the live serial counter. -/
private theorem syntaxAtZero (ok : b.Valid h u) : b.Valid h h.start := by
  refine {ok with room := ?_}
  have len := (maskOrder_perm h.start.cursor b.mask).length_eq
  have bound := List.length_filter_le (fun i => Sys.KReady.Progress.maskFlag b.mask i != 0)
    (List.range 16)
  rw [List.length_range] at bound
  change 0 + (Sys.KReady.Progress.maskOrder h.start.cursor b.mask).length < 2^64
  omega

/-- A certifiably admitted packet identifies a unique planned turn even
if its entire reply, ACK and following masks are still unread. -/
theorem unpack {i limit : Nat} (valid : b.Valid h h.start)
    (chunk : Chunk d i b.bytes) (le : i + b.bytes.length ≤ limit)
    (spec : Dialogue h u input output bs es w) (same : Agrees d i limit input) :
    ∃ next sent tail later,
      input = b.bytes ++ (play u b).acks h.nonce ++ next ∧
      output = (play u b).bytes h.nonce ++ sent ∧ bs = b :: tail ∧
      es = (play u b).entries ++ later ∧
      Dialogue h (play u b).after next sent tail later w := by
  obtain ⟨pad,more,eq⟩ := common same chunk le
  have actual := (readBatch_iff (bs := b.bytes ++ pad)).mpr ⟨valid, rfl⟩
  rw [eq] at actual
  cases spec with
  | stop =>
    have none : readBatch h h.start ([0,0] ++ more) = none := by rfl
    rw [none] at actual
    contradiction
  | @turn u c next sent tail later w ok rest =>
    have expected := (readBatch_iff (bs := c.bytes ++ ((play u c).acks h.nonce ++ next ++ more))).mpr
      ⟨syntaxAtZero ok, rfl⟩
    rw [List.append_assoc, List.append_assoc, ← List.append_assoc ((play u c).acks h.nonce), expected] at actual
    obtain rfl : c = b := (Prod.mk.inj (Option.some.inj actual)).1
    exact ⟨_,_,_,_,rfl,rfl,rfl,rfl,rest⟩

#print axioms unpack

end FormLang.Architecture.ServiceResidentWitnessElf.Conform
