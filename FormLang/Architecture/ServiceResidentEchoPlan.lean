import FormLang.Architecture.ServiceResidentEchoFields
import FormLang.Architecture.ServiceResidentEchoPrices

namespace FormLang.Architecture.ServiceResidentWitnessElf.Echo
open Backend.X64
open Dispatch.Low (touch)
open Packet (Code)
open Scrub.Low (byte)
open Sys.KResident (Entry)
open ServicePilotWirePoll (Status)
open ServiceResident.Raw (window window_length)

/-- Data comes from this field's actual receive cursor, even when the poll
stops before the end of the field. -/
abbrev Part (w : Field) (st d : Status) (i r j : Nat) (ok : Bool) (bs : List UInt8) (n : Nat) :=
  Charge w.reader st i (window d r w.size) j ok bs n

def fields : List Field := [.nonce, .number, .owner]

def record (v : Core) (ws : List Field) := ws.flatMap fun w => w.want v

def width (ws : List Field) := (ws.map Field.size).sum

theorem Field.length (w : Field) (v : Core) : (w.want v).length = w.size := by
  cases w <;> simp [Field.want, Field.size, Sys.KResident.putLE_length]

theorem Part.size {w st d i r j ok bs n} (a : Part w st d i r j ok bs n) :
    bs.length ≤ w.size ∧ (ok = true ↔ bs.length = w.size) := by
  have h := congrArg List.length a.range.1
  rw [List.length_take,window_length] at h
  exact ⟨by omega,by simpa only [window_length] using a.range.2.1⟩

/-- Check serial and owner only after their predecessors match. The last six
instructions update and test the outstanding mask, never on refusal. -/
inductive Plan (st d : Status) (v : Core) :
    List Field → Nat → Nat → Nat → Nat → Bool → Nat → Prop where
  | done (i r) : Plan st d v [] i r i r true 6
  | stop {w ws i r j ok bs n} : Part w st d i r j ok bs n →
      ¬(ok = true ∧ bs = w.want v) →
      Plan st d v (w::ws) i r j (r+bs.length) false (w.cost ok n)
  | move {w ws i r h j l pass n k} : Part w st d i r h true (w.want v) n →
      Plan st d v ws h (r+w.size) j l pass k →
      Plan st d v (w::ws) i r j l pass (w.cost true n + k)

#print axioms Field.length
#print axioms Part.size

end FormLang.Architecture.ServiceResidentWitnessElf.Echo
