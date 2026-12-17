import FormLang.Architecture.ServiceResidentEchoShape

namespace FormLang.Architecture.ServiceResidentWitnessElf.Echo
open Backend.X64
open Dispatch.Low (touch)
open Packet (Code)
open Scrub.Low (byte)
open Sys.KResident (Entry)
open ServicePilotWirePoll (Status)
/-- Prices the actual bounded poll for each byte, not an independent
per-field deadline. No successful data-IN cost for a failed poll. -/
inductive Charge (w : Reader) (st : Status) :
    Nat → List UInt8 → Nat → Bool → List UInt8 → Nat → Prop where
  | done (i) : Charge w st i [] i true [] 0
  | stop {i j a xs} : Traffic.Poll st i (.rx a) j false →
      Charge w st i (a::xs) j false [] (w.poll st i j false)
  | move {i h j a xs ok bs n} : Traffic.Poll st i (.rx a) h true →
      Charge w st h xs j ok bs n →
      Charge w st i (a::xs) j ok (a::bs) (w.poll st i h true+w.ticks+n)

variable {w : Reader} {st : Status} {i j n : Nat} {xs bs : List UInt8} {ok : Bool}

theorem Charge.walk (h : Charge w st i xs j ok bs n) :
    Traffic.Walk st i (Traffic.receive xs) j ok (Traffic.receive bs) := by
  induction h with
  | done => exact .done _
  | stop p => exact .stop p
  | move p _ ih => exact .move p ih

theorem priced (w : Reader) {ops} (h : Traffic.Walk st i (Traffic.receive xs) j ok ops) :
    ∃ bs n, ops = Traffic.receive bs ∧ Charge w st i xs j ok bs n := by
  induction xs generalizing i ops with
  | nil => cases h; exact ⟨[],0,rfl,.done _⟩
  | cons a xs ih =>
    cases h with
    | stop p => exact ⟨[],_,rfl,.stop p⟩
    | move p tail =>
      obtain ⟨bs,k,rfl,t⟩ := ih tail
      exact ⟨a::bs,_,rfl,.move p t⟩

theorem Charge.range (h : Charge w st i xs j ok bs n) :
    bs = xs.take bs.length ∧ (ok = true ↔ bs.length = xs.length) ∧
    i+bs.length+(if ok then 0 else 1) ≤ j ∧
    j ≤ i+1000000*(bs.length+(if ok then 0 else 1)) := by
  have r := received h.walk
  simp only [Traffic.receive, List.length_map] at r
  refine ⟨?_,r.2⟩
  simpa [List.map_map,Function.comp_def,Traffic.Op.byte] using
    congrArg (List.map Traffic.Op.byte) r.1

theorem Charge.full (h : Charge w st i xs j true bs n) : bs = xs := by
  have r := h.range
  exact r.1.trans (by rw [r.2.1.mp rfl,List.take_length])

#print axioms Charge.walk
#print axioms priced
#print axioms Charge.range
#print axioms Charge.full

end FormLang.Architecture.ServiceResidentWitnessElf.Echo
