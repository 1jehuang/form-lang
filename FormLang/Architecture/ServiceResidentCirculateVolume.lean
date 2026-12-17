import FormLang.Architecture.ServiceResidentCirculateChain

namespace FormLang.Architecture.ServiceResidentWitnessElf.Circulate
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

variable {ram : BootByteWalk.Bytes} {origin : XSt} {h : Header} {f : Controller.Inputs}
variable {n j m ptr : Nat} {s t : Bank} {x y : XSt} {e : Entry} {es : List Entry}
variable {first : Bool} {u w : Status} {io : Channels} {c last : Call} {cs : List Call}
variable {rows : List Row} {row : Row} {out : End}

/-- Count publications, including the last row when its response fails. -/
theorem Chain.volume (p : Chain ram origin h f u w n s es first x io rows out) :
    n + rows.length < 2^64 ∧
    (∀ i y dst, out = .next i y dst → rows.length = es.length) ∧
    (∀ b c q, out = .full b c q → rows.length < es.length ∧ n + rows.length = 2^64-1) ∧
    (∀ q, out = .refused q → ∃ rs r, rows = rs ++ [r] ∧ r.last = q ∧ Resume.Erased q) := by
  induction p with
  | done before _ _ => simp [before.fit]
  | full => simp
  | refused p erased =>
    have fit := p.fit
    rw [p.number] at fit
    refine ⟨fit, ?_, ?_, ?_⟩
    · intros; contradiction
    · intros; contradiction
    · intro q eq
      cases eq
      exact ⟨[], _, rfl, rfl, erased⟩
  | more _ _ ih =>
    obtain ⟨fit, nextEq, fullEq, refusedEq⟩ := ih
    simp only [List.length_cons]
    refine ⟨by omega, ?_, ?_, ?_⟩
    · intro i y dst eq
      rw [nextEq i y dst eq]
    · intro b c q eq
      obtain ⟨lt, count⟩ := fullEq b c q eq
      omega
    · intro q eq
      obtain ⟨rs, r, rfl, last, erased⟩ := refusedEq q eq
      exact ⟨_ :: rs, r, rfl, last, erased⟩

#print axioms Chain.volume

end FormLang.Architecture.ServiceResidentWitnessElf.Circulate
