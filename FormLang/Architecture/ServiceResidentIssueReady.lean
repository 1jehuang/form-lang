import FormLang.Architecture.ServiceResidentIssueWords

namespace FormLang.Architecture.ServiceResidentWitnessElf.Issue
open Backend.X64
open Dispatch.Low (touch)
open Scrub.Low (byte)
open Admission (account bankLayout)
open Gate (S)
open Packet (data Code)

/-- In the fixed 64-bit projection, the pre-CALL bank retains the reviewed
header's word bounds under any exterior device overlay. -/
theorem ready {ram x h b st d s j y v} (l : Submit.Loaded ram x h b st d s j y v)
    (ok : h.Valid) (m : BootByteWalk.Bytes) : Words (Enroll.machine (Enroll.Fabric.overlay m y)) := by
  apply Words.keep (x := Enroll.machine y)
  · intro i hi
    rw [l.rows.held i hi]
    change Sys.KResident.fits ((h.accounts.lookup i).getD ⟨0, 0⟩)
    cases found : h.accounts.lookup i with
    | none => exact ⟨by decide, by decide⟩
    | some a =>
      obtain ⟨xs, ys, eq, _⟩ := List.lookup_eq_some_iff.mp found
      exact ok.balances (i, a) (by rw [eq]; simp)
  · intro a lo hi
    apply Nonce.Shared.fill_safe m y.base.m.mem a
    constructor
    · unfold ServiceResidentDma.reserved; omega
    · intro k
      cases k <;> simp only [ServicePilotDenied.TableByte, Sys.KBootPages.root] <;> omega

#print axioms ready

end FormLang.Architecture.ServiceResidentWitnessElf.Issue
