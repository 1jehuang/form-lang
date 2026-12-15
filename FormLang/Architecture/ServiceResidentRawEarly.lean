import FormLang.Architecture.ServiceResidentAbortHeader

namespace FormLang.Architecture.ServiceResident.Raw
open Sys.KResident ServiceResidentWitnessElf
open ServiceResidentWipe (route)
open ServicePilotLiveDecode (bytes)

/-- Stack stage, not byte count: a zero nonce exits before allocation even
on its last byte. A zero enabled field exits with RBP saved. -/
def initial (n count : Nat) := if n = 0 ∧ count = 15 then 14 else count

/-- Project the writes and unwind independently of header validity. -/
def rejectedHeader (x : Backend.X64.XSt) (n count : Nat) :=
  let w := initial n count
  Abort.Early.unwind (Abort.HeaderWrite.receive (Abort.Early.reserve (Abort.Early.entry x) w)
    ⟨n,0,[]⟩ (count-7)) w

private theorem rejectFrame {ram x z} (armed : Startup.Armed ram x)
    (cut : Abort.Early.Frame x z) : Abort.Rejected x (Abort.Early.returned z) := by
  let w := Abort.Early.returned z
  have eax : w.r 0 = 0 := cut.eax
  have path : route resident (UInt32.ofNat (w.r 0)) = false := by
    rw [eax,route,ServiceResidentWipe.decoded Return.wipeCode]; rfl
  have post := ServiceResidentWipe.terminal Return.wipeCode false (bytes w)
  refine ⟨cut.caller,eax,post,?_,?_,?_⟩
  · rw [path]; exact post.status
  · rw [path]; exact ServiceResidentWipe.failure Return.wipeCode
  · rw [cut.same]
    exact ServiceResidentWipe.ready Return.wipeCode (Controller.source_ready armed.source)

/-- Projected effects only. The caller supplies the stage of the rejection. -/
theorem early {ram x} (armed : Startup.Armed ram x) (n count : Nat) :
    Abort.Early.Frame x (rejectedHeader x n count) ∧
    Abort.Rejected x (Abort.Early.returned (rejectedHeader x n count)) := by
  have cut : Abort.Early.Frame x (rejectedHeader x n count) :=
    Abort.Early.frame_at (h := ⟨n,0,[]⟩) armed (by simp) (initial n count) (count-7)
  exact ⟨cut,rejectFrame armed cut⟩

#print axioms early
end FormLang.Architecture.ServiceResident.Raw
