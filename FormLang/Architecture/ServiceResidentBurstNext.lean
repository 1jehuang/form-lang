import FormLang.Architecture.ServiceResidentBurstRun

namespace FormLang.Architecture.ServiceResidentWitnessElf.Burst
open Backend.X64
open BootByteWalk (Bytes word)
open ServicePilotLiveDecode (bytes)
open ServiceResidentDma (reserved)
open BootCacheWalk (Ready)
open Sys.KBootPages (Tenant privateByte)
open X86 (MSt)
open Fence (Outside Alike Probes)
open Interrupt (Mark Line Change Track Cut Visit Observed Sound Located)
open Sys.KService (Request)
open Sys.X86Trap (St)
open ServicePilotInvokeSafety (SafeCall entryState attempt Private)
open ServicePilotTickRound (Pattern)
open ServicePilotTickSwitch (Tick)
open Preemption (Device)
open ServicePilotLoadedText (decodeAt)

variable {ram : Bytes} {s : ServicePilotHistory.Setup} {q : Request} {u v v' : St}
  {c next z o out g x y t w x' : XSt} {dev : Device} {b n m k pc p i j budget : Nat}
  {tick d : Tick} {r : Pattern n}
variable {cl : SafeCall ram s c q next b u z o n} {a h l e : Mark} {ts ls rs : List (Nat × Tick)}
variable {job : Visit ram dev q c out n u z next o v w}

theorem until_next (cut : Cut job a ls rs) :
    ∃ h, Line a h ∧ ((rs = [] ∧ h = Interrupt.finish (dev.plan n) v w) ∨
      (∃ tick tail l, rs = (h.index,tick)::tail ∧ a.index < h.index ∧
        Change job.call h tick l ∧ Track job.call l tail (Interrupt.finish (dev.plan n) v w))) := by
  have future := cut.future
  cases cut.after with
  | done line => exact ⟨_, line, .inl ⟨rfl, rfl⟩⟩
  | tick line jump tail =>
    exact ⟨_, line, .inr ⟨_, _, _, rfl, future _ (.head _), jump, tail⟩⟩

theorem final_line (cut : Cut job a ls []) : Line a (Interrupt.finish (dev.plan n) v w) := by
  cases cut.after with
  | done line => exact line

#print axioms until_next
#print axioms final_line

end FormLang.Architecture.ServiceResidentWitnessElf.Burst
