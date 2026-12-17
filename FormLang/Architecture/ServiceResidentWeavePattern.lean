import FormLang.Architecture.ServiceResidentWeaveProgress
import FormLang.Architecture.ServiceResidentWeaveSchedule
import FormLang.Architecture.ServiceResidentWeaveRecord

namespace FormLang.Architecture.ServiceResidentWitnessElf.Weave
open Backend.X64
open Sys.KService (Request)
open Sys.X86Trap (St)
open BootByteWalk (Bytes)
open ServicePilotLiveDecode (bytes)
open ServicePilotLoadedText (decodeAt)
open ServicePilotInvokeSafety (SafeCall entryState)
open ServicePilotTickRound (Pattern)
open ServicePilotTickSwitch (Tick Switch)
open ServicePilotTickSync (Sync)
open ServicePilotTickCold (Fresh)
open ServicePilotTickPoint (Point Inactive)
open ServicePilotWitnessElf (pilot)
open ServicePilotLoadedRun (load)
open ServicePilotPrefixTimer (view entry)
open ServiceResidentDma (reserved)
open Preemption (Device)
open Fence (Outside Alike Probes)
open Interrupt (Mark Line Change Track Cut Visit Observed Sound Located)
open Burst (put)
variable {ram mem : Bytes} {s : ServicePilotHistory.Setup} {q : Request} {u v : St}
  {c next z o out x y w : XSt} {dev : Device} {b n k pc i j left : Nat}
  {tick : Tick} {a h e : Mark} {cl : SafeCall ram s c q next b u z o n}

/-- Matching observed events fixes credit cost without identifying IRQ offsets. -/
theorem planned (job : Visit ram dev q c out n u z next o v w) (ps : List Action)
    (size : ticks ps = n) (lg : log 0 ps = Interrupt.events (dev.plan n)) :
    ∃ h ds, Play ram dev.setup (Interrupt.start dev.setup c q u) ps h ds ∧
      h.index = n ∧ h.credit + (dev.plan n).count = 3 := by
  have cost : count ps = (dev.plan n).count := by
    rw [← log_length 0 ps, lg, Interrupt.length]
  have paid : count ps < 3 := by
    rw [cost]
    cases dev.plan n <;> simp [Pattern.count]
  obtain ⟨h, ds, p, _⟩ := (Live.of_visit job).progress (ps := ps)
    (by change 0 + ticks ps ≤ n; simp [size]) paid
  obtain ⟨idx, credit, _⟩ := p.cost
  change h.index = 0 + ticks ps at idx
  rw [Nat.zero_add, size] at idx
  rw [cost] at credit
  exact ⟨h, ds, p, idx, credit⟩

theorem feasible (job : Visit ram dev q c out n u z next o v w)
    (xs ys : List (Hardware.ServiceDma.Request reserved)) :
    ∃ ps h ds, ticks ps = n ∧ log 0 ps = Interrupt.events (dev.plan n) ∧
      requests ps = xs ++ ys ∧ Play ram dev.setup (Interrupt.start dev.setup c q u) ps h ds := by
  obtain ⟨ps, size, lg, req⟩ := schedule (dev.plan n) xs ys
  obtain ⟨h, ds, p, _⟩ := planned job ps size lg
  exact ⟨ps, h, ds, size, lg, req, p⟩

#print axioms planned
#print axioms feasible

end FormLang.Architecture.ServiceResidentWitnessElf.Weave
