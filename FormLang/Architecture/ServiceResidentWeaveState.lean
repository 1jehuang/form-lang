import FormLang.Architecture.ServiceResidentBurst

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

/-- Only a proof witness is factored into quiet RAM and an overlay. Saved
frames, PCs, concrete caches and counters are never replaced on the live path. -/
def paint (m : Bytes) (a : Mark) : Mark := {a with cpu := put m a.cpu}

structure Live (cl : SafeCall ram s c q next b u z o n) (a : Mark) : Prop where
  witness : ∃ h m, Sound cl h ∧ a = paint m h
  idle : c.m.mem 0x113000 = 0
  pos : 0 < a.credit
  cap : a.credit ≤ 3

theorem Live.of_visit (job : Visit ram dev q c out n u z next o v w) :
    Live job.call (Interrupt.start dev.setup c q u) := by
  refine ⟨⟨_, bytes (Interrupt.start dev.setup c q u).cpu, Interrupt.begin_at job.call, ?_⟩,
    job.entry.ready.idle, Nat.succ_pos 2, Nat.le_refl 3⟩
  exact (show paint (bytes (Interrupt.start dev.setup c q u).cpu) (Interrupt.start dev.setup c q u) =
    Interrupt.start dev.setup c q u by simp only [paint, Burst.put_self]).symm

theorem Live.safe (live : Live cl a) : Burst.Safe ram a.pc a.credit a.cpu := by
  obtain ⟨h, m, pre, rfl⟩ := live.witness
  simp only [paint]
  exact Burst.safe (cl := cl) (a := h) m pre.1

theorem Live.bound (live : Live cl a) : a.index ≤ n := by
  obtain ⟨_, _, pre, rfl⟩ := live.witness
  exact pre.1.remaining.1

#print axioms Live.of_visit
#print axioms Live.safe
#print axioms Live.bound

end FormLang.Architecture.ServiceResidentWitnessElf.Weave
