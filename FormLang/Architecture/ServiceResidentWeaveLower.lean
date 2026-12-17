import FormLang.Architecture.ServiceResidentWeaveSwitch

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
open ServiceResidentWipe

private theorem cpu_low (l : Live cl a)
    (run : Interrupt.drive 1 a.pc a.cpu = some (pc,y)) (p : Nat)
    (rp : reserved p) (hi : p < 0x101000) : y.m.mem p = a.cpu.m.mem p := by
  obtain ⟨h,m,pre,rfl⟩ := l.witness
  change Interrupt.drive 1 h.pc (put m h.cpu) = _ at run
  rw [Burst.step m pre.1] at run
  obtain ⟨⟨r,x⟩,exec,eq⟩ := Option.map_eq_some_iff.mp run
  cases eq
  change Burst.merge m x.m.mem p = Burst.merge m h.cpu.m.mem p
  rw [Burst.inside m _ rp, Burst.inside m _ rp]
  have tr := Interrupt.drive_iff.mp exec
  cases pre.1 with
  | first _ _ seg =>
    exact (Scrub.reference_low cl (ServicePilotTickSuffix.append seg tr) p hi).trans
      (Scrub.reference_low cl seg p hi).symm
  | afterTick pt => exact Scrub.replay_low cl pt.matched.reference pt.matched.sync tr p hi

theorem Play.low {ps ds} (path : Play ram s a ps h ds) (l : Live cl a)
    (p : Nat) (lo : 0x100000 ≤ p) (hi : p < 0x101000) : h.cpu.m.mem p = a.cpu.m.mem p := by
  have rp : reserved p := ⟨lo, by omega⟩
  induction path with
  | nil => rfl
  | cons r _ ih =>
    refine (ih (r.live l)).trans ?_
    cases r with
    | cpu run => exact cpu_low l run p rp hi
    | io _ => exact Burst.inside _ _ rp
    | irq _ _ sw => exact Scrub.switch_low sw l.safe.ready p hi

theorem start_low (job : Visit ram dev q c out n u z next o v w) (p : Nat) (hi : p < 0x101000) :
    (Interrupt.start dev.setup c q u).cpu.m.mem p = c.m.mem p := by
  refine (Scrub.reference_low job.call .done p hi).trans ?_
  rw [job.entry.entry]
  obtain ⟨_,ex⟩ := job.entry.uninterrupted
  exact Scrub.guest_low ex.start p hi

#print axioms Play.low
#print axioms start_low

end FormLang.Architecture.ServiceResidentWitnessElf.Weave
