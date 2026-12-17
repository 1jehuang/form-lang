import FormLang.Architecture.ServiceResidentWeaveState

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
  {c nxt z o out x y w : XSt} {dev : Device} {b n k pc i j left : Nat}
  {tick : Tick} {a h e : Mark} {cl : SafeCall ram s c q nxt b u z o n}

theorem Live.cpu (l : Live cl a) {p : Nat}
    (run : Interrupt.drive 1 a.pc a.cpu = some (p,y)) :
    Live cl {a with pc := p, cpu := y, index := a.index+1} ∧ Outside a.cpu y := by
  obtain ⟨h,m,pre,rfl⟩ := l.witness
  change Interrupt.drive 1 h.pc (put m h.cpu) = _ at run
  rw [Burst.step m pre.1] at run
  obtain ⟨⟨r,x⟩,exec,eq⟩ := Option.map_eq_some_iff.mp run
  cases eq
  let t := {h with pc := r, cpu := x, index := h.index+1}
  have line : Line h t := by
    refine ⟨Nat.le_succ _, Interrupt.drive_iff.mp ?_, rfl, rfl⟩
    simpa only [t, Nat.add_sub_cancel_left] using exec
  have post := pre.line line
  refine ⟨⟨⟨t,m,post,rfl⟩,l.idle,l.pos,l.cap⟩, ?_⟩
  intro addr off
  change Burst.merge m t.cpu.m.mem addr = Burst.merge m h.cpu.m.mem addr
  unfold Burst.merge
  rw [(post.2 addr off).trans (pre.2 addr off).symm]

theorem Live.next (l : Live cl a) (more : a.index < n) :
    ∃ p y, Interrupt.drive 1 a.pc a.cpu = some (p,y) := by
  obtain ⟨h,m,pre,rfl⟩ := l.witness
  obtain ⟨t,line,idx⟩ := (Burst.span pre.1 1).mpr more
  have exec := line.exec
  rw [idx,Nat.add_sub_cancel_left] at exec
  simp only [paint]
  exact ⟨t.pc,put m t.cpu,Burst.one m pre.1 exec⟩

#print axioms Live.cpu
#print axioms Live.next

end FormLang.Architecture.ServiceResidentWitnessElf.Weave
