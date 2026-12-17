import FormLang.Architecture.ServiceResidentBurstNext
import FormLang.Architecture.ServiceResidentBurstRegion
import FormLang.Architecture.ServiceResidentBurstReturn
import FormLang.Architecture.ServiceResidentBurstShuffle
import FormLang.Architecture.ServiceResidentBurstVolume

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
variable {pulses : List ServiceResidentBus.Pulse} {answers : List Hardware.ServiceDma.Reply}
open ServicePilotGuestDecode (decodeInt leave)
open ServicePilotLoadedText (ingress)
open Interrupt (start finish)
variable {rep : Resume.Report} {job : Visit ram dev q rep.target.cpu out n u z next o v w}

/-- A checked interleaving starts at any recorded user mark, including
either side of a timer return. It can follow the very next recorded line,
or take an alternative with no more switches. This does not execute a
timer handler on the updated exterior. -/
structure Mixed (pulses : List ServiceResidentBus.Pulse) (answers : List Hardware.ServiceDma.Reply)
    (job : Visit ram dev q rep.target.cpu out n u z next o v w) : Prop where
  every : ∀ {a ts}, Track job.call (start dev.setup rep.target.cpu q u) ts a →
    Region ram pulses answers a n ∧
    ∀ {ps qs}, ticks ps = ticks qs → requests ps = requests qs → run ps a.pc a.cpu = run qs a.pc a.cpu
  gate : ∀ {a ls rs}, Cut job a ls rs →
    ∃ h, Line a h ∧
      ((rs = [] ∧ h = finish (dev.plan n) v w) ∨
        (∃ tick tail l, rs = (h.index,tick)::tail ∧ a.index < h.index ∧
          Change job.call h tick l ∧ Track job.call l tail (finish (dev.plan n) v w))) ∧
      ∀ ps, a.index + ticks ps ≤ h.index →
        ∃ e y ds, Report ram pulses answers a e ps y ds ∧ Line e h ∧
          ds.length = (requests ps).length ∧ ps.length ≤ n - a.index + ds.length
  last : ∀ {a ls}, Cut job a ls [] → ∀ ps, ticks ps = n - a.index →
    ∃ y ds, Report ram pulses answers a (finish (dev.plan n) v w) ps y ds ∧
      decodeAt (bytes y) 0x2001a1 = some (.ret,1) ∧
      Guest.RetAccess.destination y = some 0x200005 ∧
      decodeInt (ingress (bytes (leave y))) (Guest.RetAccess.destination y) = some (129,0x200007) ∧
      ServiceResidentCalls.Fetch resident ram (leave y)

theorem mixed (obs : Observed (rep := rep) pulses answers job) :
    Mixed (rep := rep) pulses answers job := by
  constructor
  · intro a ts prior
    obtain ⟨pre,seen⟩ := obs.trace prior
    exact ⟨region pre seen,fun time tape => shuffle pre time tape⟩
  · intro a ls rs cut
    obtain ⟨pre,seen⟩ := obs.trace cut.before
    obtain ⟨h,path,boundary⟩ := until_next cut
    refine ⟨h,path,boundary,?_⟩
    intro ps le
    obtain ⟨e,y,ds,r,post⟩ := (region pre seen).along path ps le
    obtain ⟨count,_,_,bound⟩ := r.volume pre
    exact ⟨_,_,_,r,post,count,bound⟩
  · intro a ls cut ps count
    obtain ⟨pre,seen⟩ := obs.trace cut.before
    obtain ⟨y,ds,r⟩ := report pre seen (final_line cut) ps count
    refine ⟨y,ds,r,?_⟩
    rw [r.cpu]
    exact returned job _

#print axioms mixed

end FormLang.Architecture.ServiceResidentWitnessElf.Burst
