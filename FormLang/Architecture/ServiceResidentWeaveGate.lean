import FormLang.Architecture.ServiceResidentWeaveActions
import FormLang.Architecture.ServiceResidentWeaveTimer
import FormLang.Architecture.ServiceResidentWeaveCold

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
variable {t : Action} {ps qs : List Action} {ds es : List Hardware.ServiceDma.Reply}

/-- Validate the IRQ on the current machine, before considering its credit. -/
theorem Live.irq (l : Live cl a) :
    ServicePilotPrefixTimer.Prefix (load pilot ram) a.restore a.cpu a.pc a.index a.credit := by
  obtain ⟨h,m,pre,rfl⟩ := l.witness
  simp only [paint]
  exact timer (a := h) m pre.1

theorem Live.continue_iff (l : Live cl a) (t : Tick) :
    (∃ h ds, Step ram s a (.irq t) h ds) ↔ 1 < a.credit := by
  constructor
  · rintro ⟨h,ds,r⟩
    cases r with
    | irq paid cont _ => omega
  · intro more
    obtain ⟨h,m,pre,rfl⟩ := l.witness
    obtain ⟨y,v,r⟩ := dispatch m pre.1 l.irq l.idle more l.cap t
    change 1 < h.credit at more
    exact ⟨_,_,.irq (left := h.credit-1) (Nat.sub_add_cancel (Nat.le_of_lt more))
      (Nat.sub_pos_of_lt more) r⟩

/-- Expiration includes the live delivered interrupt and the existing
projected failure tail, not a transition to another guest instruction. -/
def Expires (ram : Bytes) (s : ServicePilotHistory.Setup) (a : Mark) (t : Tick) : Prop :=
  ∃ stop, ServicePilotTickExpire.Refused (load pilot ram) a.restore a.cpu a.pc s.gf t.irr stop

theorem Live.expires (l : Live cl a) (one : a.credit = 1) (t : Tick) :
    Expires ram s a t ∧ ¬ ∃ h ds, Step ram s a (.irq t) h ds := by
  have p := l.irq
  rw [one] at p
  rw [l.continue_iff t,one]
  exact ⟨ServicePilotTickExpire.expire p s.gf t.irr t.raised, Nat.lt_irrefl 1⟩

#print axioms Live.irq
#print axioms Live.continue_iff
#print axioms Live.expires

end FormLang.Architecture.ServiceResidentWitnessElf.Weave
