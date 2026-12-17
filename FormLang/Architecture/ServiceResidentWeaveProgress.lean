import FormLang.Architecture.ServiceResidentWeaveSwitch
import FormLang.Architecture.ServiceResidentWeaveMeasure
import FormLang.Architecture.ServiceResidentWeaveUnique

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

private theorem move (l : Live cl a) (t : Action) (fit : a.index + ticks [t] ≤ n)
    (paid : count [t] < a.credit) : ∃ h ds, Step ram s a t h ds := by
  cases t with
  | cpu =>
    obtain ⟨_, _, run⟩ := l.next fit
    exact ⟨_,_,.cpu run⟩
  | io r => exact ⟨_,_,.io a r⟩
  | irq t => exact (l.continue_iff t).2 paid

/-- Exactly two budgets govern continuing execution. A denied device
transaction still contributes its reply and does not consume either. -/
theorem Live.can_play (l : Live cl a) (ps : List Action) :
    (∃ h ds, Play ram s a ps h ds) ↔ a.index + ticks ps ≤ n ∧ count ps < a.credit := by
  constructor
  · rintro ⟨h,ds,p⟩
    have live := p.live l
    obtain ⟨spent,left,_⟩ := p.cost
    have le := live.bound
    have pos := live.pos
    omega
  · induction ps generalizing a with
    | nil => exact fun _ => ⟨_,_,.nil a⟩
    | cons t ps ih =>
      rw [← List.singleton_append, ticks_append, count_append]
      rintro ⟨fit,paid⟩
      obtain ⟨h,ds,r⟩ := move l t (by omega) (by omega)
      obtain ⟨idx,credit,_⟩ := r.cost
      obtain ⟨_,_,tail⟩ := ih (r.live l) ⟨by omega,by omega⟩
      exact ⟨_,_,.cons r tail⟩

/-- A continuing script selects one machine and one ordered stream. -/
theorem Live.progress (l : Live cl a) (fit : a.index + ticks ps ≤ n)
    (paid : count ps < a.credit) :
    ∃ h ds, Play ram s a ps h ds ∧ Live cl h ∧
      ∀ {e es}, Play ram s a ps e es → h = e ∧ ds = es := by
  obtain ⟨_,_,p⟩ := (l.can_play ps).2 ⟨fit,paid⟩
  exact ⟨_,_,p,p.live l,fun r => p.unique r⟩

#print axioms Live.can_play
#print axioms Live.progress

end FormLang.Architecture.ServiceResidentWitnessElf.Weave
