import FormLang.Architecture.ServicePilotTickPrefix
import FormLang.Architecture.ServicePilotTickComplete
import FormLang.Architecture.ServicePilotTickWork

namespace FormLang.Architecture.ServicePilotTickAbort
open Backend.X64
open ServicePilotWitnessElf (pilot)
open ServicePilotLoadedRun (load)
open ServicePilotLiveDecode renaming Trace → Live
open ServicePilotInvokeSafety (SafeCall)
open ServicePilotTickSwitch (Tick)
open ServicePilotTickPoint (Point)
open ServicePilotTickPrefix (One Two one)
open ServicePilotTickComplete (Completion finish)
open ServicePilotTickExpire (Refused)

/-- The completions are alternatives if ticks stop after either return,
not continuations of the refused invocation. -/
structure Abort {ram s prev q next b u z out m} (cl : SafeCall ram s prev q next b u z out m)
    (a d : Tick) (irr : Nat → Bool) (i j k : Nat) (o : XSt) : Prop where
  path : ∃ pc y x v, ∃ first : One cl a i pc y x v, ∃ p t w z' v',
      ∃ _both : Two first d j p t w z' v', ∃ r y' x',
    Live p z' r x' k ∧ Live p t r y' k ∧ Point cl v' 1 r y' x' (i+j+k) ∧
    Refused (load pilot ram) v' x' r s.gf irr o ∧
    (∃ h e, Completion cl v 2 pc x i h e) ∧ (∃ h e, Completion cl v' 1 p z' (i+j) h e)
  work : i+j+k+3 ≤ 95*q.code.length+78 ∧ i+j+k+3 ≤ 24398
  ticks : o.m.mem (BootPair.token false + 40) = 0
  branch : ServicePilotTerminal.branch pilot o = some 0x100629
  refused : ¬ ServicePilotTerminal.allowed o
  fail : ∀ status idx, ServicePilotTickFailTail.Failed o status idx
    (ServicePilotTickFailTail.run o status idx)

theorem abort {ram s prev q next b u z out m} (cl : SafeCall ram s prev q next b u z out m)
    (idle : prev.m.mem 0x113000 = 0) (a d : Tick) (irr : Nat → Bool) (raised : irr 0 = true)
    (i j k : Nat) (le : i+j+k ≤ m) : ∃ o, Abort cl a d irr i j k o := by
  obtain ⟨pc, y, x, v, first⟩ := one cl idle a i (by omega)
  obtain ⟨p, t, w, z', v', both⟩ := first.two d j (by omega)
  obtain ⟨r, y', x', o, path, ref, point, refusal⟩ := both.expire irr raised k le
  exact ⟨o, ⟨pc, y, x, v, first, p, t, w, z', v', both, r, y', x', path, ref, point,
    refusal, finish first.point, finish both.point⟩, point.matched.work,
    refusal.expired.ticks, refusal.expired.branch, refusal.expired.refused, refusal.fail⟩

#print axioms abort
end FormLang.Architecture.ServicePilotTickAbort
