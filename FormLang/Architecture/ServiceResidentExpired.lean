import FormLang.Architecture.ServicePilotTickAbort
import FormLang.Architecture.ServiceResidentWitnessElf
import FormLang.Architecture.ServiceResidentWipe

namespace FormLang.Architecture.ServiceResidentWitnessElf.Expired
open BootInterrupt ServicePilotPrefixTimer
open ServiceResidentWipe (Post observe memory wipe Cleared)
open ServicePilotLiveDecode (bytes)
open Backend.X64
open ServicePilotWitnessElf (pilot)
open ServicePilotLoadedRun (load)
open ServicePilotLiveDecode renaming Trace → Live
open ServicePilotInvokeSafety (SafeCall)
open ServicePilotTickSwitch (Tick)
open ServicePilotTickPoint (Point)
open ServicePilotTickPrefix (One Two)
open ServicePilotTickComplete (Completion)

theorem resident_wipe : ServiceResidentWipe.check resident := by
  simp only [ServiceResidentWipe.check, Bool.and_eq_true, checked_slice]
  decide +kernel

/-- The completions are alternatives if ticks stop after either return,
not continuations of the refused invocation. The resident branch and failure
wipe project from the refused machine, not a trace of fetch or port delivery. -/
structure Failure {ram s prev q next b u z out m} (cl : SafeCall ram s prev q next b u z out m)
    (a d : Tick) (irr : Nat → Bool) (i j k : Nat) (o : XSt) : Prop where
  path : ∃ pc y x v, ∃ first : One cl a i pc y x v, ∃ p t w z' v',
      ∃ _both : Two first d j p t w z' v', ∃ r y' x',
    Live p z' r x' k ∧ Live p t r y' k ∧ Point cl v' 1 r y' x' (i+j+k) ∧
    (let state := view (load pilot ram) v' x' r
     Delivered x' state s.gf irr ∧
     ServicePilotHandler.handle pilot (entry x' state s.gf) = some ⟨.retire, true, 0⟩ ∧
     ServicePilotExitBridge.Expired pilot (entry x' state s.gf) o) ∧
    (∃ h e, Completion cl v 2 pc x i h e) ∧ (∃ h e, Completion cl v' 1 p z' (i+j) h e)
  work : i+j+k+3 ≤ 95*q.code.length+78 ∧ i+j+k+3 ≤ 24398
  ticks : o.m.mem (BootPair.token false + 40) = 0
  branch : ServicePilotTerminal.branch resident o = some 0x100629
  refused : ¬ ServicePilotTerminal.allowed o
  post : Post resident false (bytes o)
  status : observe resident false (memory (wipe resident (bytes o))) = some 0x11
  erased : Cleared (wipe resident (bytes o))

theorem abort {ram s prev q next b u z out m} (cl : SafeCall ram s prev q next b u z out m)
    (idle : prev.m.mem 0x113000 = 0) (a d : Tick) (irr : Nat → Bool) (raised : irr 0 = true)
    (i j k : Nat) (le : i+j+k ≤ m) : ∃ o, Failure cl a d irr i j k o := by
  obtain ⟨o, h⟩ := ServicePilotTickAbort.abort cl idle a d irr raised i j k le
  have post := ServiceResidentWipe.terminal resident_wipe false (bytes o)
  refine ⟨o, ?_, h.work, h.ticks, ?_, h.refused, post, post.status, post.erased⟩
  · obtain ⟨pc,y,x,v,first,p,t,w,z',v',both,r,y',x',live,ref,point,stop,alts⟩ := h.path
    exact ⟨pc,y,x,v,first,p,t,w,z',v',both,r,y',x',live,ref,point,
      ⟨stop.delivered, stop.handler, stop.expired⟩, alts⟩
  · rw [ServicePilotTerminal.destination resident_checks.term, ite_eq_right h.refused]

#print axioms abort
end FormLang.Architecture.ServiceResidentWitnessElf.Expired
