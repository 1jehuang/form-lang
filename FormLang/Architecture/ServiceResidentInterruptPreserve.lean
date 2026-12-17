import FormLang.Architecture.ServiceResidentInterruptSwitch
import FormLang.Architecture.ServiceResidentInterruptSafety
import FormLang.Architecture.ServiceResidentInterruptRecover
import FormLang.Architecture.ServiceResidentInterruptFollow
import FormLang.Architecture.ServiceResidentInterruptCredit

namespace FormLang.Architecture.ServiceResidentWitnessElf.Interrupt
open Backend.X64
open Sys.KService (Request)
open Sys.X86Trap (St)
open BootByteWalk (Bytes)
open ServicePilotLiveDecode renaming Trace → Live
open ServicePilotInvokeSafety (SafeCall entryState attempt Checked Private)
open ServicePilotTickReplay (Segment Match)
open ServicePilotTickSync (Sync)
open ServicePilotTickRound (Pattern)
open ServicePilotTickSwitch (Tick Switch)
open ServicePilotTickPrefix (One Two)
open ServicePilotNormal (guest)
open ServiceResidentWipe
open ServiceResidentDma (reserved)
open Preemption (Device Invocation Template Path Reference)
open Fence (Outside Alike Probes)
open ServicePilotTickPoint (Point Inactive)
open ServicePilotLiveDecode (Text bytes)
variable {ram : Bytes} {s : ServicePilotHistory.Setup} {q : Request} {u v v' : St}
  {c next z o out g x y t w x' : XSt} {dev : Device} {b n m k pc p i j budget : Nat}
  {tick d : Tick} {r : Pattern n}
variable {cl : SafeCall ram s c q next b u z o n} {a h l e : Mark} {ts ls rs : List (Nat × Tick)}

/-- The exterior frame propagates through arbitrary cuts of the trace,
not just the endpoint selected by the uninterrupted execution. -/
theorem Track.safe (tr : Track cl a ts e) (first : Sound cl a) : Sound cl e := by
  induction tr with
  | done line => exact first.line line
  | tick line sw _ ih => exact ih ((first.line line).change sw)

/-- The projected page contents of both private slots agree with the
reference at the very same instruction number and PC, including on RET. -/
theorem Located.paired (loc : Located cl a) :
    ∃ y, Segment (entryState s c q u) a.pc y a.index ∧
      (∀ slot v, Sys.KBootPages.privateByte slot v → a.cpu.m.mem v = y.m.mem v) ∧
      ServicePilotLoadedText.decodeAt (bytes a.cpu) a.pc = ServicePilotLoadedText.decodeAt (bytes y) a.pc := by
  cases loc with
  | first _ _ seg => exact ⟨_,seg,fun _ _ _ => rfl,rfl⟩
  | afterTick atCut =>
    have m := atCut.matched
    exact ⟨_,m.reference,m.sync.privateEq,m.decode⟩

/-- Both sides of each IRQ, including the interval of zero length between
two colliding IRQs. Token debits are read from each actual machine. -/
theorem changes (path : Track cl (start s c q u) ts e) (hit : ts = ls ++ (i,tick) :: rs) :
    ∃ h l, Track cl (start s c q u) ls h ∧ h.index = i ∧ Change cl h tick l ∧
      Track cl l rs e ∧ Sound cl h ∧ Sound cl l ∧
      h.cpu.m.mem (BootPair.token false + 40) + ls.length = 3 ∧
      l.cpu.m.mem (BootPair.token false + 40) + (ls.length+1) = 3 ∧
      l.cpu.m.tlb = fun _ _ => none := by
  obtain ⟨h,l,pre,atIndex,sw,post⟩ := path.event hit
  have before := pre.safe (begin_at cl)
  have after := before.change sw
  have debit : h.credit + ls.length = 3 := pre.bounds.2.1
  refine ⟨_,_,pre,atIndex,sw,post,before,after,?_,?_,sw.switched.fresh.empty⟩
  · rw [before.1.timer.budget,debit]
  · rw [after.1.timer.budget,Nat.add_comm ls.length,← Nat.add_assoc,sw.debit,debit]

#print axioms Track.safe
#print axioms Located.paired
#print axioms changes

end FormLang.Architecture.ServiceResidentWitnessElf.Interrupt
