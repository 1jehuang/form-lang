import FormLang.Architecture.ServicePilotTickPrefix
import FormLang.Architecture.ServicePilotTickComplete
import FormLang.Architecture.ServiceResidentTimerGate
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
open ServicePilotTickComplete (Completion finish)
open ServicePilotDeliveredAD (OffTables primeAD_off)
open BootPair (token)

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
     TimerGate.Delivered x' state s.gf irr ∧
     ServicePilotHandler.handle resident (entry x' state s.gf) = some ⟨.retire, true, 0⟩ ∧
     ServicePilotExitBridge.Expired resident (entry x' state s.gf) o) ∧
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
  obtain ⟨pc,y,x,v,first⟩ := ServicePilotTickPrefix.one cl idle a i (by omega)
  obtain ⟨p,t,w,z',v',both⟩ := first.two d j (by omega)
  obtain ⟨r,y',x',live,ref,point⟩ := both.point.cut k le
  have timer := point.timer
  have delivery := TimerGate.deliver_prefix timer s.gf irr raised
  have handler := (TimerGate.outcomes timer s.gf irr raised).2.2 rfl
  let irq := entry x' (view (load pilot ram) v' x' r) s.gf
  have off : OffTables (token false + 40) ∧ OffTables 0x117000 := by
    constructor <;> intro tenant <;> cases tenant <;>
      simp [ServicePilotDenied.TableByte, Sys.KBootPages.root, token]
  have one : irq.m.mem (token false + 40) = 1 := by
    simp [irq, entry, install, current, ServicePilotDenied.frame_val, token]
    exact (primeAD_off timer.ready false off.1).trans timer.budget
  have wanted : irq.m.mem 0x117000 = 129 := by
    simp [irq, entry, install, current, ServicePilotDenied.frame_val]
    exact (primeAD_off timer.ready false off.2).trans timer.expected
  obtain ⟨o, stop⟩ := ServicePilotExitBridge.expired resident_checks.handler resident_checks.term
    delivery.saved rfl one wanted handler
  have post := ServiceResidentWipe.terminal resident_wipe false (bytes o)
  exact ⟨o, ⟨pc,y,x,v,first,p,t,w,z',v',both,r,y',x',live,ref,point,
    ⟨delivery,handler,stop⟩, finish first.point, finish both.point⟩, point.matched.work,
    stop.ticks, stop.branch, stop.refused, post, post.status, post.erased⟩

private theorem refusal_mem {x o : XSt} {v gf irr}
    (ready : BootCacheWalk.Ready pilot .a x.m) (d : TimerGate.Delivered x v gf irr)
    (handler : ServicePilotHandler.handle resident (entry x v gf) = some ⟨.retire,true,0⟩)
    (stop : ServicePilotExitBridge.Expired resident (entry x v gf) o)
    (a : Nat) (lo : 0x11b020 ≤ a) : o.m.mem a = x.m.mem a := by
  obtain ⟨sup,ctx⟩ := ServicePilotExitBridge.primed_warm (Same.ready ready)
  obtain ⟨w,call⟩ := ServicePilotExitBridge.issued_probe (irq := entry x v gf) resident_checks.handler
    (sup.saved ctx (BootGate.trap .timer v gf)) d.saved handler
  have eq : w = o := congrArg Prod.snd (Option.some.inj (call.issued.symm.trans stop.issued))
  subst w
  rw [call.memory a (by omega) (by change a ≠ 0x109000 + 40; omega)]
  have fields := d.saved.fields (a - (frame false + 120))
  rw [d.incoming.sp, Nat.add_sub_of_le (by rw [ServicePilotDenied.frame_val]; omega)] at fields
  rw [fields, entry, ServicePilotDenied.install_mem _ _ a (by unfold current; omega)
    (by rw [ServicePilotDenied.frame_val]; omega)]
  exact primeAD_off ready false (by
    intro t; cases t <;> simp only [ServicePilotDenied.TableByte, Sys.KBootPages.root] <;> omega)

open ServicePilotInvokeSafety (entryState)
open ServicePilotTickReplay (Segment)
open ServicePilotTickSync (Sync)

/-- Use the reference suffix only to transport the full run's preservation
back to the cut. No continuation is taken on the refused machine. -/
private theorem suffix_mem {ram s prev q next b u z out m}
    (cl : SafeCall ram s prev q next b u z out m) {pc y k x p w n}
    (seg : Segment (entryState s prev q u) pc y k) (sync : Sync 1 y x)
    (path : Live pc y p w n) (a : Nat) (lo : 0x11b020 ≤ a) : w.m.mem a = y.m.mem a := by
  induction path generalizing k x with
  | done => rfl
  | @step pc y i len j _ _ _ low pos hi dec f _ ih =>
    have more := ServicePilotTickSuffix.append seg (.step low pos hi dec f .done)
    have live := cl.every seg
    have c := live.operand dec
    obtain ⟨_,_,last⟩ := ServicePilotTickReplay.follow cl seg sync (.step low pos hi dec f .done)
    refine (ih more last).trans ?_
    obtain ⟨-,target⟩ := ServicePilotTickAccess.cached c sync.agrees sync.ready sync.valid sync.key
    have keep (e : ServicePilotTickEffect.Effect y x (exec1 i y) (exec1 i x)) :
        (exec1 i y).m.mem a = y.m.mem a := by
      have off : OffTables a := by
        intro t; cases t <;> simp only [ServicePilotDenied.TableByte, Sys.KBootPages.root] <;> omega
      rcases e.memory a off with ⟨_,eq⟩ | ⟨bad,_⟩
      · exact eq
      · simp only [Sys.KBootPages.privateByte, Sys.KBootPages.root] at bad
        omega
    cases i
    case st | stn | ldz => exact False.elim c
    case ret => contradiction
    case push =>
      exact keep (ServicePilotTickPush.push sync.agrees live.timer.ready sync.ready
        (ServicePilotTickPlain.push_bound cl seg dec) (target rfl))
    case pop =>
      exact keep (ServicePilotTickLoad.pop sync.agrees live.timer.ready sync.ready sync.privateEq (target rfl))
    case ld =>
      obtain ⟨_,rd⟩ := c
      exact keep (ServicePilotTickLoad.load sync.agrees live.timer.ready sync.ready sync.privateEq
        (by rw [rd.site.2]; decide) (target rfl))
    all_goals exact congrFun c.2 a

/-- The ledger at refusal, before the failure wipe. -/
theorem Failure.before {ram s prev q next b u z out m} {cl : SafeCall ram s prev q next b u z out m}
    {t d irr i j k o} (h : Failure cl t d irr i j k o) (a : Nat) (lo : 0x11b020 ≤ a) :
    o.m.mem a = (ServicePilotRecurring.input prev q s.layout).m.mem a := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,point,⟨delivery,handler,stop⟩,_⟩ := h.path
  have sync := point.matched.sync
  have seg := point.matched.reference
  obtain ⟨_,_,rest⟩ := ServicePilotTickSuffix.remainder cl seg
  have start := cl.execution.start
  exact (refusal_mem sync.ready delivery handler stop a lo).trans
    ((sync.controller a (by omega)).trans ((suffix_mem cl seg sync rest a lo).symm.trans
      ((cl.execution.run.preserved a (by omega)).trans
        ((start.prepared.controller a (by omega)).trans (start.saved.controller a lo)))))

#print axioms abort
#print axioms Failure.before
end FormLang.Architecture.ServiceResidentWitnessElf.Expired
