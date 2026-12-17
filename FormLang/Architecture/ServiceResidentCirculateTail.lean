import FormLang.Architecture.ServiceResidentCirculateGuard
import FormLang.Architecture.ServiceResidentCirculateLink
import FormLang.Architecture.ServiceResidentCirculateCut

namespace FormLang.Architecture.ServiceResidentWitnessElf.Circulate
open Backend.X64
open ServicePilotWirePoll (Status)
open Enroll (S machine)
open Packet (Code)
open Sys.KService (Bank)
open Sys.KResident (Header Batch Entry State play Store History play_history)
open Sys.KReady.Progress (Call Round Drain Fragment Invocation drain_play maskFlag)
open ServicePilotRecurring (counter)
open ServicePilotLiveDecode (bytes)
open Sys.KService (Request)
open Sys.KServiceSession (Frame)
open Repeat (Channels)
open Resume (Work Report)
variable {ram : BootByteWalk.Bytes} {origin : XSt} {h : Header} {f : Controller.Inputs}
variable {n j m ptr : Nat} {s t : Bank} {x y : XSt} {e : Entry} {es : List Entry}
variable {first : Bool} {u w : Status} {io : Channels} {c last : Call} {cs : List Call}
variable {rows : List Row} {row : Row} {out : End}
variable {link : Option Link}

/-- The miss or serial-refusal interval following the published rows.
A refused wire is already charged to the final row; its only cut here
is the scrubbed endpoint. 'cleanup' carries the changing store trace. -/
def TailCut (origin : XSt) (ie : Bool) (u w : Status) (irq : Mask.Supply)
    (link : Option Link) (j : Nat) : End → Prop
  | .next _ y dst => ∃ x s q, link = some ⟨false,x,dst,s⟩ ∧
      Advance.run j (start false x) = some q ∧ Advance.Keeps x q.cpu ∧
      (j < 286 → Advance.Checked q) ∧
      Advance.run (286-j) q = some (.caller ⟨0x11eb26,y⟩)
  | .full first c b => ∃ x s io sel, link = some ⟨first,x,io,s⟩ ∧ Selection first x sel c ∧
      Resume.Erased (.post (.scrub b (Done.last b false))) ∧
      Resume.drive origin ie u w irq 20536 (Resume.latch (.issue io (Packet.entry sel))) =
        some (.prior (.failed (.post (.scrub b (Done.last b false))))) ∧
      ((j < cost first c ∧ ∃ q, Advance.run j (start first x) = some q ∧
        Advance.Keeps (start first x).cpu q.cpu ∧ Advance.Checked q) ∨
      ∃ k q, j = cost first c + k ∧ k ≤ 20536 ∧
        Repeat.drive origin ie u w irq k (.issue io (Packet.entry sel)) = some q ∧
        ∃ y, Repeat.view q = some ⟨io.reads,io.rx,io.sent,y⟩ ∧
          y.m.mem = sel.m.mem ∧ Repeat.cleanup (20536-k) q)
  | .refused last => j = 0 ∧ link = none ∧ Resume.Erased last

private theorem vacant_cut {i : Nat} (vac : Advance.Vacant x y i (x.r 13) c) (le : j ≤ 286) :
    ∃ q, Advance.run j (start false x) = some q ∧ Advance.Keeps x q.cpu ∧
      (j < 286 → Advance.Checked q) ∧
      Advance.run (286-j) q = some (.caller ⟨0x11eb26,y⟩) := by
  rw [start, ite_eq_right (by decide), ite_eq_left vac.zero]
  have tail := vac.path.path
  rw [← Nat.add_sub_of_le le, Advance.run_add] at tail
  cases eq : Advance.run j (.caller ⟨0x11eb05,x⟩) with
  | none => simp [eq] at tail
  | some q =>
    rw [eq, Option.bind_some] at tail
    refine ⟨q,rfl,?_,fun lt => (vac.path.before lt eq).2,tail⟩
    rcases Nat.eq_or_lt_of_le le with rfl | lt
    · have e := Option.some.inj (eq.symm.trans vac.path.path)
      subst q
      exact vac.path.last
    · exact (vac.path.before lt eq).1

theorem tail_cut (p : Ending ram origin h u w n es link out)
    (ie : Bool) (irq : Mask.Supply) (le : j ≤ out.extra) : TailCut origin ie u w irq link j out := by
  cases out with
  | next i y dst =>
    obtain ⟨x,s,c,eq,_,vac⟩ := p
    obtain ⟨q,pass⟩ := vacant_cut vac le
    exact ⟨x,s,q,eq,pass⟩
  | full first c b =>
    obtain ⟨x,s,io,e,tail,sel,bad,eq,_,_,scan,ov,recov⟩ := p
    obtain ⟨run,erased⟩ := teardown (io := io) ov recov ie irq
    refine ⟨x,s,io,sel,eq,scan,erased,run,?_⟩
    by_cases lt : j < cost first c
    · exact .inl ⟨lt,scan.cut lt⟩
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt lt)
    have cap : k ≤ 20536 := Nat.le_of_add_le_add_left le
    obtain ⟨q,path,view⟩ := overflow_cut (io := io) ov recov ie irq cap
    exact .inr ⟨k,q,rfl,cap,path,view⟩
  | refused last => exact ⟨Nat.eq_zero_of_le_zero le,p⟩

#print axioms tail_cut

end FormLang.Architecture.ServiceResidentWitnessElf.Circulate
