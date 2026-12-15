import FormLang.Architecture.ServicePilotTickSync
import FormLang.Architecture.ServicePilotTickPlain
import FormLang.Architecture.ServicePilotTickPush
import FormLang.Architecture.ServicePilotTickLoad
import FormLang.Architecture.ServicePilotTickSuffix

/-! Replay at live byte PCs. An arbitrary resumed prefix, not just a chosen
successful trace, has the same control flow, operand addresses, private
words and decoded instructions as the reference. Only the resumed state
is stepped on the right, including its own page walks and A/D writes. -/
namespace FormLang.Architecture.ServicePilotTickReplay
open Backend.X64 Sys.KService
open BootByteWalk (Bytes)
open Sys.X86Trap (St)
open ServicePilotWitnessElf (pilot)
open ServicePilotLoadedRun (load)
open ServicePilotLoadedText (decodeAt)
open ServicePilotLiveDecode (bytes)
open ServicePilotLiveDecode renaming Trace → Live
open ServicePilotInvokeSafety (SafeCall entryState attempt Checked)
open ServicePilotTickSync (Sync)
open ServicePilotTickAccess (Target)
open ServicePilotTickEffect (Effect)

variable {ram : Bytes} {s : ServicePilotHistory.Setup} {q : Request} {u : St}
  {prev next z out g x y : XSt} {b m k pc budget len j : Nat} {i : XInstr}

abbrev Segment (g : XSt) := Live 0x200030 (ServicePilotCallWarm.post g)

/-- This holds even at a cut just before RET, where no more internal
instructions can execute but the translated stack operand is required. -/
structure Match (ram : Bytes) (q : Request) (g : XSt) (budget pc : Nat) (y x : XSt) (k : Nat) : Prop where
  reference : Segment g pc y k
  sync : Sync budget y x
  fetch : ServicePilotOneLoad.Fetch (load pilot ram) x
  work : k+3 ≤ 95*q.code.length+78 ∧ k+3 ≤ 24398
  decode : decodeAt (bytes x) pc = decodeAt (bytes y) pc
  pending : ∃ i len, decodeAt (bytes x) pc = some (i,len) ∧
    0x200030 ≤ pc ∧ 0 < len ∧ pc + len ≤ 0x2001a2
  operand : ∀ {i len}, decodeAt (bytes x) pc = some (i,len) →
    Checked q g y pc len i ∧ attempt x i = attempt y i ∧
    ∀ {wr v width}, attempt x i = some (wr,v,width) → Target y x wr v width

theorem here (call : SafeCall ram s prev q next b u z out m)
    (seg : Segment (entryState s prev q u) pc y k) (r : Sync budget y x) :
    Match ram q (entryState s prev q u) budget pc y x k := by
  have pre := call.decoded.run.every_prefix seg
  have live := call.every seg
  have text := r.text pre.text
  have eq := (text.decode_eq live.timer.code.1).trans pre.agree.symm
  obtain ⟨i,l,dec,lo,pos,hi,-⟩ := pre.next
  refine ⟨seg, r, ServicePilotOneLoad.fetch text (ServicePilotTickPages.text r.ready r.valid),
    ⟨live.work,live.timer.cost⟩,eq,⟨i,l,eq.trans dec,lo,pos,hi⟩,?_⟩
  intro op width d
  have h := live.operand (eq.symm.trans d)
  obtain ⟨same,t⟩ := ServicePilotTickAccess.cached h r.agrees r.ready r.valid r.key
  exact ⟨h,same,fun a => t (same.symm.trans a)⟩

private theorem plain {q g i pc len} (c : Checked q g y pc len i) (no : attempt y i = none) :
    (exec1 i y).m.mem = y.m.mem := by
  cases i <;> try contradiction
  all_goals exact c.2

private theorem effect (call : SafeCall ram s prev q next b u z out m)
    (seg : Segment (entryState s prev q u) pc y k) (r : Sync budget y x)
    (d : decodeAt (bytes y) pc = some (i,len))
    (f : Guest.Fetch.byteNext ((pc : Int) + len) y i = some (j : Int)) :
    Effect y x (exec1 i y) (exec1 i x) := by
  have live := call.every seg
  have c := live.operand d
  by_cases no : attempt y i = none
  · obtain ⟨agree, -, mem, tlb, key, ready⟩ := ServicePilotTickPlain.plain call seg d no r.agrees
    exact ⟨agree, ready r.ready, tlb.symm ▸ r.valid, key,
      fun a _ => .inl ⟨congrFun mem a,congrFun (plain c no) a⟩⟩
  obtain ⟨-,target⟩ := ServicePilotTickAccess.cached c r.agrees r.ready r.valid r.key
  have hy := live.timer.ready
  cases i <;> try contradiction
  case push =>
    exact ServicePilotTickPush.push r.agrees hy r.ready
      (ServicePilotTickPlain.push_bound call seg d) (target rfl)
  case pop => exact ServicePilotTickLoad.pop r.agrees hy r.ready r.privateEq (target rfl)
  case ld =>
    obtain ⟨_,rd⟩ := c
    exact ServicePilotTickLoad.load r.agrees hy r.ready r.privateEq (by rw [rd.site.2]; decide)
      (target rfl)

private theorem jump (r : Sync budget y x) (i : XInstr) (a : Int) :
    Guest.Fetch.byteNext a x i = Guest.Fetch.byteNext a y i := by
  cases i <;> try rfl
  simp only [Guest.Fetch.byteNext, r.agrees.zf]

variable {p n : Nat} {w : XSt}

/-- The resumed suffix exists with exactly the original length. No cache
hit or side condition about the eventual result is required. -/
theorem follow (call : SafeCall ram s prev q next b u z out m)
    (seg : Segment (entryState s prev q u) pc y k) (r : Sync budget y x)
    (path : Live pc y p w n) : ∃ t, Live pc x p t n ∧ Sync budget w t := by
  induction path generalizing k x with
  | done => exact ⟨_,.done,r⟩
  | step lo pos hi dec f _ ih =>
    have d := (here call seg r).decode.trans dec
    have a := (jump r _ _).trans f
    have more := ServicePilotTickSuffix.append seg (.step lo pos hi dec f .done)
    obtain ⟨t,path,last⟩ := ih more (r.advance (effect call seg r dec f))
    exact ⟨t,.step lo pos hi d a path,last⟩

/-- Conversely, every live trace from the resumed state follows the
reference. Its own endpoint is covered, not one picked for this proof. -/
theorem every (call : SafeCall ram s prev q next b u z out m)
    (seg : Segment (entryState s prev q u) pc y k) (r : Sync budget y x)
    (path : Live pc x p w n) : ∃ t, Live pc y p t n ∧
      Match ram q (entryState s prev q u) budget p t w (k+n) := by
  induction path generalizing k y with
  | done => exact ⟨_,.done,here call seg r⟩
  | step lo pos hi dec f _ ih =>
    have d := (here call seg r).decode.symm.trans dec
    have a := (jump r _ _).symm.trans f
    have more := ServicePilotTickSuffix.append seg (.step lo pos hi d a .done)
    obtain ⟨t,path,last⟩ := ih more (r.advance (effect call seg r d a))
    exact ⟨t,.step lo pos hi d a path,by rw [Nat.add_right_comm] at last; exact last⟩

theorem remainder (call : SafeCall ram s prev q next b u z out m)
    (seg : Segment (entryState s prev q u) pc y k) (r : Sync budget y x) :
    ∃ n w, k+n = m ∧ Live pc x 0x2001a1 w n ∧ Sync budget z w := by
  obtain ⟨n,eq,rest⟩ := ServicePilotTickSuffix.remainder call seg
  obtain ⟨w,tr,last⟩ := follow call seg r rest
  exact ⟨n,w,eq,tr,last⟩

/-- Stop again at an arbitrary later boundary. There is always an exact
continuation through pending RET, even if the continuation is empty. -/
theorem continue_from (call : SafeCall ram s prev q next b u z out m)
    (seg : Segment (entryState s prev q u) pc y k) (r : Sync budget y x)
    (path : Live pc x p w n) :
    ∃ t, Match ram q (entryState s prev q u) budget p t w (k+n) ∧
      ∃ l j, k+n+l = m ∧ Live p w 0x2001a1 j l ∧ Sync budget z j := by
  obtain ⟨t,-,atP⟩ := every call seg r path
  exact ⟨t,atP,remainder call atP.reference atP.sync⟩

#print axioms here
#print axioms follow
#print axioms every
#print axioms remainder
#print axioms continue_from
end FormLang.Architecture.ServicePilotTickReplay
