import FormLang.Architecture.ServicePilotFaultLive
import FormLang.Architecture.ServicePilotFaultBoundary
import FormLang.Architecture.ServicePilotProbeBoot
import FormLang.Architecture.ServicePilotTickSelect

/-! Select an occurrence in the actual history following both startup probes.
The normal continuation identifies the call, its timer plan and its cuts.
A denied attempt and terminal cleanup replace that continuation. The suffix,
reply and next reset are *not* run on this alternative. -/
namespace FormLang.Architecture.ServicePilotFaultWindow
open Backend.X64 (XSt)
open Sys.KService Sys.KServiceMailbox
open Sys.X86Trap (St)
open BootByteWalk (Bytes)
open ServicePilotHistory (Schedule expected)
open ServicePilotBootWindow (inputsOf)
open ServicePilotTickHistory (Chain Plans)
open ServicePilotTickRound (Step Path)
open ServicePilotProbeBoot (Plan)
open ServicePilotInvokeSafety (SafeCall attempt)
open ServicePilotRecurring (counter)
open ServicePilotWitnessElf (pilot)
open ServicePilotLoadedRun (load)
open ServicePilotPrefixTimer (view)
open ServicePilotFaultBoundary (Boundary)
open ServicePilotFaultPath (Covers)
open ServicePilotFaultLive (Refusal)

variable {ram : Bytes} {q : Request} {v : St} {credit pc k : Nat} {x : XSt}

/-- The actual pending operand cannot touch even a single guard byte. -/
theorem disjoint (h : Boundary ram q v credit pc x k) {i len wr a width}
    (dec : ServicePilotLoadedText.decodeAt (ServicePilotLiveDecode.bytes x) pc = some (i,len))
    (op : attempt x i = some (wr,a,width)) (j : Nat) (lt : j < width) :
    a+j < 0x202000 ∨ 0x203000 ≤ a+j := by
  have safe := h.access dec op
  obtain ⟨p,_,tr⟩ := safe.translated
  have ok := (tr j (by rw [safe.quad] at lt; exact lt)).2.2
  by_cases lo : 0x202000 ≤ a+j
  · by_cases hi : a+j < 0x203000
    · rw [(h.guard lo hi).1 wr] at ok
      contradiction
    · exact .inr (Nat.le_of_not_gt hi)
  · exact .inl (Nat.lt_of_not_ge lo)

/-- If the address register names the guard, neither direction needs a
separate translation-denial hypothesis. -/
theorem guard_data (h : Boundary ram q v credit pc x k) {op : X86.Insn} {ra wr}
    (target : ServicePilotDenied.target op = some (ra,wr))
    (lo : 0x202000 ≤ x.m.reg ra) (hi : x.m.reg ra < 0x203000) (err : Nat) (gf : Nat → Nat) :
    ∃ z, Refusal x (ServicePilotDenied.access x op) (view (load pilot ram) v x pc) credit err gf z :=
  ServicePilotFaultLive.data h.timer target ((h.guard lo hi).1 wr) err gf

/-- Every guard byte gives a denied fetch alternative even when no register
contains a guard address. The saved instruction pointer is that byte. -/
theorem guard_fetch (h : Boundary ram q v credit pc x k) {rip : Nat}
    (lo : 0x202000 ≤ rip) (hi : rip < 0x203000) (err : Nat) (gf : Nat → Nat) :
    ∃ z, Refusal x (ServicePilotDeliveredAD.fetchX x rip) (view (load pilot ram) v x rip)
      credit err gf z := ServicePilotFaultLive.fetch h.timer (h.guard lo hi).2 err gf

variable {f : Schedule} {plans : Plans} {p : Plan} {b mid y : XSt} {es : List Event}
  {n d : Nat} {as bs : List Request}

/-- The first chain starts at the raw result of the timer probe. Both
chains use the same setup schedule and plan indices. The bound counts only
completed guest work, the selected prefix through its CALL, resets, four
probe marker stores, spinner jumps and continuing dispatch slices. It
reserves two dispatches for the selected call even when it takes fewer. -/
structure Selected (ram : Bytes) (p : Plan) (f : Schedule) (plans : Plans) (b y : XSt)
    (n d : Nat) (as : List Request) (q : Request) (bs : List Request)
    (prev after : XSt) (prior ticks : Nat) : Prop where
  left : Chain ram f plans 0 b as (as.map expected) prev prior ticks
  index : counter prev = as.length
  split : ∃ work t rest more,
    Step ram (f as.length) (plans as.length) prev q after work t ∧
    Chain ram f plans (as.length+1) after bs (bs.map expected) y rest more ∧
    n = prior+(work+rest) ∧ d = ticks+(t+more) ∧
    ∃ next u z out m, ∃ c : SafeCall ram (f as.length) prev q next work u z out m,
      Path c (plans as.length m) after ∧ t = (plans as.length m).count ∧
      Covers c (plans as.length m) after (Boundary ram q)
  dispatches : ticks + 2 + 2 ≤ 22
  cost : ∀ j, j + 3 ≤ 95*q.code.length + 78 →
    prior + (j+1) + 11283*(3+as.length) + 21*(ticks+2+2) + 4 + p.timer.jumps ≤
      221265 + p.timer.jumps

theorem at_call (run : ServicePilotProbeBoot.Run ram x p f plans es b mid y n d)
    (pick : inputsOf es = as ++ q :: bs) :
    ∃ prev after prior ticks, Selected ram p f plans b y n d as q bs prev after prior ticks := by
  obtain ⟨prev,after,prior,ticks,work,t,rest,more,left,step,right,hn,hd,index,
      next,u,z,out,m,c,path,nt,_⟩ :=
    ServicePilotTickSelect.body_at_call run.body run.startup.ready run.startup.zero pick
  obtain ⟨cost,_,_,cap⟩ := left.result run.startup.ready (by rw [run.startup.zero]; decide)
  have size := (ServicePilotTickWork.bounds es).1
  rw [pick,List.length_append,List.length_cons] at size
  refine ⟨prev,after,prior,ticks,left,index,
    ⟨work,t,rest,more,step,right,hn,hd,next,u,z,out,m,c,path,nt,
      ServicePilotFaultBoundary.cover path⟩,by omega,?_⟩
  intro j pending
  have := ServicePilotTickWork.interrupted pick prior ticks j cost.cost.1 cap pending
  omega

#print axioms disjoint
#print axioms guard_data
#print axioms guard_fetch
#print axioms at_call
end FormLang.Architecture.ServicePilotFaultWindow
