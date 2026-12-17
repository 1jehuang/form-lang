import FormLang.Architecture.ServiceResidentInterruptIndex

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
variable {ram : Bytes} {x : XSt}

/-- The recorded request identifies exactly the live resident decision. -/
theorem paid {f nonce count e a} (svc : Resume.Work ram f nonce count x e a) (q : Request) :
    ServiceResidentCalls.work e = some q ↔ Issue.choice x e = .run q := by
  have resp : e.response = (Issue.choice x e).result := svc.settled.post.result
  rw [ServiceResidentCalls.work, resp, Issue.choice, Admission.choose,
    Admission.parsed svc.settled.issue.parsed.row]
  cases e.frame.decode with
  | none => simp [Admission.decideRow, Admission.Decision.result, ServiceResidentCalls.ran]
  | some v =>
    have ran : ServiceResidentCalls.ran (ServiceResidentCalls.expected v) := by
      unfold ServiceResidentCalls.expected
      cases Sys.KInvoke.engine v.input v.code <;> rfl
    rw [Admission.decideRow]
    repeat' split
    all_goals simp_all [Admission.Decision.result, ServiceResidentCalls.ran]

/-- Zero service counts skipped entries, not elapsed hardware time. -/
theorem zero {f nonce count e a} (svc : Resume.Work ram f nonce count x e a) :
    ServiceResidentCalls.work e = none ↔ a.service = 0 := by
  obtain ⟨_, _, skip, run⟩ := svc.limits
  constructor
  · intro no
    refine (skip ?_).1
    rintro ⟨q, h⟩
    cases no.symm.trans ((paid svc q).mpr h)
  · intro h
    cases eq : ServiceResidentCalls.work e with
    | none => rfl
    | some q =>
      have := (run q ((paid svc q).mp eq)).1
      omega

#print axioms paid
#print axioms zero
end FormLang.Architecture.ServiceResidentWitnessElf.Interrupt
