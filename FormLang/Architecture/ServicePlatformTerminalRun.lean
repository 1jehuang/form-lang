import FormLang.Architecture.ServicePlatformDone
import FormLang.Architecture.ServicePlatformDonePrice
import FormLang.Architecture.ServicePlatformFinalDma

/-! One projected launch, two actual serial rows, and the terminal debug
write. No observer substitutes for executing the message. The endpoint
is OUT, not the optional halt instruction that follows it. -/
namespace FormLang.Architecture.ServicePlatformTerminalRun
open Backend.X64 Backend.X64ShippedAccept BootByteWalk Hardware
open Backend.X64StagedRun (wire)
open Sys.KBootPages (Tenant)
open Sys.X86Trap (St)
open BootSerialReturn (S Within Uart)
open ServicePlatformDma (Schedule Batch requests)
open ServicePlatformInitBytes (byte)
open ServicePlatformRun (Started)
open ServicePlatformFinalRun (End)
open ServicePlatformFinal (Complete total)
open ServicePlatformDoneLive (start Off)
open ServicePlatformDoneStep (Path step)
open ServicePortLog (writes)
open ServicePlatformDone (fuel Report)

variable {initial ram : Bytes} {x : XSt} {B k j : Nat} {lsr gf : Nat → Nat}
  {mode : ServiceModeSwitch.Input} {scratch : St} {retire : BootInterrupt.Hook}
  {p : ServiceRun.Pair staged B lsr} {s : Schedule} {last : Batch} {t : Tenant} {r : End}

/-- Every argument other than the five checks is an execution input.
No receipt, cursor, success marker, or final state is supplied. -/
def run (ram : Bytes) (scratch : St) (gf lsr : Nat → Nat) (s : Schedule) (last : Batch)
    (t : Tenant) (f n g l i : Nat) : Option (S × List ServiceDma.Reply) := do
  let a ← ServicePlatformFinalRun.run ram scratch gf lsr s last t f n g l
  let u ← ServicePlatformDoneStop.attempt lsr i (start a)
  return (u,a.replies)

theorem exact {u : S} (h : Complete ram x scratch gf retire p k j s last t r)
    (d : Report p j r u) (f n g l i : Nat) :
    run ram scratch gf lsr s last t f n g l i =
      if f = 60 ∧ n = p.a.m ∧ g = 62 ∧ l = p.d.m ∧ i = fuel p j then some (u,r.replies) else none := by
  rw [run,h.exact]
  by_cases prior : f = 60 ∧ n = p.a.m ∧ g = 62 ∧ l = p.d.m
  · obtain ⟨rfl,rfl,rfl,rfl⟩ := prior
    simp only [and_self,↓reduceIte,true_and,Option.bind_eq_bind,Option.bind_some,d.exact]
    split <;> rfl
  · rw [ite_eq_right prior,ite_eq_right (fun ok => prior ⟨ok.1,ok.2.1,ok.2.2.1,ok.2.2.2.1⟩)]
    rfl

theorem exact_length (h : ServicePlatform.Handoff initial ram)
    (st : Started ram mode scratch gf retire p x k) (uart : Within B lsr)
    (io : ServicePlatformConsole.Console p j) (s : Schedule) (last : Batch) (t : Tenant)
    (f n g l i : Nat) : (run ram scratch gf lsr s last t f n g l i).isSome ↔
      s.length = k+49 ∧ f = 60 ∧ n = p.a.m ∧ g = 62 ∧ l = p.d.m ∧ i = fuel p j := by
  by_cases len : s.length = k+49
  · obtain ⟨r,c⟩ := ServicePlatformFinal.first h st uart io s last t len
    obtain ⟨u,d⟩ := ServicePlatformDone.execute c uart
    rw [exact c d,and_iff_right len]
    split
    · next ok => exact iff_of_true rfl ok
    · next bad => exact iff_of_false (by decide) bad
  · rw [run,ServicePlatformFinalRun.wrong_length h st len]
    simp [len]

#print axioms run
#print axioms exact
#print axioms exact_length
end FormLang.Architecture.ServicePlatformTerminalRun
