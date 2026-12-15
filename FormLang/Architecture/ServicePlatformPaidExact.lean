import FormLang.Architecture.ServicePlatformPaidRun

/-! Exact fuel for both deliveries and both paid dispatches. -/
namespace FormLang.Architecture.ServicePlatformPaidExact
open Backend.X64 Backend.X64ShippedAccept Hardware
open BootByteWalk (Bytes)
open Sys.KBootPages (Tenant)
open Sys.X86Trap (St)
open BootSerialReturn (S)
open ServicePlatformDma (Schedule Batch)
open ServicePlatformIntRun (Event)
open ServicePlatformExitReset (output)
open ServicePlatformSettleDispatch (Sent dest count)
open ServicePlatformSettleStep (atPC)
open ServicePlatformPaidRun (run accepted)

variable {initial ram : Bytes} {scratch : St} {gf lsr : Nat → Nat} {s : Schedule}
  {last : Batch} {tenant : Tenant} {aCpu bCpu yA vA zA yB vB zB : XSt}
  {a e : Event} {rs : List ServiceDma.Reply} {t u : S} {r : Sys.KAdmission.Mem}
  {n l reads f₁ g₁ f₂ g₂ : Nat}

theorem exact (fire : ∀ f, ServicePlatformVoluntaryDma.execute ram scratch gf s last tenant 80 80 f =
      if f = 60 then some (aCpu,a,rs) else none)
    (one : Sent lsr a.ram (ServicePlatformExitGate.handler aCpu a) t n false yA vA zA r f₁ g₁)
    (off : t.reads = reads)
    (again : ∀ k, ServicePlatformPaidRun.again (output zA) scratch gf k =
      if k = 62 then some (bCpu,e) else none)
    (two : Sent (fun q => lsr (reads + q)) e.ram (ServicePlatformFinalGate.handler bCpu e)
      u l true yB vB zB r f₂ g₂) (f i g k : Nat) :
    run ram scratch gf lsr s last tenant f i g k =
      if f = 60 ∧ i = count n f₁ g₁ ∧ g = 62 ∧ k = count l f₂ g₂ then
        some ⟨atPC t (output zA) (dest false),atPC u (output zB) (dest true),output zB,rs⟩
      else none := by
  simp only [run,fire,Option.bind_eq_bind]
  by_cases hf : f = 60
  · simp only [ite_eq_left hf,and_iff_right hf,Option.bind_some,accepted one]
    by_cases hi : i = count n f₁ g₁
    · simp only [ite_eq_left hi,and_iff_right hi,Option.bind_some,atPC,off,again]
      by_cases hg : g = 62
      · simp only [ite_eq_left hg,and_iff_right hg,Option.bind_some,accepted two]
        by_cases hk : k = count l f₂ g₂
        · simp only [ite_eq_left hk,Option.bind_some]; rfl
        · simp only [ite_eq_right hk,Option.bind_none]
      · simp only [Option.bind_none,hg,false_and,ite_false]
    · simp only [Option.bind_none,hi,false_and,ite_false]
  · simp only [Option.bind_none,hf,false_and,ite_false]

variable {x : XSt} {B j : Nat} {mode : ServiceModeSwitch.Input}
  {retire : BootInterrupt.Hook} {p : ServiceRun.Pair staged B lsr}

theorem wrong_length (h : ServicePlatform.Handoff initial ram)
    (start : ServicePlatformRun.Started ram mode scratch gf retire p x j)
    (len : s.length ≠ j + 49) (last : Batch) (tenant : Tenant) (f i g k : Nat) :
    run ram scratch gf lsr s last tenant f i g k = none := by
  unfold run
  rw [ServicePlatformVoluntaryDma.fixed h start]
  cases eq : ServicePlatformExitDma.execute ram scratch gf s last tenant f with
  | none => rfl
  | some => exact False.elim (len ((ServicePlatformExitDma.exact_length h start s last tenant f).mp
      (by rw [eq]; rfl)).1)

#print axioms exact
#print axioms wrong_length
end FormLang.Architecture.ServicePlatformPaidExact
