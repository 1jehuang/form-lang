import FormLang.Architecture.ServicePlatformFinalTail
import FormLang.Architecture.ServicePlatformFinalObserve
import FormLang.Architecture.ServicePlatformFinalText

/-! One execution, including both projected retirements. Queue observation
is a separate check on the resulting memory and actual row logs. The two
row budgets count instructions, not LSR samples or elapsed cycles. -/
namespace FormLang.Architecture.ServicePlatformFinalRun
open Backend.X64 Backend.X64ShippedAccept BootByteWalk Hardware
open Backend.X64StagedRun (wire)
open Sys.KBootPages (Tenant)
open Sys.X86Trap (St)
open BootSerialReturn (S Within)
open ServicePlatformDma (Schedule Batch requests)
open ServicePlatformInitBytes (byte)
open ServicePlatformIntRun (Event)
open ServicePlatformExitReset (output)
open ServicePlatformFirstResume (Output)
open ServicePlatformRun (Started)

structure End where
  first : S
  second : S
  cpu : XSt
  replies : List ServiceDma.Reply

def run (ram : Bytes) (scratch : St) (gf lsr : Nat → Nat) (s : Schedule) (last : Batch)
    (t : Tenant) (f n g q : Nat) : Option End := do
  let (row,b,pc,cpu,m,replies) ← ServicePlatformResult.run ram scratch gf lsr s last t f n g
  let irq ← ServicePlatformExitRun.deliverAt true b.user cpu pc m gf
  let (second,final) ← ServicePlatformExitTail.runAt true (fun i => lsr (row.reads+i)) cpu irq q
  return ⟨row,second,final,replies⟩

/-- Follow the ZF set by TEST in the returned dispatcher, not a supplied
PC. The monitor uses the live block and continues at the actual cursor. -/
def End.observe (r : End) (lsr : Nat → Nat) (B : Nat) :=
  let mem := byte r.cpu
  let site := BootCallSite.service
  let pc := if r.cpu.zf then site.donePC else site.resumePC
  ServicePlatformFinalObserve.observe lsr B r.first r.second pc
    (ServiceLoader.block mem 0x101044 39) (ServiceLoader.block mem 0x100d94 32)

variable {ram m : Bytes} {scratch : St} {gf lsr : Nat → Nat} {s : Schedule} {last : Batch}
  {t : Tenant} {B k n q j : Nat} {p : ServiceRun.Pair staged B lsr}
  {x v base zr guest yr y z : XSt} {a e : Event} {row second : S} {b : Output}
  {replies : List ServiceDma.Reply}

theorem exact (prior : ∀ f i g, ServicePlatformResult.run ram scratch gf lsr s last t f i g =
      if f = 60 ∧ i = n ∧ g = 62 then some (row,b,0x200044,guest,m,replies) else none)
    (offset : row.reads = p.a.t.reads)
    (d : ServicePlatformFinalGate.Gate ram zr a b.user guest m gf e)
    (o : ServicePlatformFinalTail.Done p zr a guest e second q y z)
    (f i g l : Nat) : run ram scratch gf lsr s last t f i g l =
      if f = 60 ∧ i = n ∧ g = 62 ∧ l = q then some ⟨row,second,output z,replies⟩ else none := by
  rw [run,prior]
  by_cases ok : f = 60 ∧ i = n ∧ g = 62
  · obtain ⟨rfl,rfl,rfl⟩ := ok
    simp only [and_self,↓reduceIte,true_and,Option.bind_eq_bind,Option.bind_some,d.hit,o.exact offset]
    split <;> rfl
  · rw [ite_eq_right ok,ite_eq_right (fun h => ok ⟨h.1,h.2.1,h.2.2.1⟩)]
    rfl

theorem observed (p : ServiceRun.Pair staged B lsr) (c : ServicePlatformConsole.Console p j)
    (prev : ServicePlatformExitTail.Done p x v base a row n yr zr)
    (o : ServicePlatformFinalTail.Done p zr a guest e second q y z)
    (live : ServicePlatformFinalText.Linked (byte (output z))) (rs : List ServiceDma.Reply) :
    (End.mk row second (output z) rs).observe lsr B = some (wire,33,j) :=
  ServicePlatformFinalObserve.observed p c prev.matchesRow prev.matchesReads
    o.matchesRow o.matchesReads o.retired.next live.finish live.message

theorem wrong_length {initial : Bytes} {mode : ServiceModeSwitch.Input} {retire : BootInterrupt.Hook}
    (h : ServicePlatform.Handoff initial ram) (start : Started ram mode scratch gf retire p x k)
    (len : s.length ≠ k+49) (last : Batch) (t : Tenant) (f i g l : Nat) :
    run ram scratch gf lsr s last t f i g l = none := by
  rw [run,ServicePlatformResult.wrong_length h start len]
  rfl

#print axioms exact
#print axioms observed
#print axioms wrong_length
end FormLang.Architecture.ServicePlatformFinalRun
