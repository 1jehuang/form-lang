import FormLang.Architecture.ServicePlatformBootImage
import FormLang.Architecture.ServicePlatformBootPlan
import FormLang.Architecture.ServicePlatformInstallPrice
import FormLang.Architecture.ServicePlatformInstallMode
import FormLang.Architecture.ServicePlatformInstallCertificate

/-! From a supplied staged file to the terminal OUT. The environment supplies
mode preconditions, a sequential DMA schedule and a UART oracle, not intermediate states. -/
namespace FormLang.Architecture.ServicePlatformBootRun
open Backend.X64 Backend.X64ShippedAccept BootByteWalk Hardware
open Sys.KBootPages (Tenant)
open Sys.X86Trap (St)
open BootSerialReturn (S)
open ServicePlatformDma (Schedule Batch requests)
open ServicePlatformPaidSerial (plan plan_eq)
open ServicePlatformSerialCount (hits)
/-- All external inputs. Scratch and register inputs supply unconstrained
initial register values, not witnesses for intermediate execution. -/
structure World where
  file : ByteArray
  initial : Bytes
  pre : Batch
  mode : ServiceModeSwitch.Input
  scratch : St
  gf : Nat → Nat
  lsr : Nat → Nat
  s : Schedule
  last : Batch
  t : Tenant

def World.start (w : World) := ServiceDma.run w.pre (ServicePlatformBootImage.load w.file w.initial)

def Valid (w : World) : Prop := w.file = staged ∧ ServiceModeSwitch.Ready w.mode

variable {w : World} {f n g l i limit : Nat}

theorem Valid.loaded (v : Valid w) :
    ServiceDma.run w.pre (ServiceLoader.load staged w.initial) = w.start := by
  rw [World.start,v.1,ServicePlatformBootImage.loaded]

theorem Valid.handoff (v : Valid w) : ServicePlatform.Handoff w.initial w.start.1 :=
  ⟨w.pre,congrArg Prod.fst v.loaded⟩

def result (old : List ServiceDma.Reply) (p : S × List ServiceDma.Reply) := (p.1,old ++ p.2)

/-- Validate the switch output expected by the long-mode projection. IP is
passed on to the landing decoder rather than replaced by the expected value. -/
def controls (c : ServiceModeSwitch.Output) : Bool :=
  c.gdtrSource == 0x1010a8 && c.cr4 == 32 && c.cr3 == 0x103000 && c.cs == 8 &&
  c.eferWrite.testBit 8 && c.eferWrite.testBit 11 && c.cr0.testBit 31 &&
  c.cr0.testBit 16 && c.cr0.testBit 3 && !c.interrupts && !c.direction

def raw (w : World) (f n g l i : Nat) : Option (S × List ServiceDma.Reply) :=
  if ServicePlatformBootImage.accepts w.file then
    let d := w.start
    (ServiceModeSwitch.run (ServiceLoader.block d.1 w.mode.ip 57) w.mode).bind fun c =>
      if controls c then
        (ServicePlatformPaidTerminal.run d.1 w.scratch w.gf w.lsr w.s w.last w.t f n g l i c.ip).map
          (result d.2)
      else none
  else none

def terminal (w : World) (f n g l i : Nat) :=
  ServicePlatformPaidTerminal.run w.start.1 w.scratch w.gf w.lsr w.s w.last w.t f n g l i

theorem factor (v : Valid w) : raw w f n g l i = (terminal w f n g l i).map (result w.start.2) := by
  obtain ⟨c,e⟩ := ServicePlatform.enter v.handoff v.2
  have a := e.controls
  have ok : controls c = true := by
    rw [controls,a.gdtrSource,a.cr4,a.cr3,a.cs,a.lme,a.nxe,a.pg,a.wp,a.ts,a.interrupts,a.direction]
    rfl
  simp only [raw,ite_eq_left (ServicePlatformBootImage.accepted.mpr v.1),e.run,Option.bind_some,
    ite_eq_left ok,a.ip,terminal]

theorem reject (bad : ¬ Valid w) : raw w f n g l i = none := by
  unfold raw
  split
  · rename_i yes
    have no : ¬ ServiceModeSwitch.admitted w.mode = true :=
      fun r => bad ⟨ServicePlatformBootImage.accepted.mp yes,r⟩
    simp only [ServiceModeSwitch.run,ite_eq_right no,Option.bind_none]
  · rfl

theorem exact : (raw w f n g l i).isSome ↔ Valid w ∧ w.s.length = 782 ∧ f = 60 ∧ g = 62 ∧
    ∃ j, ServicePlatformPaidSafety.Budget w.lsr j n l i := by
  by_cases v : Valid w
  · obtain ⟨_,start⟩ := ServicePlatformInstallPrice.uniform v.handoff
    rw [factor v,Option.isSome_map,terminal,ServicePlatformPaidSerial.exact v.handoff
      (start w.initial w.gf),and_iff_right v]
  · simp only [reject v,Option.isSome_none,Bool.false_eq_true,v,false_and]

/-- The finite planner controls fuel only. Neither the endpoint nor the log
is synthesized by the planner. -/
def run (w : World) (limit : Nat) :=
  (plan w.lsr limit).bind fun (_,n,l,i) => raw w 60 n 62 l i

theorem accepted (w : World) (limit : Nat) : (run w limit).isSome ↔
    w.file = staged ∧ ServiceModeSwitch.Ready w.mode ∧ w.s.length = 782 ∧ 119 ≤ hits w.lsr limit := by
  rw [← ServicePlatformBootPlan.enough,run]
  cases eq : plan w.lsr limit with
  | none => simp
  | some p =>
    obtain ⟨j,n,l,i⟩ := p
    have cost : ∃ k, ServicePlatformPaidSafety.Budget w.lsr k n l i := ⟨j,(plan_eq.mp eq).1⟩
    simp only [Option.bind_some,exact,Valid,cost,Option.isSome_some,and_true,and_assoc]

theorem split {u rs} (ok : run w limit = some (u,rs)) : Valid w ∧
    ∃ j n l i out, plan w.lsr limit = some (j,n,l,i) ∧ terminal w 60 n 62 l i = some (u,out) ∧
      rs = w.start.2 ++ out := by
  obtain ⟨⟨j,n,l,i⟩,found,done⟩ := Option.bind_eq_some_iff.mp ok
  change raw w 60 n 62 l i = some (u,rs) at done
  have v := (exact.mp (Option.isSome_of_eq_some done)).1
  rw [factor v] at done
  obtain ⟨⟨a,out⟩,res,h⟩ := Option.map_eq_some_iff.mp done
  obtain ⟨rfl,rfl⟩ := (show a = u ∧ w.start.2 ++ out = rs by simpa only [result,Prod.mk.injEq] using h)
  exact ⟨v,j,n,l,i,out,found,res,rfl⟩

#print axioms Valid.loaded
#print axioms Valid.handoff
#print axioms factor
#print axioms reject
#print axioms exact
#print axioms accepted
#print axioms split
end FormLang.Architecture.ServicePlatformBootRun
