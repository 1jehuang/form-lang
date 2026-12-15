import FormLang.Architecture.ServicePlatformBootRun
import FormLang.Architecture.ServicePlatformBootTraffic
import FormLang.Architecture.ServicePlatformBootReply
import FormLang.Architecture.ServicePlatformSwitchChain

/-! An executable acceptance criterion and soundness theorem for the staged pair.
This connects the existing machine projections, not a cycle or physical execution model. -/
namespace FormLang.Architecture.ServicePlatformBoot
open Backend.X64 Backend.X64ShippedAccept BootByteWalk Hardware
open Sys.KBootPages (Tenant)
open Sys.X86Trap (St)
open BootSerialReturn (S)
open ServicePlatformDma (Schedule Batch requests)
open ServicePlatformPaidSerial (plan plan_eq)
open ServicePlatformSerialCount (hits)
open ServicePlatformBootRun (World Valid terminal run accepted)
variable {w : World} {limit : Nat} {u : S} {rs : List ServiceDma.Reply}

/-- Entry, landing, task setup, IDT and port setup, CALL. -/
def install := 15 + 5 + 7 + 385 + 36 + 1

/-- User INT 128, normalization, voluntary handler, shim, guest, RET,
two publication stores, INT 129 and its normalization. Delivery itself is
an architectural transition, not a counted software instruction. -/
def user (fuel : Nat) := 1 + ServicePlatformNormalize.cost false + 80 + 12 + fuel + 1 + 2 + 1 +
  ServicePlatformNormalize.cost true

/-- Count each actual switch once, and each successful REP comparison once.
The three variable arguments charge A and B exit handlers and DONE through
OUT. Excludes loader, DMA, projection changes, and optional HLT. -/
def charged (steps n l i : Nat) :=
  install + steps + (30+28+28+28) + user 60 + user 62 + n + l + i

/-- The first and last cut of the chain are explicit. The launch witness is
uniform in pad and registers. Flow uses this same launch result for the first
restore, actual peer dispatches for the other three, and the real terminal state. -/
structure Stages (w : World) (limit : Nat) (u : S) (rs : List ServiceDma.Reply)
    (x : XSt) (n l i : Nat) (out : List ServiceDma.Reply) : Prop where
  launch : ∀ pad regs, ServicePlatformLaunch.Run w.start.1
    (ServicePlatformSnapshot.image w.start.1 pad) regs x 733
  planned : plan w.lsr limit = some (u.reads,n,l,i)
  ran : terminal w 60 n 62 l i = some (u,out)
  replies : rs = w.start.2 ++ out
  safe : ServicePlatformPaidSafety.Safe w.start.1 w.lsr w.s w.last 733 60 n 62 l i u out
  flow : ServicePlatformSwitchChain.Flow w.start.1 w.scratch w.gf w.lsr w.s w.last w.t x 60 n 62 l i u out
  count : charged w.s.length n l i = 28529 + 3*u.reads
  lower : 28886 ≤ charged w.s.length n l i

structure Complete (w : World) (limit : Nat) (u : S) (rs : List ServiceDma.Reply) : Prop where
  valid : Valid w
  boot : ∃ c r, ServicePlatform.Entry w.start.1 w.mode c ∧
    ServicePlatformInstallMode.decodedCount (ServiceLoader.block w.start.1 w.mode.ip 57) w.mode = some 15 ∧
    ServicePlatformInstallCertificate.Certificate w.start.1 r ∧
    ServicePlatformInstallBoot.setup w.start.1 c.ip = some (ServicePlatformInstallBoot.expected w.start.1)
  stages : ∃ x n l i out, Stages w limit u rs x n l i out
  first : hits w.lsr u.reads = 119 ∧ (∀ j, j < u.reads → hits w.lsr j < 119) ∧ 119 ≤ u.reads
  fits : u.reads ≤ limit
  nativeA : ServicePlatformRun.Native .a (ServicePlatformRun.payload w.start.1 .a) 42
  nativeB : ServicePlatformRun.Native .b (ServicePlatformRun.payload w.start.1 .b) 255
  status : 2 * u.x.r 0 + 1 = 33
  polls : ServicePlatformSerialReads.polls u.log = u.reads
  events : u.log.length = u.reads + 120
  traffic : ∀ m, ServiceDma.AgreeOutside ServicePlatform.reserved w.initial m →
    let d := ServiceDma.run (w.pre ++ requests w.last w.s) m
    ServiceDma.AgreeOutside ServicePlatform.reserved (ServicePlatformInitBytes.byte u.x) d.1 ∧ rs = d.2

private theorem price {n l i out}
    (s : ServicePlatformPaidSafety.Safe w.start.1 w.lsr w.s w.last 733 60 n 62 l i u out) :
    charged w.s.length n l i = 28529 + 3*u.reads ∧ 28886 ≤ charged w.s.length n l i := by
  rw [charged,s.length]
  have a := s.subtotal
  have b := s.lower
  change 449 + (733+49) + (30+28+28+28) + 162 + 164 + n + l + i = _ ∧
    _ ≤ 449 + (733+49) + (30+28+28+28) + 162 + 164 + n + l + i
  omega

/-- No handoff hypothesis, precomputed ledger or independently supplied
output. Extract all the guarantees from a single accepted execution. -/
theorem complete (ok : run w limit = some (u,rs)) : Complete w limit u rs := by
  obtain ⟨valid,j,n,l,i,out,found,ran,ans⟩ := ServicePlatformBootRun.split ok
  have h := valid.handoff
  obtain ⟨x,start⟩ := ServicePlatformInstallPrice.uniform h
  obtain ⟨safe,flow,_⟩ := ServicePlatformSwitchChain.safe h (start w.initial w.gf) ran
  obtain ⟨cost,le⟩ := plan_eq.mp found
  obtain ⟨rfl,_,_,_⟩ := ServicePlatformPaidSafety.fixed safe.budget cost
  obtain ⟨a,b,status,polls,events⟩ := ServicePlatformBootReply.reply h ran
  obtain ⟨eq,lower⟩ := price safe
  refine ⟨valid,?_,⟨x,n,l,i,out,start,found,ran,ans,safe,flow,eq,lower⟩,
    ServicePlatformBootPlan.first safe.budget,le,a,b,status,polls,events,?_⟩
  · obtain ⟨c,e,size⟩ := ServicePlatformInstallMode.count h valid.2
    obtain ⟨r,table⟩ := ServicePlatformInstallCertificate.table h
    exact ⟨c,r,e,size,table,by rw [e.controls.ip,ServicePlatformInstallBoot.ready h]⟩
  · intro m outside
    rw [ans]
    exact ServicePlatformBootTraffic.exterior valid.loaded safe outside

/-- Necessary and sufficient external inputs. The proof covers any initial
RAM, scratch registers, allowed exterior traffic and finite UART behavior. -/
theorem execute (w : World) (limit : Nat) :
    (∃ u rs, run w limit = some (u,rs) ∧ Complete w limit u rs) ↔
    w.file = staged ∧ ServiceModeSwitch.Ready w.mode ∧ w.s.length = 782 ∧ 119 ≤ hits w.lsr limit := by
  rw [← accepted]
  constructor
  · rintro ⟨u,rs,ok,_⟩
    exact Option.isSome_of_eq_some ok
  · intro h
    obtain ⟨⟨u,rs⟩,ok⟩ := Option.isSome_iff_exists.mp h
    exact ⟨u,rs,ok,complete ok⟩

#print axioms complete
#print axioms execute
end FormLang.Architecture.ServicePlatformBoot
