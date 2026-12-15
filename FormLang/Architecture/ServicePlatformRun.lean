import FormLang.Architecture.ServicePlatformCode
import FormLang.Architecture.ServicePlatformFetch
import FormLang.Architecture.ServicePlatformSetup
import FormLang.Architecture.ServicePlatformStepLaunch
import FormLang.Architecture.ServiceTickWindow

/-! Tie the staged kernel's input and scheduler ledgers to physical bytes.
The paired voluntary run and arbitrary interrupt histories are separate
projections, not a claim of uninterrupted execution on a particular host. -/
namespace FormLang.Architecture.ServicePlatformRun
open Backend.X64 Backend.X64ShippedAccept Backend.X64StagedRun Backend.X64StagedPolicy
open ServicePlatform BootByteWalk Hardware Sys.KBootPages

variable {initial ram : Bytes}

/-- Allowed words in the second PT_LOAD: all 512 slots of each of its 22 pages. -/
private theorem physical (h : Handoff initial ram) (f j : Nat)
    (lo : 257 ≤ f) (hi : f < 279) (slot : j < 512) :
    word ram (f*4096 + 8*j) = entry staged f j := by
  have eq := ServiceLoader.cold staged_receipt ram (f*4096 + 8*j) (by omega) (by omega)
  rw [reload h] at eq
  refine eq.trans ?_
  change le staged (8192+(f*4096+8*j-257*4096)) 8 = _
  unfold entry
  exact congrArg (fun a => le staged a 8) (by omega)

/-- Read only the request payload. The owner and epoch follow the same
staging convention as ServiceCertificate.job, not device authentication. -/
def payload (ram : Bytes) (t : Tenant) : Sys.KService.Request :=
  let w := fun j => word ram (Placement.dataPA t + 8*j)
  { owner := slot t, epoch := 0, input := UInt8.ofNat (w 0),
    code := (List.range (w 1)).map fun j => UInt8.ofNat (w (3+j)) }

theorem request (h : Handoff initial ram) (t : Tenant) :
    payload ram t = ServiceCertificate.job staged t := by
  have atWord (j) (hj : j < 512) :
      word ram (Placement.dataPA t + 8*j) = ServiceCertificate.word staged t j :=
    physical h (root t + 4) j (by cases t <;> decide) (by cases t <;> decide) hj
  have count : ServiceCertificate.word staged t 1 = 1 := by
    have n : (ServiceCertificate.job staged t).code.length = 1 := by
      cases t; exact lengths.1; exact lengths.2
    simpa only [ServiceCertificate.job,List.length_map,List.length_range] using n
  simp only [payload,ServiceCertificate.job,atWord 0 (by decide),atWord 1 (by decide),count]
  simp only [show List.range 1 = [0] by rfl,List.map_cons,List.map_nil,atWord (3+0) (by decide)]

def budget (ram : Bytes) (i : Bool) := word ram (BootPair.token i + 40)

theorem three (h : Handoff initial ram) (i : Bool) : budget ram i = 3 := by
  have e := physical h (root (Sys.KBootQuota.job i)+6) 5 (by cases i <;> decide)
    (by cases i <;> decide) (by decide)
  rw [show (root (Sys.KBootQuota.job i)+6)*4096 = BootPair.token i by cases i <;> rfl] at e
  exact e.trans (staged_ticks i)

/-- Any dispatch trace with the two loaded budget words. All delivered
vector-32 interrupts have to be represented by distinct ordered timer calls
while unfinished. Arbitrary extra calls are permitted. The deadline counts
observations, not CPU cycles, retired instructions, or wall time. -/
theorem timer (h : Handoff initial ram) {len P D : Nat} {run : BootNativeExecution.History len}
    (tr : BootIRQBudget.Trace run) (start : ∀ i, tr.remaining 0 i = budget ram i)
    {signal : ServiceIrq.Trace} (pending : ServiceIrq.Inputs signal 32 P)
    (fair : ServiceIrq.Fair signal 32 D)
    (service : ¬ run.Finished → Nonempty (ServiceTickWindow.Accounting signal tr (6*(P+D)))) :
    run.Finished ∧ (ServiceKernel.scheduling (budget ram)).init (ServiceKernel.ledger tr 0) ∧
    ∀ k, k < len →
      let spec := ServiceKernel.scheduling (budget ram)
      let a : ServiceKernel.Interrupt Bool := ⟨run.caller k,tr.timer k,run.keep k⟩
      spec.enabled (ServiceKernel.ledger tr k) a ∧
      spec.next (ServiceKernel.ledger tr k) a (ServiceKernel.ledger tr (k+1)) (run.cost k) ∧
      spec.safe (ServiceKernel.ledger tr (k+1)) := by
  have six : tr.remaining 0 false + tr.remaining 0 true ≤ 6 := by
    rw [start,start,three h,three h]; decide
  rw [← funext start]
  refine ⟨ServiceTickWindow.six_tick_retirement pending fair six service,
    ServiceKernel.interrupt_start tr,fun k hk => ?_⟩
  obtain ⟨safe,en,step,_⟩ := ServiceKernel.interrupt_step tr k hk
  exact ⟨en,step,(ServiceKernel.scheduling (tr.remaining 0)).preserve _ _ _ _ safe en step⟩

/-- Staged logical Form memory, distinct from the physical x86 word map.
Every native run returns the expected value, accounts, erases its logical
buffer, preserves the other lane's row and meets the instruction contract. -/
def Native (t : Tenant) (q : Sys.KService.Request) (v : UInt8) : Prop :=
  let i := ServiceKernel.lane t
  let j : ServiceKernel.Job 2 := ⟨i,q,1000000,1⟩
  let m := ServiceKernel.stage (by decide) i q
  Nonempty (ServiceKernel.Execution (by decide) j m) ∧
    ∀ e : ServiceKernel.Execution (by decide) j m,
      ServiceKernel.Retired e ∧ Sys.KInvoke.receipt e.result = .result v

theorem native (h : Handoff initial ram) (t : Tenant) {v : UInt8}
    (answer : ServiceCertificate.answer staged t = some v) : Native t (payload ram t) v := by
  rw [request h]
  obtain ⟨_,existsRun,every⟩ := (ServiceKernel.admitted admission).2 t
  refine ⟨existsRun,fun e => ?_⟩
  obtain ⟨done,reply⟩ := every e
  rw [answer] at reply
  exact ⟨done,reply⟩

/-- Even off the success path, no other observation releases a reply under
the model's exact wire policy. This is not an authentication mechanism. -/
theorem release {status uart a d} :
    ServiceCertificate.released staged status uart = some (a,d) ↔
      status = 33 ∧ uart = wire ∧ a = some 42 ∧ d = some 255 := by
  have cert := (ServicePolicy.admission_iff.mp (ServiceCapstone.accepted admission).1).1
  rw [ServiceCertificate.release_iff cert]
  change (status = 33 ∧ uart = Receipt.transcript a d ∧
    a = ServiceCertificate.answer staged .a ∧ d = ServiceCertificate.answer staged .b) ↔ _
  rw [staged_answers.1,staged_answers.2]
  constructor <;> rintro ⟨rfl,rfl,rfl,rfl⟩ <;> exact ⟨rfl,rfl,rfl,rfl⟩

theorem response (h : Handoff initial ram) {status uart a d}
    (ok : ServiceCertificate.released staged status uart = some (a,d)) :
    ∃ x y, a = some x ∧ d = some y ∧ Native .a (payload ram .a) x ∧ Native .b (payload ram .b) y := by
  obtain ⟨_,_,rfl,rfl⟩ := release.mp ok
  exact ⟨42,255,rfl,rfl,native h .a staged_answers.1,native h .b staged_answers.2⟩

variable {B : Nat} {lsr : Nat → Nat}

/-- A single post-traffic RAM for all projections. `trace` includes both
restores, yields, guest paths, reset effects, UART output and selected costs.
For each choice of uninstalled bytes, setup and entries use the same RAM
snapshot. The setup/cache and gate projections are not continuous execution of all
instructions from `entryPoint`, and Form logical memory is not byte RAM. -/
structure Result (ram : Bytes) (s : ServiceModeSwitch.Input) (scratch : Sys.X86Trap.St)
    (gf : Nat → Nat) (retire : BootInterrupt.Hook) (p : ServiceRun.Pair staged B lsr)
    (start : XSt := ServiceLoader.state staged ram) : Prop where
  entryPoint : ∃ t, Entry ram s t
  setup : ∀ {t}, Entry ram s t → ∀ pad,
    ServicePlatformSetup.Setup t (ServicePlatformSnapshot.image ram pad)
  issued : ServicePlatformCall.Issued ram
  fetch : ServicePlatformFetch.Coverage ram
  entries : ∀ pad, ServiceLoaderTrace.Entries p ram scratch gf retire
    (ServicePlatformSnapshot.image ram pad) start
  memory : (ServiceLoader.state staged ram).m.mem = word ram
  code : ∀ a, ServicePlatformCode.Bound ram a
  credits : ∀ i, budget ram i = 3
  tables : BootCacheWalk.ByteRealizes staged (word ram)
  trace : ServiceLoaderTrace.Result p ram scratch gf retire start
  left : Native .a (payload ram .a) 42
  right : Native .b (payload ram .b) 255

/-- For every completed voluntary pair linked to the handoff and using the
same flag transform as the entry gates. No choice of guest cost or output
is supplied. `execute` below separately shows that such a pair exists. -/
theorem every (h : Handoff initial ram) {s : ServiceModeSwitch.Input}
    (ready : ServiceModeSwitch.Ready s) {scratch : Sys.X86Trap.St} {gf : Nat → Nat}
    {retire : BootInterrupt.Hook} {p : ServiceRun.Pair staged B lsr}
    (uart : BootSerialReturn.Within B lsr)
    {start : XSt} (entries : ServiceLoaderTrace.Entries p ram scratch gf retire staged start)
    (flags : p.a.guest.gf = gf ∧ p.d.guest.gf = gf) : Result ram s scratch gf retire p start := by
  refine ⟨enter h ready, fun {_} e => ServicePlatformSetup.setup h e.controls,
    ServicePlatformCall.issued h, ServicePlatformFetch.coverage h,
    ServicePlatformSetup.entries h entries, ?_,
    ServicePlatformCode.linked h,three h,ServicePlatform.tables h,
    ServiceLoaderTrace.staged_result uart entries flags,
    native h .a staged_answers.1,native h .b staged_answers.2⟩
  change word (ServiceLoader.load staged ram) = word ram
  rw [reload h]

open ServicePlatformInitReset (ledger)
open ServiceLoaderTrace (QuotaKey)

/-- Keep precisely the caller's reservation and account cells. The two
initial yield gates may change other memory, including their stacks. -/
private theorem transfer {x y : XSt} (same : ∀ a, QuotaKey a → y.m.mem a = x.m.mem a)
    (fits : Quota.Low.Fits (ledger x)) (live : ∀ i, Sys.KBootQuota.Held (ledger x) i 1 false) :
    Quota.Low.Fits (ledger y) ∧ ∀ i, Sys.KBootQuota.Held (ledger y) i 1 false := by
  have account (j) (hj : Quota.Low.Account j) : ledger y j = ledger x j := by
    apply same
    rcases hj with rfl|h
    · exact .inr (.inr (.inl rfl))
    · exact .inr (.inr (.inr (by omega)))
  constructor
  · intro j hj
    rw [account j hj]
    exact fits j hj
  · intro i
    apply (live i).move
    constructor
    · exact same (8*Sys.KBootQuota.saved i) (by cases i <;> unfold QuotaKey <;> decide)
    · intro j hj
      apply account
      right
      cases i <;> simp only [show Sys.KBootQuota.addr false = 0xc0040 from rfl,
        show Sys.KBootQuota.addr true = 0xc0047 from rfl] <;> omega

/-- One launch output, both yields and the actual ledger at entry to guest A.
Retirement uses the existing quota ABI projection, not a continuous CPU
trace. Its logical input is no longer an independently initialized ledger. -/
structure Started (ram : Bytes) (s : ServiceModeSwitch.Input) (scratch : Sys.X86Trap.St)
    (gf : Nat → Nat) (retire : BootInterrupt.Hook) (p : ServiceRun.Pair staged B lsr)
    (start : XSt) (k : Nat) : Prop extends Result ram s scratch gf retire p start where
  launch : ∀ pad r, ServicePlatformLaunch.Run ram (ServicePlatformSnapshot.image ram pad) r start k
  active : ∀ i, Sys.KBootQuota.Held (ledger p.a.guest.x) i 1 false
  closed : ∀ r, ServiceAccounts.Closed p r (ledger p.a.guest.x)
  cost : p.counted + 44 + k ≤ 23848 + 2*BootSerialReturn.rowBound B

/-- The launch that supplies the guest pair also supplies the pending
instruction and its byte reads at every reset and quota prefix. -/
theorem Started.instructions {s scratch gf retire} {p : ServiceRun.Pair staged B lsr} {start k}
    (run : Started ram s scratch gf retire p start k) (h : Handoff initial ram)
    (pad : Bytes) (r : Sys.KAdmission.Mem) :
    ServicePlatformInitPrefix.Coverage ram (ServicePlatformSnapshot.image ram pad) r start k :=
  ServicePlatformInitPrefix.coverage h (run.launch pad r)

/-- Count the entire startup instruction path on the same state that supplies
both yields. The 44 in p.counted + 44 counts the two yield dispatches, not
the 44 startup wrapper instructions already included in k + 49. -/
theorem Started.connected {s scratch gf retire} {p : ServiceRun.Pair staged B lsr} {start k}
    (run : Started ram s scratch gf retire p start k) (h : Handoff initial ram) :
    ServicePlatformStepLaunch.Connected ram start (k+49) ∧
      p.counted + 44 + (k+49) ≤ 23897 + 2*BootSerialReturn.rowBound B := by
  refine ⟨ServicePlatformStepLaunch.connected h (run.launch ram gf),?_⟩
  have bound := run.cost
  omega

theorem started {s : ServiceModeSwitch.Input} {scratch : Sys.X86Trap.St} {gf : Nat → Nat}
    {retire : BootInterrupt.Hook} {p : ServiceRun.Pair staged B lsr} {start : XSt} {k : Nat}
    (launch : ∀ pad r, ServicePlatformLaunch.Run ram (ServicePlatformSnapshot.image ram pad) r start k)
    (res : Result ram s scratch gf retire p start) : Started ram s scratch gf retire p start k := by
  have l := launch ram gf
  obtain ⟨fits,active⟩ := transfer (x := start) (y := p.a.guest.x)
    res.trace.entries.quota l.fits l.held
  refine ⟨res,launch,active,fun r => ServiceAccounts.close admission p r ?_ fits,?_⟩
  · intro i
    have len : (ServiceCertificate.job staged (Sys.KBootQuota.job i)).code.length = 1 := by
      cases i; exact lengths.1; exact lengths.2
    rw [len]; exact active i
  · have old := res.trace.cost
    have boot := l.bound
    omega

/-- Arbitrary incoming memory, checked DMA schedules, allowed entry state,
scratch state, gate flag transform, retirement hook and bounded UART stalls.
The same returned supervisor feeds all four restores through the traced
predecessor states, for every padding and quota scratch assignment. -/
theorem execute (h : Handoff initial ram) {s : ServiceModeSwitch.Input}
    (ready : ServiceModeSwitch.Ready s) (scratch : Sys.X86Trap.St) (gf : Nat → Nat)
    (retire : BootInterrupt.Hook) (uart : BootSerialReturn.Within B lsr) :
    ∃ (p : ServiceRun.Pair staged B lsr) (start : XSt) (k : Nat), Started ram s scratch gf retire p start k := by
  obtain ⟨start,k,launch⟩ := ServicePlatformLaunch.uniform h
  have l := launch ram gf
  obtain ⟨p,trace⟩ := ServiceLoaderTrace.staged_from l.ready l.retained scratch gf retire uart
  exact ⟨p,start,k,started launch (every h ready uart trace.entries trace.flags)⟩

private theorem idle (m : Bytes) : ServiceDma.Traffic reserved m m := ⟨[],rfl⟩

/-- Nonvacuity with a legal projected entry, no DMA, an always-ready UART
and the silent hook. The bound is only for the counted instruction slices. -/
theorem witness (initial : Bytes) (scratch : Sys.X86Trap.St) (gf : Nat → Nat) :
    ∃ (p : ServiceRun.Pair staged 1 (fun _ => 0x20)) (start : XSt) (k : Nat),
      Started (ServiceLoader.load staged initial) ServiceModeSwitch.exampleInput scratch gf
        ServiceResume.silent p start k ∧ p.counted + 44 + k ≤ 25684 := by
  have empty : Handoff initial (ServiceLoader.load staged initial) := idle _
  obtain ⟨p,start,k,r⟩ := execute empty ServiceModeSwitch.witness scratch gf ServiceResume.silent
    BootSerialReturn.within_ready
  exact ⟨p,start,k,r,r.cost⟩

/-- The no-DMA witness also executes the walked startup, without a second
launch or independent choice of guest states. -/
theorem connected_witness (initial : Bytes) (scratch : Sys.X86Trap.St) (gf : Nat → Nat) :
    let ram := ServiceLoader.load staged initial
    ∃ (p : ServiceRun.Pair staged 1 (fun _ => 0x20)) (start : XSt) (k : Nat),
      Started ram ServiceModeSwitch.exampleInput scratch gf ServiceResume.silent p start k ∧
      ServicePlatformStepLaunch.Connected ram start (k+49) ∧
      p.counted + 44 + (k+49) ≤ 25733 := by
  have empty : Handoff initial (ServiceLoader.load staged initial) := idle _
  obtain ⟨p,start,k,r,_⟩ := witness initial scratch gf
  exact ⟨p,start,k,r,r.connected empty⟩

#print axioms Started.connected
#print axioms connected_witness
#print axioms Started.instructions
#print axioms started
#print axioms every
#print axioms execute
#print axioms witness

end FormLang.Architecture.ServicePlatformRun
