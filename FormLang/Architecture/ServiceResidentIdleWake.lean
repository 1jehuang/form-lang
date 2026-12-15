import FormLang.Architecture.ServiceResidentIdle
import FormLang.Architecture.ServicePilotTimerDeliver
import FormLang.Hardware.ServiceIrq

/-! Supervisor idle, separate from the CPL3 timer path. Intel SDM 325462
rev. 084 Vol. 2 (STI, HLT, CLI, IRETQ), Vol. 3A §6.14. Assume successful
long-mode execution on one CPU, valid kernel segments, no IST, permitted
stack/IDT accesses and OUT, no faults or asynchronous intervention except
the modeled IRQ0. In particular STI inhibits recognition through HLT, and
CLI executes after IRETQ without another interrupt in that gap. The stack
and job projection uses eight-byte slots, separate from `BootIDT.Table`.
Only IF is observed in RFLAGS. Programming and EOI are OUT requests, not a
proof of PIC response. Progress counts observation slots, not physical time. -/
namespace FormLang.Architecture.ServiceResidentIdle
open Sys.X86Trap (St cpl KCS upd frameMem term canonical)
open ServicePilotTimerDeliver (ifSet pick masterBase masterMask)
open Hardware.DeviceBoundary (Irq delivered_only_if)
open Hardware.ServiceIrq (Inputs Fair ticks)

/-- Controller at a checked CALL destination, no live A job. Room for the
alignment gap and five interrupt slots below the controller return address. -/
structure Mode (s : St) : Prop where
  pc : s.rip = 0x1005f9
  kernel : s.cs = KCS
  masked : ifSet s = false
  dead : s.mem (0x109000 / 8) = 0
  caller : s.mem s.rsp = 0x11e129 ∨ s.mem s.rsp = 0x11e484
  aligned : s.rsp % 2 = 1
  low : 0x117020 + 48 ≤ 8*s.rsp
  high : 8*s.rsp + 8 ≤ 0x11b020

/-- The companion to `Site.apply` for GPR and stack effects. The writer
shifts EAX, advances RDI and returns. Only the initial CALL adds a slot. -/
def gate (g : Site) (s : St) : St :=
  let t := match g.ret with | some pc => BootGate.push pc s | none => s
  let r := upd (upd (upd t.gpr 0 (g.handler / 65536)) 2 g.flags) 7 (g.slot+16)
  {t with rip := t.mem t.rsp, rsp := t.rsp+1, gpr := r}

/-- After STI and HLT the interrupt return PC is the following CLI. -/
def halted (s : St) : St := {s with rip := s.rip+2, rflags := 0x202}
def cli (s : St) : St := {s with rip := s.rip+1, rflags := 2}

/-- Project pending vector bits back to the eight master request lines.
As in `ServicePilotTimerDeliver` assume fully nested selection with no
blocking ISR or spurious requests. The programmed trace is independent of
initial AL, AH and DX (`ServicePilotPorts.trace`). -/
def choose (b : ByteArray) (d : Irq) : Option Nat := do
  guard d.enabled
  let program ← ServicePilotPorts.run (b.extract 0x10c9 0x1116).data.toList 0 0 0
  let base ← masterBase (program.drop 7)
  let mask ← masterMask (program.drop 7)
  pick base mask (fun i => d.pending (Fin.ofNat 256 (base+i)))

/-- Same-CPL hardware entry aligns the current stack down to 16 bytes.
Unlike `Sys.X86Trap.deliver` for user entry, it does not consult RSP0. -/
def frame (s : St) := 2*(s.rsp/2)-5

def deliver (pc : Nat) (s : St) : St :=
  {s with rip := pc, rsp := frame s, cs := KCS, rflags := 2, mem := frameMem s (frame s)}

def interrupt (b : ByteArray) (d : Irq) (s : St) : Option St :=
  if cpl s == 0 && ifSet s then
    (choose b d).bind fun v => (route b (asleep b) v false).map (fun pc => deliver pc s)
  else none

private def movAL (s : St) (v : UInt8) := upd s.gpr 0 (256*(s.gpr 0/256) + v.toNat)

/-- Decode the selected MOV AL / OUT imm8 / IRETQ, reading the return
frame from the same stack on which the interrupt saved it. -/
def handler (b : ByteArray) (s : St) : Option (ServicePilotPorts.Trace × St) := do
  guard (s.rip == 0x10063d)
  match (b.extract 0x163d 0x1643).data.toList with
  | [0xb0,value,0xe6,port,0x48,0xcf] =>
    let k ← term .iretq {s with gpr := movAL s value}
    return ([(port.toUInt16,value)],k)
  | _ => none

/-- As in `Sys.X86Trap.St`, RSP is separate and `gpr 4` is unused.
The three scratch registers are RAX, RDX and RDI. -/
structure Returned (s y : St) : Prop where
  pc : y.rip = s.mem s.rsp
  caller : y.rip = 0x11e129 ∨ y.rip = 0x11e484
  stack : y.rsp = s.rsp+1
  high : 8*y.rsp ≤ 0x11b020
  kernel : y.cs = KCS
  stackSegment : y.ss = s.ss
  tss : y.rsp0 = s.rsp0
  masked : ifSet y = false
  dead : y.mem (0x109000 / 8) = 0
  regs : ∀ r, r ≠ 0 → r ≠ 2 → r ≠ 7 → y.gpr r = s.gpr r
  outside : ∀ j, j < s.rsp-6 ∨ s.rsp ≤ j → y.mem j = s.mem j

structure Wake (b : ByteArray) (d : Irq) (s : St) : Prop where
  start : Mode s
  gates : Swap b
  vector : choose b d = some 32
  path : ∃ a i k y : St,
    gate (site b 0) s = a ∧ a.rip = 0x10060d ∧ ifSet a = false ∧
    interrupt b d (halted a) = some i ∧ i.rip = 0x10063d ∧ ifSet i = false ∧
    i.rsp = s.rsp-6 ∧ 0x117020 ≤ 8*i.rsp ∧
    handler b i = some ([(0x20,0x20)],k) ∧ k.rip = 0x10060f ∧
    k.rsp = s.rsp ∧ k.cs = KCS ∧ ifSet k = true ∧
    (cli k).rip = 0x100610 ∧ ifSet (cli k) = false ∧
    gate (site b 23) (cli k) = y ∧ Returned s y

variable {b : ByteArray} {s : St} {d : Irq}

private theorem selected (ports : ServicePilotPorts.check b) (en : d.enabled)
    (pending : d.pending 32) : choose b d = some 32 := by
  unfold choose
  rw [en,ServicePilotPorts.trace ports]
  change pick 32 0xfe (fun i => d.pending (Fin.ofNat 256 (32+i))) = some 32
  exact ServicePilotTimerDeliver.pick_irq0 _ pending

private theorem irq (g : Swap b) (v : choose b d = some 32) (kernel : s.cs = KCS) :
    interrupt b d (halted s) = some (deliver 0x10063d (halted s)) := by
  have ready : (cpl (halted s) == 0 && ifSet (halted s)) = true := by
    simp [halted,cpl,kernel,KCS,ifSet]
  rw [interrupt,ite_eq_left ready,v,Option.bind_some,g.idleTimer,Option.map_some]

private def afterTick (s : St) : St :=
  {s with gpr := movAL s 0x20, mem := frameMem s (frame s)}

private theorem eoi (l : Linked b) (pc : canonical s.rip) :
    handler b (deliver 0x10063d s) = some ([(0x20,0x20)],afterTick s) := by
  unfold handler
  rw [l.tick]
  change (term .iretq {deliver 0x10063d s with gpr := movAL s 0x20}).bind
    (fun k => some ([(0x20,0x20)],k)) = _
  simp [term,deliver,cpl,KCS,frameMem,pc,afterTick]

private theorem preserved (m : Mode s) :
    let a := gate ⟨0x102200,0x10063d,0x8e00,0x100125,some 0x10060d⟩ s
    let k := afterTick (halted a)
    Returned s (gate ⟨0x102200,0x100223,0x8e00,0x100125,none⟩ (cli k)) := by
  intro a k
  have low := m.low
  have align := m.aligned
  have rsp : a.rsp = s.rsp := by change s.rsp - 1 + 1 = _; omega
  have keep (j : Nat) (out : j < s.rsp-6 ∨ s.rsp ≤ j) : k.mem j = s.mem j := by
    have loc : frame (halted a) = s.rsp-6 := by unfold frame; change 2*(a.rsp/2)-5 = _; omega
    change frameMem (halted a) (frame (halted a)) j = _
    rw [loc]
    have ne (i : Nat) (hi : i < 5) : j ≠ s.rsp-6+i := by omega
    simp only [frameMem,ite_eq_right (show j ≠ s.rsp-6 by omega),ite_eq_right (ne 1 (by decide)),
      ite_eq_right (ne 2 (by decide)),ite_eq_right (ne 3 (by decide)),ite_eq_right (ne 4 (by decide))]
    exact ite_eq_right (show j ≠ s.rsp-1 by omega)
  have pc : k.mem a.rsp = s.mem s.rsp := by rw [rsp,keep _ (.inr (Nat.le_refl _))]
  refine ⟨pc,?_,congrArg (· + 1) rsp,?_,m.kernel,rfl,rfl,?_,(keep _ (by omega)).trans m.dead,?_,keep⟩
  · change k.mem a.rsp = _ ∨ k.mem a.rsp = _
    rw [pc]; exact m.caller
  · change 8*(a.rsp+1) ≤ _
    have := m.high
    omega
  · simp [ifSet,gate,cli]
  · intro r ax dx di
    simp [gate,cli,k,afterTick,halted,a,BootGate.push,movAL,upd,ax,dx,di]

/-- One accepted interrupt under the single-CPU idle contract. The CLI
precedes the restoring write. RET uses the caller's original slot. -/
theorem wake (ok : check b) (idt : ServicePilotIDT.check b) (ports : ServicePilotPorts.check b)
    (m : Mode s) (en : d.enabled) (pending : d.pending 32) : Wake b d s := by
  have g := swap ok idt
  have v := selected ports en pending
  refine ⟨m,g,v,?_⟩
  rw [g.links.arm,g.links.disarm]
  let a := gate ⟨0x102200,0x10063d,0x8e00,0x100125,some 0x10060d⟩ s
  have low := m.low
  have align := m.aligned
  have rsp : a.rsp = s.rsp := by change s.rsp - 1 + 1 = _; omega
  have loc : frame (halted a) = s.rsp-6 := by change 2*(a.rsp/2)-5 = _; omega
  have pc : a.rip = 0x10060d := by simp [a,gate,BootGate.push,upd]
  have next : (halted a).rip = 0x10060f := congrArg (· + 2) pc
  have valid : canonical (halted a).rip := by rw [next]; decide
  refine ⟨a,_,_,_,rfl,pc,m.masked,irq g v (s := a) m.kernel,rfl,?_,loc,?_,
    eoi g.links valid,next,rsp,m.kernel,?_,congrArg (· + 1) next,?_,rfl,preserved m⟩
  · simp [ifSet,deliver]
  · change 0x117020 ≤ 8*frame (halted a)
    omega
  · simp [ifSet,afterTick,halted]
  · simp [ifSet,cli]

/-- Only observations through the first delivery model this HLT. The
infinite trace is a supply of opportunities, not an infinite stay in CPL0. -/
def TimerOnly (t : Hardware.ServiceIrq.Trace) := ∀ n v, t.event n = some v → v = 32

/-- Under the pending, retention and no-bypass premises, the first delivery
is an IRQ0 and occurs in fewer than `P+D` preceding observations. Clearing
the pending latch is a `Delivery` effect, not an assumed response to OUT. -/
theorem progress (ok : check b) (idt : ServicePilotIDT.check b) (ports : ServicePilotPorts.check b)
    (m : Mode s) {t : Hardware.ServiceIrq.Trace} {P D : Nat} (inputs : Inputs t 32 P) (fair : Fair t 32 D)
    (only : TimerOnly t) :
    ∃ n, n < P+D ∧ (∀ j, j < n → t.event j = none) ∧ t.event n = some 32 ∧
      (t.post n).pending 32 = false ∧ Wake b (t.pre n) s := by
  obtain ⟨n,lt,zero,hit⟩ := Hardware.ServiceIrq.bound inputs fair 0
  have step := inputs.step n
  rw [hit] at step
  obtain ⟨enabled,raised,cleared⟩ := delivered_only_if step
  refine ⟨n,by simpa using lt,?_,hit,cleared,wake ok idt ports m enabled raised⟩
  intro j hj
  cases ev : t.event j with
  | none => rfl
  | some v =>
    have eq := only j v ev
    subst v
    have early : ticks t 32 (j+1) ≤ ticks t 32 n := Hardware.ServiceIrq.ticks_mono hj
    rw [ticks,ite_eq_left ev,zero] at early
    omega

/-- `ServicePilotIDT.invoke` with the actual post-idle descriptor table
substituted for its startup lookup. No new IDT installation is required. -/
def invoke (b : ByteArray) (v : Nat) (sw : Bool) (x : Backend.X64.XSt) (u : St)
    (gf : Nat → Nat) : Option Backend.X64.XSt := do
  let pc ← route b (restored b) v sw
  let hw := Sys.X86Trap.deliver pc gf (BootGate.prior x false u)
  let (vec,next) ← BootGate.decode (b.extract 0x1223 0x123a) hw.rip
  guard (next == 0x100239)
  return BootGate.project x {BootGate.push vec (BootGate.push 0 hw) with rip := next}

/-- For a later guest with the expected TSS stack, enabled IF and IRQ0
raised, enter the decoded user timer stub and reach the common CLD. The
controller's transition back to CPL3 and intervening IDT stability remain
premises. Software INT 32 still cannot enter the stub. -/
theorem reentry (w : Wake b d s) (idt : ServicePilotIDT.check b)
    (irr : Nat → Bool) (raised : irr 0) (x : Backend.X64.XSt) (u : St)
    (cs : u.cs = 0x23) (ie : ifSet u) (top : 8*u.rsp0 = 0x10d000) (gf : Nat → Nat) :
    (ServicePilotTimerDeliver.acknowledged irr u).bind (fun v => invoke b v false x u gf) =
      some (BootInterrupt.install x false (BootGate.trap .timer u gf)) ∧
    invoke b 32 true x u gf = none := by
  have original (v : Nat) (sw : Bool) : invoke b v sw x u gf = ServicePilotIDT.invoke b v sw x u gf := by
    unfold invoke ServicePilotIDT.invoke
    rw [w.gates.original]
  have user : cpl u = 3 := by simp [cpl,cs]
  rw [ServicePilotTimerDeliver.ack_irq0 irr raised u user ie,Option.bind_some,original,original]
  exact ⟨ServicePilotIDT.normalized idt .timer x u cs top gf,ServicePilotIDT.deny_timer_int idt x u gf⟩

/-- A non-immediate example: one eligible bypass at slot 0, then delivery
at slot 1. The caller is the inlined poll loop in `resident_main`. -/
theorem witness (ok : check b) (idt : ServicePilotIDT.check b) (ports : ServicePilotPorts.check b) :
    ∃ (s : St) (t : Hardware.ServiceIrq.Trace), Mode s ∧ Inputs t 32 1 ∧ Fair t 32 1 ∧ TimerOnly t ∧
      t.event 0 = none ∧ t.event 1 = some 32 ∧ Wake b (t.pre 1) s := by
  -- Controller CALL, its local frame, then the CALL to resident_idle.
  let sp := (0x11b020 - 8 - 0x88 - 8) / 8
  let s : St := ⟨fun _ => 0,sp,0x1005f9,2,KCS,0x10,0,0,upd (fun _ => 0) sp 0x11e484,0,0,0⟩
  have m : Mode s := by
    refine ⟨rfl,rfl,?_,?_,.inr ?_,?_,?_,?_⟩ <;> decide +revert
  let pre : Irq := ⟨true,fun i => i == 32⟩
  let post : Irq := {pre with pending := fun i => if i = 32 then false else pre.pending i}
  let t : Hardware.ServiceIrq.Trace := ⟨fun _ => pre,fun n => if n = 0 then pre else post,
    fun n => if n = 0 then none else some 32⟩
  have inputs : Inputs t 32 1 := by
    refine ⟨?_,fun n => ⟨n,Nat.le_refl _,Nat.lt_succ_self _,rfl⟩,fun _ _ => rfl,fun _ _ => rfl⟩
    intro n
    cases n with
    | zero => exact .wait pre
    | succ n => exact .take pre 32 rfl rfl
  have fair : Fair t 32 1 := fun _ bypass => (bypass 1 (Nat.le_refl _)).2.2 rfl
  have only : TimerOnly t := by
    intro n v h
    cases n with
    | zero => change none = some v at h; cases h
    | succ n => exact (Option.some.inj h).symm
  obtain ⟨n,lt,_,hit,_,path⟩ := progress ok idt ports m inputs fair only
  have nz : n ≠ 0 := by
    intro h
    subst n
    change none = some (32 : Fin 256) at hit
    cases hit
  have one : n = 1 := by omega
  rw [one] at path
  exact ⟨s,t,m,inputs,fair,only,rfl,rfl,path⟩

#print axioms wake
#print axioms progress
#print axioms reentry
#print axioms witness

end FormLang.Architecture.ServiceResidentIdle
