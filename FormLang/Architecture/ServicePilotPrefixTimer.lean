import FormLang.Architecture.ServicePilotOneLoad
import FormLang.Architecture.ServicePilotAcceptStep

/-! IRQ0 at any live Invoke boundary of the normal pilot, from just after CALL
through just before RET. The uninterrupted execution identifies the prefix.
Taking a first interrupt is an alternative at that boundary. The handler
selects dispatch with two ticks left. This does not assert that dispatch
executes, the guest resumes, or the interrupted call finishes.

`XSt` has CF/ZF/DF, not a full RFLAGS register. `snapshot` projects those
bits and retains the restored IF/IOPL values here. We check this agreement,
not a refinement of all hardware flag effects. As in `ServicePilotExitBridge`
the TSS readback and supervisor fills are projections. Assume stable tables,
successful gate installation and delivery, valid kernel segments and no IST.
`ofPic` is the unshadowed boundary of `ServicePilotAcceptStep` (Intel SDM
325462 Vol. 3A §6.8, §6.9). The raised IRQ, PIC behavior, absence of competing
events, and actual asynchronous recognition and physical delivery remain
external. There is no PIT timing, interleaving, or physical EOI guarantee. -/
namespace FormLang.Architecture.ServicePilotPrefixTimer
open Backend.X64 Sys.KService
open Sys.X86Trap (St)
open BootByteWalk (Bytes)
open BootCacheWalk (Ready)
open BootPair (token)
open BootInterrupt (valid install save Saved)
open ServicePilotWitnessElf (pilot)
open ServicePilotLoadedRun (load)
open ServicePilotNormal (Execution guest)
open ServicePilotOneLoad (Decoded Fetch)
open ServicePilotCallWarm renaming post → afterCall
open ServicePilotRetirement (snapshot flags pilot_checks)
open ServicePilotDeliveredAD (OffTables primeAD_off root_off peer_off)
open ServicePilotFetchResidue (primeAD)
open ServicePilotContextB (sup)
open ServicePilotTimerDeliver (ifSet acknowledged)
open ServicePilotAcceptStep (Inv iopl ofPic take step)

/-! The Invoke prologue pushes six registers, the epilogue pops six.
Check the stack effect on both outgoing edges of each instruction once,
then use induction for arbitrarily many loop iterations. -/
private def rspAt (p : Int) : Nat :=
  0x204ff8 - 8 * min 6 (min p.toNat (Guest.Low.Wrapper.exitPC - p).toNat)

private theorem rsp_bounds (p : Int) :
    0x204fc8 ≤ rspAt p ∧ rspAt p ≤ 0x204ff8 ∧ 8 * (rspAt p / 8) = rspAt p := by
  unfold rspAt
  generalize min p.toNat _ = n
  omega

private def allowed : XInstr → Bool
  | .movI d _ | .lea d .. | .leaS d .. | .ld d _ | .movR d _ | .zero d
  | .subR d _ | .cmovb d _ | .pop d => RSP != d
  | .st .. | .stn .. | .ldz .. => false
  | _ => true

private def effect : XInstr → Nat → Nat
  | .push _, sp => sp - 8
  | .pop _, sp | .ret, sp => sp + 8
  | _, sp => sp

private def edges (p : Int) : XInstr → Bool
  | .jz d => rspAt p == rspAt (p+1) && rspAt p == rspAt (p+d)
  | .jmp d => rspAt p == rspAt (p+d)
  | .ret => true
  | i => effect i (rspAt p) == rspAt (p+1)

private theorem layout : Invoke.program.zipIdx.all (fun z => allowed z.1 && edges z.2 z.1) := by
  decide +kernel

private theorem site {p i} (f : fetchX Invoke.program p = some i) : allowed i ∧ edges p i := by
  unfold fetchX at f
  split at f <;> try contradiction
  rename_i hp
  have m : (i, p.toNat) ∈ Invoke.program.zipIdx :=
    List.mem_of_getElem? (i := p.toNat) (by simp [List.getElem?_zipIdx, f])
  simpa only [Int.toNat_of_nonneg hp, Bool.and_eq_true] using List.all_eq_true.mp layout _ m

private theorem rsp_effect {x : XSt} {i : XInstr} (ok : allowed i) :
    (exec1 i x).r RSP = effect i (x.r RSP) := by
  cases i <;> simp only [allowed, bne_iff_ne, Bool.false_eq_true] at ok <;> try contradiction
  case cmovb => simp only [exec1, effect]; split <;> simp [ok]
  case ld =>
    simp only [exec1, effect, x86, XSt.r, X86.step]
    split <;> simp [X86.upd, ok]
  case push =>
    simp only [exec1, effect, x86, XSt.r, XSt.set, X86.step]
    split <;> simp [X86.upd]
  all_goals simp [exec1, effect, x86_mov, x86_add, XSt.set, XSt.r, X86.upd, ok]

private theorem advance {p j : Int} {i : XInstr} {x : XSt} (ok : edges p i)
    (a : next i p x = some j) : effect i (rspAt p) = rspAt j := by
  cases i <;> simp only [next, Option.some.injEq] at a <;> try contradiction
  all_goals subst j; simp only [edges, Bool.and_eq_true, beq_iff_eq] at ok
  case jz => split <;> first | exact ok.2 | exact ok.1
  all_goals exact ok

/-! A prefix must still have the actual job record. A/D writes stay off
these words, and the only explicit writes are tenant-private PUSH stores. -/
private structure Keeps (s t : X86.MSt) : Prop where
  cr3 : t.cr3 = s.cr3
  mem : ∀ a, 0x109000 ≤ a → OffTables a → t.mem a = s.mem a

private theorem Keeps.refl (s : X86.MSt) : Keeps s s := ⟨rfl, fun _ _ _ => rfl⟩

private theorem Keeps.trans {s t w : X86.MSt} (h : Keeps s t) (g : Keeps t w) : Keeps s w :=
  ⟨g.cr3.trans h.cr3, fun a lo off => (g.mem a lo off).trans (h.mem a lo off)⟩

variable {b : ByteArray} {x y z out : XSt} {q : Request} {n k pc : Nat}

private theorem load_keeps {s : X86.MSt} (h : Ready b .a s) (rd ra : Nat) :
    Keeps s (X86.step (.ld rd ra) s).1 := by
  refine ⟨ServicePilotTlbKeep.step_cr3 (i := .ld rd ra) trivial s, ?_⟩
  intro a _ off
  have m := (ServicePilotStackResidue.xlate_read_mem h (s.reg ra) a).resolve_right (off .a)
  simp only [X86.step]
  generalize X86.xlate s (s.reg ra) false = r at m ⊢
  rcases r with ⟨_ | p, tlb, c, mem⟩ <;> exact m

private theorem store_keeps {s : X86.MSt} (h : Ready b .a s) (rs : Nat)
    (low : s.reg RSP < X86.KBASE) : Keeps s (X86.step (.st RSP rs) s).1 := by
  refine ⟨ServicePilotTlbKeep.step_cr3 (i := .st RSP rs) trivial s, ?_⟩
  intro a lo off
  have m : (X86.xlate s (s.reg RSP) true).2.2.2 a = s.mem a := by
    unfold X86.xlate
    split
    · rfl
    split
    · rfl
    exact ServicePilotDeliveredAD.fillAD_off h.live h.psc _ _ off
  have outside : ∀ p, (X86.xlate s (s.reg RSP) true).1 = some p → a ≠ p := by
    intro p hit
    have := BootCacheData.write_private h low hit
    simp only [Sys.KBootPages.privateByte, Sys.KBootPages.root] at this
    omega
  simp only [X86.step]
  generalize X86.xlate s (s.reg RSP) true = r at m outside ⊢
  rcases r with ⟨_ | p, tlb, c, mem⟩
  · exact m
  · simp only [X86.upd, ite_eq_right (outside p rfl)]; exact m

private theorem step_keeps {i : XInstr} (ok : allowed i) (h : Ready b .a x.m)
    (sp : x.r RSP ≤ 0x204ff8) : Keeps x.m (exec1 i x).m := by
  cases i <;> try contradiction
  case cmovb => simp only [exec1]; split <;> exact ⟨rfl, fun _ _ _ => rfl⟩
  case ld rd ra => exact load_keeps h rd ra
  case pop r =>
    have keep := load_keeps h r RSP
    exact ⟨keep.cr3, keep.mem⟩
  case push r =>
    let t := x.set RSP (x.r RSP - 8)
    have ready : Ready b .a t.m := ServicePilotGprRestore.ready_withReg h _
    have low : t.m.reg RSP < X86.KBASE := by
      change t.r RSP < X86.KBASE
      simp only [t, set_r, ite_true]; unfold X86.KBASE; omega
    have keep := store_keeps ready r low
    exact ⟨keep.cr3, keep.mem⟩
  all_goals exact ⟨rfl, fun _ _ _ => rfl⟩

private theorem along {p j : Int} (h : Ready b .a x.m) (sp : x.r RSP = 0x204ff8)
    (pre : XSteps Invoke.program 0 x p y k) (rsp : y.r RSP = rspAt p)
    (path : XSteps Invoke.program p y j z n) : z.r RSP = rspAt j ∧ Keeps y.m z.m := by
  induction path generalizing k with
  | refl => exact ⟨rsp, .refl _⟩
  | @step p y i j _ _ _ f a _ ih =>
    obtain ⟨ok, edge⟩ := site f
    have ready := ServicePilotInvokeReady.ready_prefix h (by rw [sp]; decide) pre
    have keep := step_keeps ok ready (by rw [rsp]; exact (rsp_bounds p).2.1)
    have sp' : (exec1 i y).r RSP = rspAt j := by rw [rsp_effect ok, rsp, advance edge a]
    obtain ⟨last, rest⟩ := ih (pre.trans (.one f a)) sp'
    exact ⟨last, keep.trans rest⟩

variable {ram mem : Bytes} {scratch u : St} {gf : Nat → Nat}

/-- The same byte load and restored state used by normal retirement, but at
the *current* RIP, with the current user registers and flags. -/
abbrev view (mem : Bytes) (u : St) (y : XSt) (pc : Nat) := snapshot pilot mem u y pc

private theorem retained (f : u.rflags = 0x202) (y : XSt) :
    ifSet (view mem u y pc) = ifSet u ∧ iopl (view mem u y pc).rflags = iopl u.rflags := by
  change (flags y / 512 % 2 == 1) = (u.rflags / 512 % 2 == 1) ∧ iopl (flags y) = iopl u.rflags
  rw [f, flags]
  cases y.cf <;> cases y.zf <;> cases y.df <;> decide

private theorem restored (e : Execution pilot q x scratch mem gf u z out n) : Inv u := by
  have h := e.start.iret.2
  simp only [ServicePilotIretFields.iretOutcome, Nat.shiftRight_eq_div_pow, Prod.mk.injEq] at h
  exact ⟨h.1, beq_iff_eq.mpr h.2.1, h.2.2⟩

private theorem top (mem : Bytes) (u : St) (y : XSt) (pc : Nat) :
    8 * (view mem u y pc).rsp0 = 0x10d000 := by
  rw [view, snapshot, BootTSS.planned_readback]
  change 8 * ((token false + 16384) / 8) = 0x10d000
  decide

private theorem trace_off : OffTables 0x117000 := by
  intro t; cases t <;> simp [ServicePilotDenied.TableByte, Sys.KBootPages.root]

private theorem budget_off : OffTables (token false + 40) := by
  intro t; cases t <;> simp [ServicePilotDenied.TableByte, Sys.KBootPages.root, token]

private theorem user_off {r : ServicePilotFrame.Request} {a : Nat}
    (off : ¬ ServicePilotKeptMasked.Masked a) :
    (ServicePilotFrameMachine.user b x r u).m.mem a = (ServicePilotFrame.build x r).m.mem a :=
  ServicePilotIretReady.view_off off

/-- The restored request length bounds the copy. Neither staging the frame
nor projecting table words into the user machine changes the saved budget. -/
private theorem guest_budget (s : ServicePilotNormal.Started b q x scratch u) :
    (guest b x u).m.mem (token false + 40) = 3 := by
  have small : (ServicePilotEnter.request x).count ≤ 256 := by
    rw [← s.prepared.len, s.entry.len]
    exact s.entry.small
  have frame := ServicePilotRecordLink.build_frame (ServicePilotCallerFrame.before x)
    (ServicePilotEnter.request x) small (token false + 40) (by decide)
  refine Eq.trans ?_ (frame.trans s.saved.budget)
  exact user_off (by decide)

/-- A normal prefix starts with three ticks. Delivery, validation and frame
saving use the actual remaining credit, not a fresh budget on restart. -/
structure Prefix (mem : Bytes) (u : St) (y : XSt) (pc k : Nat) (credit : Nat := 3) : Prop where
  fetch : Fetch mem y
  ready : Ready pilot .a y.m
  cost : k + 3 ≤ 24398
  code : 0x200030 ≤ pc ∧ pc < 0x2001a2
  stack : 0x204fc8 ≤ y.r RSP ∧ y.r RSP ≤ 0x204ff8
  aligned : 8 * (view mem u y pc).rsp = y.r RSP
  selected : BootTSS.resumeAt pilot (token false) = some (BootTSS.planned pilot false)
  top : 8 * (view mem u y pc).rsp0 = 0x10d000
  cs : (view mem u y pc).cs = 0x23
  ss : (view mem u y pc).ss = 0x1b
  restored : Inv u
  retained : ifSet (view mem u y pc) = ifSet u ∧ iopl (view mem u y pc).rflags = iopl u.rflags
  root : y.m.mem (token false + 8) = y.m.cr3
  peer : y.m.mem (token false + 16) = token true
  expected : y.m.mem 0x117000 = 129
  budget : y.m.mem (token false + 40) = credit
  job : y.m.cr3 = Sys.KBootPages.jobCR3 pilot .a

/-- No supplied instruction list, stack bounds, saved control bits, or job
record. Both the byte fetch and the lifted path come from the same trace. -/
theorem every_prefix (e : Execution pilot q x scratch (load pilot ram) gf u z out n)
    (d : Decoded (load pilot ram) q (guest pilot x u) z n)
    (seg : ServicePilotLiveDecode.Trace 0x200030 (afterCall (guest pilot x u)) pc y k) :
    Prefix (load pilot ram) u y pc k := by
  obtain ⟨fetch, ready, _, cost⟩ := d.every_prefix seg
  obtain ⟨_, _, _, lo, pos, hi, _⟩ := (d.run.every_prefix seg).next
  have bytes := (ServicePilotLoadedText.trace_iff ram).mp (d.run.trace_iff.mp seg)
  obtain ⟨_, _, _, j, path, _, _⟩ := ServicePilotGuestDecode.every_prefix pilot_checks.code e.run bytes
  have w := e.run.warm
  obtain ⟨sp, keep⟩ := along w.ready w.rsp .refl w.rsp path
  obtain ⟨lower, upper, exactSp⟩ := rsp_bounds j
  have same (a : Nat) (ha : 0x109000 ≤ a) (off : OffTables a) :
      y.m.mem a = (guest pilot x u).m.mem a :=
    (keep.mem a ha off).trans (w.mem a (off .a) (by omega))
  have c := e.start.context
  have init := e.start.initial
  refine ⟨fetch, ready, cost, ⟨lo, by omega⟩, by rw [sp]; exact ⟨lower, upper⟩, ?_,
    e.start.selected, top _ _ _ _, init.cs, init.ss, restored e, retained init.flags _,
    (same _ (by decide) (root_off false)).trans (c.root.trans (keep.cr3.trans w.cr3).symm),
    (same _ (by decide) (peer_off false)).trans c.peer, (same _ (by decide) trace_off).trans c.vector,
    (same _ (by decide) budget_off).trans (guest_budget e.start),
    keep.cr3.trans (w.cr3.trans e.start.job)⟩
  change 8 * (y.r RSP / 8) = y.r RSP
  rw [sp]; exact exactSp

variable {credit : Nat}

theorem Prefix.inv (p : Prefix mem u y pc k credit) : Inv (view mem u y pc) :=
  ⟨p.restored.1, p.retained.1.trans p.restored.2.1, p.retained.2.trans p.restored.2.2⟩

/-- Exactly the live state needed for a continuing unshadowed IRQ0. Unlike
an Invoke prefix this carries no step count or expected software vector.
The timer branch does not compare that vector. The caller establishes the
actual interrupted instruction and the saved control state separately. -/
structure IRQReady (mem : Bytes) (u : St) (y : XSt) (pc credit : Nat) : Prop where
  ready : Ready pilot .a y.m
  code : 0x200000 ≤ pc ∧ pc < 0x2001a2
  stack : 0x204000 ≤ y.r RSP ∧ y.r RSP ≤ 0x205000
  aligned : 8 * (view mem u y pc).rsp = y.r RSP
  selected : BootTSS.resumeAt pilot (token false) = some (BootTSS.planned pilot false)
  top : 8 * (view mem u y pc).rsp0 = 0x10d000
  cs : (view mem u y pc).cs = 0x23
  ss : (view mem u y pc).ss = 0x1b
  inv : Inv (view mem u y pc)
  root : y.m.mem (token false + 8) = y.m.cr3
  peer : y.m.mem (token false + 16) = token true
  budget : y.m.mem (token false + 40) = credit
  job : y.m.cr3 = Sys.KBootPages.jobCR3 pilot .a

theorem Prefix.irq (p : Prefix mem u y pc k credit) : IRQReady mem u y pc credit := by
  have pc := p.code
  have sp := p.stack
  exact ⟨p.ready, by omega, by omega, p.aligned, p.selected, p.top, p.cs, p.ss,
    p.inv, p.root, p.peer, p.budget, p.job⟩

/-- The handler's comparisons pass. This is not a proof of resumption. -/
theorem IRQReady.valid (p : IRQReady mem u y pc credit) :
    valid (view mem u y pc).ss (8 * (view mem u y pc).rsp) (view mem u y pc).rip = true := by
  rw [p.ss, p.aligned]
  change BootInterrupt.valid 0x1b (y.r RSP) pc = true
  have := p.stack
  have := p.code
  simp [BootInterrupt.valid]
  omega

/-- The handler's comparisons pass. This is not a proof of resumption. -/
theorem Prefix.valid (p : Prefix mem u y pc k credit) :
    valid (view mem u y pc).ss (8 * (view mem u y pc).rsp) (view mem u y pc).rip = true :=
  p.irq.valid

/-- Privilege projection and A/D-preserving supervisor fills, as for INT 129. -/
abbrev supervisor (y : XSt) := sup (primeAD false y)

/-- State at the shared CLD. The timer saves the interrupted PC, not a
post-INT PC. The stub adds vector 32 and a zero error word. -/
def entry (y : XSt) (v : St) (gf : Nat → Nat) : XSt :=
  install (supervisor y) false (BootGate.trap .timer v gf)

structure Delivered (y : XSt) (v : St) (gf : Nat → Nat) (irr : Nat → Bool) : Prop where
  ack : acknowledged irr v = some 32
  taken : take (ofPic irr v) = some 32
  gate : ServicePilotIDT.target pilot 32 false = some 0x100223
  accepted : ServicePilotTimerDeliver.accept pilot irr (supervisor y) v gf = some (entry y v gf)
  stepped : step pilot (supervisor y) gf (ofPic irr v) = some (entry y v gf)
  incoming : BootInterrupt.Incoming (entry y v gf) false
  saved : Saved (entry y v gf) (save (entry y v gf)) false
  handle : ServicePilotHandler.handle pilot (entry y v gf) =
    some (ServicePilotHandler.branch 32 (y.m.mem 0x117000) (y.m.mem (token false + 40)) true)

/-- `ofPic` supplies the no-shadow condition. No independent gate, TSS,
IF, cache-hit, or saved-frame hypothesis at the boundary. The branch reads
the unmodified prefix budget. -/
theorem IRQReady.deliver (p : IRQReady mem u y pc credit) (gf : Nat → Nat)
    (irr : Nat → Bool) (raised : irr 0 = true) : Delivered y (view mem u y pc) gf irr := by
  let v := view mem u y pc
  have ack := ServicePilotTimerDeliver.ack_irq0 irr raised v p.inv.1 p.inv.2.1
  have norm := ServicePilotIDT.normalized pilot_checks.idt .timer (supervisor y) v p.cs p.top gf
  have accepted := (ServicePilotTimerDeliver.accept_irq0 irr raised (supervisor y) v gf
    p.inv.1 p.inv.2.1).trans norm
  have ctx := (ServicePilotExitBridge.primed_warm p.ready).2
  have root := ServicePilotDeliveredAD.primeAD_root p.ready false p.root
  have peer := ServicePilotDeliveredAD.primeAD_peer p.ready false p.peer
  obtain ⟨_, _, _, _, irq, a, saved, handle⟩ := ServicePilotTimerDeliver.timer
    pilot_checks.handler pilot_checks.idt ctx root peer irr raised v p.cs p.inv.2.1 p.top gf
  have eq := Option.some.inj (a.symm.trans accepted)
  subst irq
  refine ⟨ack, (ServicePilotAcceptStep.take_eq_ack irr v).trans ack,
    ServicePilotIDT.selected pilot_checks.idt .timer false, accepted,
    (ServicePilotAcceptStep.step_eq_accept pilot irr (supervisor y) v gf).trans accepted,
    (BootInterrupt.installed ctx root peer (BootGate.trap .timer v gf)).1, saved, ?_⟩
  have expected : (supervisor y).m.mem 0x117000 = y.m.mem 0x117000 :=
    primeAD_off p.ready false trace_off
  have budget : (supervisor y).m.mem (token false + 40) = y.m.mem (token false + 40) :=
    primeAD_off p.ready false budget_off
  rw [expected, budget, p.valid] at handle
  exact handle

theorem Prefix.deliver (p : Prefix mem u y pc k credit) (gf : Nat → Nat)
    (irr : Nat → Bool) (raised : irr 0 = true) : Delivered y (view mem u y pc) gf irr :=
  p.irq.deliver gf irr raised

/-- The saved hardware and stub words and fifteen register pushes refer to
the same live prefix. In particular the byte RSP is not rounded down. -/
theorem Delivered.frame_ready {irr : Nat → Bool} (d : Delivered y (view mem u y pc) gf irr)
    (p : IRQReady mem u y pc credit) :
    let m := (save (entry y (view mem u y pc) gf)).m.mem
    m 0x10cfc8 = 32 ∧ m 0x10cfd0 = 0 ∧ m 0x10cfd8 = pc ∧ m 0x10cfe0 = 0x23 ∧
    m 0x10cfe8 = flags y ∧ m 0x10cff0 = y.r RSP ∧ m 0x10cff8 = 0x1b ∧
    ∀ i (hi : i < BootInterrupt.regs.length),
      m (0x10cfc8 - 8*(i+1)) = y.r BootInterrupt.regs[i] := by
  have saved := d.saved
  generalize save (entry y (view mem u y pc) gf) = z at saved ⊢
  intro m
  have f := saved.fields
  simp only [entry, install, BootGate.trap, BootGate.vector, XSt.r, X86.upd, BootInterrupt.current,
    ServicePilotDenied.frame_val, ↓reduceIte] at f
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using f 0
  · simpa using f 8
  · simpa [show (view mem u y pc).rip = pc from rfl] using f 16
  · simpa using f 24
  · simpa [show (view mem u y pc).rflags = flags y from rfl] using f 32
  · simpa [p.aligned] using f 40
  · simpa [p.ss] using f 48
  intro i hi
  have ne : BootInterrupt.regs[i] ≠ RSP :=
    (by decide : ∀ r ∈ BootInterrupt.regs, r ≠ RSP) _ (List.getElem_mem hi)
  exact (saved.pushed i hi).trans (ite_eq_right ne)

theorem Delivered.frame {irr : Nat → Bool} (d : Delivered y (view mem u y pc) gf irr)
    (p : Prefix mem u y pc k credit) :
    let m := (save (entry y (view mem u y pc) gf)).m.mem
    m 0x10cfc8 = 32 ∧ m 0x10cfd0 = 0 ∧ m 0x10cfd8 = pc ∧ m 0x10cfe0 = 0x23 ∧
    m 0x10cfe8 = flags y ∧ m 0x10cff0 = y.r RSP ∧ m 0x10cff8 = 0x1b ∧
    ∀ i (hi : i < BootInterrupt.regs.length),
      m (0x10cfc8 - 8*(i+1)) = y.r BootInterrupt.regs[i] :=
  d.frame_ready p.irq

/-- Choose any live Invoke prefix of this call and raise unshadowed IRQ0
there. Only the uninterrupted reference run has an `out` state. -/
theorem timer (e : Execution pilot q x scratch (load pilot ram) gf u z out n)
    (d : Decoded (load pilot ram) q (guest pilot x u) z n)
    (seg : ServicePilotLiveDecode.Trace 0x200030 (afterCall (guest pilot x u)) pc y k)
    (irr : Nat → Bool) (raised : irr 0 = true) :
    Prefix (load pilot ram) u y pc k ∧ Delivered y (view (load pilot ram) u y pc) gf irr := by
  have p := every_prefix e d seg
  exact ⟨p, p.deliver gf irr raised⟩

/-- First unshadowed IRQ0 on the uninterrupted prefix. The `true` is EOI
intent only, not physical EOI, and the branch is not a proof of resumption. -/
theorem first_tick (e : Execution pilot q x scratch (load pilot ram) gf u z out n)
    (d : Decoded (load pilot ram) q (guest pilot x u) z n)
    (seg : ServicePilotLiveDecode.Trace 0x200030 (afterCall (guest pilot x u)) pc y k)
    (irr : Nat → Bool) (raised : irr 0 = true) :
    ServicePilotHandler.handle pilot (entry y (view (load pilot ram) u y pc) gf) =
      some ⟨.dispatch, true, 2⟩ := by
  obtain ⟨p, delivered⟩ := timer e d seg irr raised
  rw [delivered.handle, p.budget]
  rfl

#print axioms every_prefix
#print axioms IRQReady.deliver
#print axioms Prefix.deliver
#print axioms Delivered.frame
#print axioms timer
#print axioms first_tick

end FormLang.Architecture.ServicePilotPrefixTimer
