import Lean
import FormLang.Architecture.BootGuestReturn

namespace FormLang.Architecture.BootNativeExecution.Regression
open Isa Sys Concurrent BootPair BootDispatch
open Backend.X64 Backend.X64.Dispatch

/-- Begin with Low's real cold-page-table warmup, initialize both live slots
using machine stores, then let the native driver perform all ABI setup. -/
def initial : XSt :=
  exec1 (.st 14 0)
    (((Low.ready Low.warm (token false) (token true)).set 0 (token false)).set 14 (token false))

def keep (n : Nat) : Bool := decide (n = 0 ∨ n = 2)

theorem initialized : Init system (Low.view initial) := by
  intro i
  change (Low.view initial).mem (slot i) = token i
  cases i <;> decide +kernel

private def Cached (m : X86.MSt) (a : Nat) (write : Bool) : Prop :=
  let f := (X86.look m.tlb (X86.pcid m) (X86.vpn a)).getD 0
  a < X86.KBASE ∧ X86.look m.tlb (X86.pcid m) (X86.vpn a) = some f ∧
    (!write || X86.dBit f) = true ∧
    X86.allowed m write (X86.wBit f) (X86.uBit f) (X86.pkOf f) = true ∧
    X86.fr f + a % 4096 = a

private theorem cached_hit {m a w} (h : Cached m a w) : Low.Hit m a w :=
  ⟨h.1, _, h.2⟩

/-- Check translation permissions once, not at every computed input. -/
theorem ready : Translation initial := by
  constructor
  · decide +kernel
  · intro i w
    cases i <;> cases w <;> apply cached_hit <;> unfold Cached <;> decide +kernel
  · apply cached_hit; unfold Cached; decide +kernel

def history := drive initial keep 6 initialized ready

theorem length_eq : count initial keep 6 = 4 := by decide +kernel
example : count initial keep 0 = 0 := rfl
example : count initial (fun _ => true) 3 = 3 := by decide +kernel
example : count initial (fun _ => false) 3 = 2 := by decide +kernel

example : (List.range 4).map history.caller = [false, true, false, false] := by decide +kernel
example : (List.range 4).map (fun n => (Low.view (history.output n)).mem result) =
    [token true, token false, token false, 0] := by decide +kernel
example : (List.range 4).map history.retired = [9, 9, 8, 8] := by decide +kernel
example : (List.range 4).map (fun n => (history.cost n).get .instr) = [5, 5, 4, 4] := by
  decide +kernel
example (n : Nat) (hn : n < 4) : history.retired n = (history.cost n).get .instr + 4 :=
  history.cost_mapping n (by rw [length_eq]; exact hn)

example : history.caller 0 = true ∨ history.caller 1 = true :=
  history.bounded_wait 0 (by rw [length_eq]; decide) true (by unfold Live; decide +kernel)

example : (Low.view (history.output 0)).mem result ≠ token false := by decide +kernel

example : ∀ n, n < 4 →
    (Low.view (history.output n)).mem = (BootExecution.evaluate (Low.view (history.input n))).1.mem :=
  fun n hn => history.output_memory n (by rw [length_eq]; exact hn)

example : (Low.view (history.output 2)).mem (slot true) =
    (Low.view (history.input 2)).mem (slot true) := by
  have caller : history.caller 2 = false := by decide +kernel
  simpa only [caller, Bool.not_false] using history.peer_preserved 2 (by rw [length_eq]; decide)

example : (Low.view (history.input 3)).mem (slot true) = 0 :=
  history.retired_stays_retired true (n := 2) (m := 3)
    (by decide) (by rw [length_eq]; decide) (by decide +kernel)

example : ∀ i, (Low.view (history.output 3)).mem (slot i) = 0 :=
  (history.terminal 3 (by rw [length_eq]; decide)).mp (by decide +kernel)

example : (Low.view (history.output 1)).mem result = token (history.caller 2) :=
  history.returned_token 1 (by rw [length_eq]; decide)

example : ¬ Active initial keep 5 := by
  intro h
  exact h 3 (by decide) (by decide +kernel)

example : (Low.view (history.output 2)).mem 42 = (Low.view initial).mem 42 := by decide +kernel

example {t v : XSt} {n : Nat} (entry : Low.Entry t) (run : XSteps body 0 t 11 v n) :
    n = ticks ((Low.view t).mem ((Low.view t).regs 1)) := (call_agrees entry run).2.1

/-- Warm both job stack pages by real low-address loads before entering the
call-boundary protocol. Deliberately start with a nonzero GP in each wrapper. -/
def warmStack (s : XSt) (i : Bool) := exec1 (.ld 0 13) (s.set 13 (BootWrapped.stack i))
def stacked := warmStack (warmStack initial false) true

theorem stacked_init : Init system (Low.view stacked) := by
  intro i
  change (Low.view stacked).mem (slot i) = token i
  cases i <;> decide +kernel

theorem stacked_ready : Translation stacked := by
  constructor
  · decide +kernel
  · intro i w
    cases i <;> cases w <;> apply cached_hit <;> unfold Cached <;> decide +kernel
  · apply cached_hit; unfold Cached; decide +kernel

theorem pages : ∀ i w, Low.Hit stacked.m (BootWrapped.stack i) w := by
  intro i w
  cases i <;> cases w <;> apply cached_hit <;> unfold Cached <;> decide +kernel

theorem wrapped_trace : ∃ h : BootWrapped.Calls (count stacked keep 6),
    (List.range 4).map h.caller = [false,true,false,false] ∧
    (List.range 4).map h.retired = [22,22,21,21] ∧
    ∀ i, (Low.view (h.after 3)).mem (slot i) = 0 := by
  obtain ⟨h,callers,_,_,post⟩ := BootWrapped.realize stacked_init stacked_ready
    (by decide +kernel) pages keep 6 (fun n => n+1) (fun _ => 0x100000)
  have len : count stacked keep 6 = 4 := by decide +kernel
  refine ⟨h,?_,?_,?_⟩
  · rw [callers]; decide +kernel
  · have ticks (n : Nat) (hn : n < 4) := (post n (by omega)).1
    rw [show List.range 4 = [0,1,2,3] by decide]
    simp only [List.map_cons, List.map_nil, ticks 0 (by decide), ticks 1 (by decide),
      ticks 2 (by decide), ticks 3 (by decide)]
    decide +kernel
  · apply (h.terminal 3 (by omega)).mp
    rw [(post 3 (by omega)).2]; decide +kernel

open Lean in
run_meta do
  for n in #[``PairedProcedures.unique, ``PairedProcedures.complete, ``PairedImage.registered,
      ``call_agrees, ``count_mapping, ``setup_abi, ``setup_memory, ``evaluate_sound,
      ``evaluate_agrees, ``execution,
      ``History.execution, ``History.output_memory, ``History.native_count, ``History.cost_mapping,
      ``History.returned_token, ``History.peer_preserved, ``History.bounded_wait,
      ``History.terminal, ``History.retired_stays_retired, ``initialized, ``ready,
      ``input_entry, ``count_spec, ``History.two_retirements, ``History.zero_requires_two,
      ``drive, ``stopped, ``length_eq, ``history, ``Low.wrapped, ``BootWrapped.realize,
      ``BootWrapped.Calls.refines, ``BootWrapped.Calls.terminal, ``BootWrapped.Calls.bounded_wait,
      ``BootWrapped.Calls.retired_stays_retired, ``wrapped_trace,
      ``BootCallSite.linked, ``BootCallSite.prepare, ``BootCallSite.execute,
      ``BootImageEntry.admitted, ``BootImageEntry.histories,
      ``BootInterrupt.saved_bytes, ``BootInterrupt.save_correct, ``BootInterrupt.operand_hits,
      ``BootInterrupt.timer, ``BootInterrupt.guards, ``BootInterrupt.issue_frame,
      ``BootInterrupt.dispatch, ``BootImageEntry.metadata, ``BootInterrupt.first,
      ``BootGate.linked, ``BootGate.normalized, ``BootGate.run_correct, ``BootGate.first,
      ``BootIDT.selected, ``BootIDT.deny_timer_int, ``BootIDT.delivers, ``BootIDT.first,
      ``BootTSS.installed, ``BootTSS.selected, ``BootTSS.launched, ``BootTSS.write_frame,
      ``BootTSS.resume_stack, ``BootTSS.first, ``BootRestore.returns,
      ``BootRestore.delayed, ``BootRestore.roundtrip, ``BootRestore.dispatch_retains,
      ``BootRestore.timer_return, ``BootRestore.reset_retains, ``BootRestore.peer_save_retains,
      ``BootRestore.Interval.retained, ``BootRestore.interrupted,
      ``BootGuestReturn.instruction, ``BootGuestReturn.pause_trace] do
    let axs ← collectAxioms n
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError m!"unapproved axiom in {n}: {ax}"
    logInfo m!"M5 native execution: {n}: {axs}"

end FormLang.Architecture.BootNativeExecution.Regression

namespace FormLang.Architecture.BootInterrupt.Regression
open Backend.X64 Backend.X64.Dispatch BootPair BootWrapped

-- Hook implementations are deliberately not simulated by this fixture.
private def noop : Hook := ⟨id,fun _ => rfl,fun _ => rfl,fun _ => rfl,
  fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,fun _ _ => rfl,fun _ => rfl,fun _ _ _ => rfl⟩

private def fixture (s : XSt) (vector quota ip sp : Nat) :=
  install (s.setM (token false + 40) quota) false
    ⟨vector,0,ip,0x202,sp,0x1b,fun r => r+123,true⟩

private def delivery (b : ByteArray) (s : XSt) : Bool := Id.run do
  let user : Sys.X86Trap.St := {
    gpr := fun r => r + 123, rsp := 0x204ff0 / 8, rip := 0x200008,
    rflags := 0x602, cs := 0x23, ss := 0x1b, gs := 0, kgs := 0,
    mem := fun _ => 0, rsp0 := 0, lstar := 0, fmask := 0 }
  let some tr := BootTSS.task b | return false
  let some launch := BootTSS.launch b | return false
  if tr != 0x1010c0 || launch.job != token false then return false
  let mut bytes := BootByteWalk.segment b
  for i in [false,true,false] do
    let some r := BootTSS.resumeAt b (token i) | return false
    let prior := bytes
    bytes := BootTSS.writeStack bytes tr r
    let incoming := BootTSS.fromBytes bytes tr user
    if 8*incoming.rsp0 != token i + 16384 || r.restore != frame i ||
        r.root != Sys.KBootPages.root (BootTSS.tenant i)*4096 ||
        bytes (tr+3) != prior (tr+3) || bytes (tr+12) != prior (tr+12) then return false
  let user := BootTSS.fromBytes bytes tr user
  if (BootTSS.task (b.set! 0x209d 0x8b)).isSome then return false
  if (BootTSS.launch (b.set! 0x2098 0x60)).isSome then return false
  if (BootTSS.launch (b.set! 0x20a0 1)).isSome then return false
  if (BootIDT.invoke b 32 true s false user id).isSome then return false
  if (BootIDT.lookup (b.set! 0x3808 1) 128 true).isSome then return false
  if (BootIDT.lookup (b.set! 0x20af 0) 129 true).isSome then return false
  for g in [BootGate.Gate.timer,.yield,.exit] do
    let some x := BootIDT.invoke b (BootGate.vector g) (BootIDT.userInt g)
        (s.setM (token false+40) 2) false user (fun _ => 0x402)
      | return false
    let p := x.r RSP
    if (List.range 7).map (fun j => x.m.mem (p+8*j)) !=
        [BootGate.vector g,0,user.rip,user.cs,user.rflags,0x204ff0,user.ss] then return false
    -- Unrelated writes and skipped vector/error slots must not affect return.
    let saved := save x
    let changed := ((saved.setM p 0xdead).setM (p+8) 0xbeef).setM current (token true)
    let scratch := {user with gpr := fun _ => 0, rsp := 0, rip := 0, rflags := 0, ss := 0}
    let some out := BootRestore.execute b (BootRestore.view changed false scratch) | return false
    if out.rip != user.rip || out.cs != user.cs || out.rflags != user.rflags ||
        out.rsp != user.rsp || out.ss != user.ss || !regs.all (fun r => out.gpr r == user.gpr r) then
      return false
    -- A noncanonical return PC must not succeed in the restricted IRET model.
    let broken := changed.setM (p+16) (2^47)
    if (BootRestore.execute b (BootRestore.view broken false scratch)).isSome then return false
    let some y := handler noop noop x | return false
    if y.df || y.r 2 != resume false (g != .exit) then return false
  -- A live last job takes the zero-peer branch. Exercise actual wrapper
  -- pushes, body execution, pops and reload before consuming the trap frame.
  let single := (s.setM (token true) 0).setM (token false+40) 2
  let some irq := BootIDT.invoke b 32 false single false user id | return false
  let some args := handler noop noop irq | return false
  let entered := BootCallSite.issue BootCallSite.service args
  let body := BootNativeExecution.evaluate (execL (pro 0) entered)
  let returned := execL epi body.1
  let resumed := BootCallSite.reload BootCallSite.service returned
  if body.2 != 8 || resumed.r 0 != token false ||
      BootCallSite.nextPC BootCallSite.service returned != BootCallSite.service.resumePC then
    return false
  let some out := BootRestore.execute b (BootRestore.view resumed false {user with gpr := fun _ => 0})
    | return false
  if out.rip != user.rip || out.rsp != user.rsp || out.cs != user.cs || out.ss != user.ss ||
      out.rflags != user.rflags || !regs.all (fun r => out.gpr r == user.gpr r) then return false
  -- Compare the resumed byte PC and flag bits at every instruction in the
  -- guest body. Use different pre- and post-entry flags and clear all GPRs.
  let text := (b.extract 0x19050 (0x19050+370)).data.toList.map UInt8.toNat
  for p in List.range guestProgram.dropLast.length do
    let ip := BootGuestReturn.address p
    let flags := 0x202 + p%2 + 64*(p/2%2)
    let atPC := {user with rip := ip, rflags := flags}
    let some x := BootIDT.invoke b 32 false s false atPC (fun _ => 0) | return false
    let scratch := {user with gpr := fun _ => 0, rip := 0, rflags := 0}
    let some back := BootRestore.execute b (BootRestore.view (save x) false scratch) | return false
    let resumed := BootGuestReturn.resume back s.m
    if back.rip != ip || resumed.cf != decide (flags % 2 = 1) ||
        resumed.zf != decide (flags / 64 % 2 = 1) then return false
    let some ins := guestProgram[p]? | return false
    if Backend.X64.dec (text.drop (back.rip - 0x200050)) !=
        some (withRel (relAt Invoke.program (7+p) ins) ins, blen ins) then return false
  -- A wrong relative branch may not be treated as a successful handoff.
  let bad := b.set! 0x1228 0x11
  return (BootGate.runGate bad s false .timer user id).isNone

private def probe (s : XSt) : Bool := Id.run do
  for (v,q,ip,sp,want) in [(32,2,0x200000,0x205000,true),(32,1,0x200000,0x204000,false),
      (128,1,0x200fff,0x204000,true),(129,1,0x200000,0x205000,false),
      (128,1,0x201000,0x205000,false),(128,1,0x200000,0x203fff,false),
      (128,1,0x200000,0x205001,false),(14,2,0x200000,0x204fff,false)] do
    let x := fixture s v q ip sp
    let some z := handler noop noop x | return false
    if z.df || z.r RSP != stack false + 8 || z.r 7 != token false || z.r 6 != token true ||
        z.r 2 != resume false want || z.m.mem (token false+40) != (if v == 32 then q-1 else q) then
      return false
    for r in List.range regs.length do
      if z.m.mem (x.r RSP - 8*(r+1)) != x.r regs[r]! then return false
    let issued := BootCallSite.issue BootCallSite.service z
    for j in [false,true] do
      if issued.m.mem (8*slot j) != token j then return false
  let x := fixture s 32 2 0x200000 0x205000
  for bad in [x.setM (x.r RSP+24) 8,x.setM current (token true),x.setM (token false+8) 0] do
    if (handler noop noop bad).isSome then return false
  return true

end FormLang.Architecture.BootInterrupt.Regression

open FormLang.Architecture in
open FormLang.Backend.X64.Dispatch in
def main (args : List String) : IO UInt32 := do
  let b ← IO.FS.readBinFile (args.headD ".lake/serverless/paired.elf")
  unless PairedImage.accept b do
    IO.eprintln "FAIL: dispatch image admission"
    return 1
  let s := BootImageEntry.prepare b
  unless BootInterrupt.Regression.delivery b s do
    IO.eprintln "FAIL: decoded user gate delivery or malformed jump control"
    return 1
  IO.println "PASS: TSS A/B/A stack readback, descriptor controls, IDT targets, software timer denied, high word and limit controls, three linked stubs, seven saved words, malformed jump rejected"
  IO.println "PASS: 68 guest PCs and flags, last-job timer through wrapper and linked POP/IRETQ, 15 registers and five frame words, noncanonical return rejected"
  unless BootInterrupt.Regression.probe s do
    IO.eprintln "FAIL: supervisor interrupt-to-dispatch entry"
    return 1
  IO.println "PASS: interrupt save, vector/continuation decisions, timer budget, CS/RSP/CR3 controls"
  let keep := BootNativeExecution.Regression.keep
  let calls := BootNativeExecution.count s keep 6
  let result := fun n => (Low.view (BootNativeExecution.output s keep n)).mem BootPair.result
  if calls != 4 || (List.range calls).map result !=
      [BootPair.token true, BootPair.token false, BootPair.token false, 0] then
    IO.eprintln "FAIL: image-derived supervisor dispatch history"
    return 1
  IO.println "PASS: admitted ELF, five supervisor translations, four calls and exact terminal return"
  return 0
