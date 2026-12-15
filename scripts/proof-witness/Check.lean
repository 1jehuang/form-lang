import FormLang.Architecture.BootInputWitness
import FormLang.Architecture.ServicePlatformInstallBoot
import FormLang.Architecture.ServicePlatformInitGuard
import FormLang.Architecture.ServicePlatformWrapDecode
import FormLang.Architecture.ServicePlatformFirstResume
import FormLang.Architecture.ServicePlatformUserSeed
import FormLang.Architecture.ServicePlatformUserFetch
import FormLang.Architecture.ServicePlatformIntRun
import FormLang.Architecture.ServicePlatformYieldRun
import FormLang.Architecture.ServicePlatformYieldStep
import FormLang.Architecture.ServicePlatformVoluntaryInput
import FormLang.Architecture.ServicePlatformVoluntaryRun
import FormLang.Architecture.ServicePlatformPeerResume
import FormLang.Architecture.ServicePlatformRejoinFetch
import FormLang.Architecture.ServicePlatformShimStep
import FormLang.Architecture.ServicePlatformInvokeExit
import FormLang.Architecture.ServicePlatformInvokeFuel
import FormLang.Architecture.ServicePlatformExitRun
import FormLang.Architecture.ServicePlatformRouteStep
import FormLang.Architecture.ServicePlatformExitFuel
import FormLang.Architecture.ServicePlatformExitReplay
import FormLang.Architecture.ServicePlatformSettleDispatchRun
import FormLang.Architecture.ServicePlatformDoneCuts
import FormLang.Architecture.ServicePlatformDoneStop
import FormLang.Architecture.ServicePlatformDoneLive
import FormLang.Architecture.ServicePlatformSerialPlan
import FormLang.Architecture.ServicePlatformSerialLate
import FormLang.Architecture.ServicePortLog
import FormLang.Architecture.ServicePlatformStepMarks
import FormLang.Architecture.ServicePlatformStep
import FormLang.Architecture.BootPortSetup
import FormLang.Backend.X64StagedRun

/-!
Static checks and projected execution only. From the repository root with the paired template:
  lake build FormLang.Architecture.BootInputWitness FormLang.Backend.X64StagedRun
  lake build FormLang.Architecture.ServicePlatformInstallBoot FormLang.Architecture.BootPortSetup
  lake build FormLang.Architecture.ServicePlatformInitGuard FormLang.Architecture.ServicePlatformStep
  lake build FormLang.Architecture.ServicePlatformFirstResume FormLang.Architecture.ServicePlatformStepMarks
  lake build FormLang.Architecture.ServicePlatformUserSeed FormLang.Architecture.ServicePlatformUserFetch
  lake build FormLang.Architecture.ServicePlatformYieldRun FormLang.Architecture.ServicePlatformYieldStep
  lake build FormLang.Architecture.ServicePlatformVoluntaryInput FormLang.Architecture.ServicePlatformVoluntaryRun
  lake build FormLang.Architecture.ServicePlatformPeerResume FormLang.Architecture.ServicePlatformRejoinFetch
  lake build FormLang.Architecture.ServicePlatformShimStep FormLang.Architecture.ServicePlatformInvokeExit
  lake build FormLang.Architecture.ServicePlatformInvokeFuel FormLang.Architecture.ServicePlatformRouteStep
  lake build FormLang.Architecture.ServicePlatformExitRun FormLang.Architecture.ServicePortLog
  lake build FormLang.Architecture.ServicePlatformExitFuel FormLang.Architecture.ServicePlatformExitReplay
  lake build FormLang.Architecture.ServicePlatformSettleDispatchRun
  lake build FormLang.Architecture.ServicePlatformDoneStop FormLang.Architecture.ServicePlatformDoneLive
  scripts/check-proof.py --profile scripts/proof-witness/Check.lean
The Lean evaluator reads the ELF once as data. No file is patched on disk.
-/
open FormLang.Architecture FormLang.Architecture.BootInputWitness
open FormLang.Backend.X64 FormLang.Sys.KBootPages

#print axioms validate_iff
#print axioms reject_gas
#print axioms ServicePlatformLanding.landing
#print axioms ServicePlatformLanding.call
#print axioms ServicePlatformInitCode.linked
#print axioms ServicePlatformInitGuard.guards
#print axioms ServicePlatformWrapDecode.decode
#print axioms BootPortSetup.exact_bytes
#print axioms BootPortSetup.trace

-- The same 259 little-endian words as scripts/serverless/paired.py:encode
-- for a one-byte program with gas 1. All high bytes and padding are zero.
private def stage (b : ByteArray) (t : Tenant) (arg op : UInt8) : ByteArray :=
  let off := Placement.fileBase t
  let record : ByteArray := ⟨Array.replicate (259 * 8) 0⟩
  let record := (((record.set! 0 arg).set! 8 1).set! 16 1).set! 24 op
  b.extract 0 off ++ record ++ b.extract (off + record.size) b.size

private def reject (b : ByteArray) (off : Nat) (name : String)
    (gate : ByteArray → Bool) : IO Unit := do
  let changed := b.set! off (b[off]! ^^^ 1)
  if gate changed || validate changed then
    throw <| IO.userError s!"unexpected acceptance: {name} at {off}"

-- Local observations only. An immediate can still decode after a bit flip.
private def bootMatches (b : ByteArray) : Bool :=
  let expected := BootPortSetup.uart ++ BootPortSetup.pit ++ BootPortSetup.pic
  ServicePlatformLanding.run (b.extract 0x1049 0x1058) 0x100049 ==
      some ⟨16, 16, 16, BootInterrupt.frame false, 0x100058⟩ &&
    BootPortSetup.check b && expected.length == 17 &&
    BootPortSetup.run (b.extract 0x10c9 0x1116).data.toList 0 0 0 == some expected &&
    ServicePlatformLanding.decodeCall (b.extract 0x1116 0x111b) 0x100116 ==
      some (0x10040d, 0x10011b)

-- Walk fallthrough bytes, not the dynamic path taken by either tenant.
open ServicePlatformWrapDecode in
private def checkWrapDecode (b : ByteArray) : IO Unit := do
  let mut off := 0x140d
  let mut calls := 0
  let mut branches := 0
  let mut mutations := 0
  for _ in [:44] do
    let window := (b.extract off (min (off + 15) 0x150b)).data.toList
    let some (op, n) := decode window | throw (IO.userError s!"no wrapper decode at {off}")
    unless 0 < n && n ≤ window.length do
      throw (IO.userError s!"invalid wrapper length {n} at {off}")
    let bytes := window.take n
    let expected := some (op, n)
    unless decode bytes == expected && decode (bytes ++ [0xff, 0, 0xc3]) == expected do
      throw (IO.userError s!"tail-dependent wrapper decode at {off}")
    if (decode (bytes.take (n - 1))).isSome then
      throw (IO.userError s!"decoded truncated wrapper instruction at {off}")
    for i in [:n] do
      if decode (window.set i (window[i]! ^^^ 1)) == expected then
        throw (IO.userError s!"unchanged wrapper decode after mutation at {off + i}")
      mutations := mutations + 1
    match op with
    | .call _ => calls := calls + 1
    | .ja _ | .jne _ => branches := branches + 1
    | _ => pure ()
    off := off + n
  unless off == 0x150b && calls == 5 && branches == 6 && mutations == 254 do
    throw (IO.userError s!"wrapper coverage: end {off}, {calls} calls, {branches} branches, {mutations} mutations")
  IO.println s!"PASS: 44 wrapper instructions, {calls} calls, {branches} branches, truncations, tails and {mutations} mutations"

private def checkLaunch (b : ByteArray) : IO Unit := do
  unless ServicePlatformInitCode.check b do throw (IO.userError "unexpected start_service bytes")
  checkWrapDecode b
  -- Pin return and target PCs independently of the caller encoder.
  let calls : List (Nat × Nat × PairedProcedures.Role) :=
    [(0x100420, 0x100cb0, .reset),
     (0x10046b, 0x117310, .account false .reserve),
     (0x100489, 0x100690, .account false .dispatch),
     (0x1004de, 0x117930, .account true .reserve),
     (0x1004fc, 0x1009a0, .account true .dispatch)]
  for (ra, target, role) in calls do
    unless ServicePlatformInitCode.callAt b ra == some (target, ra) &&
        target == 0xff000 + PairedProcedures.offset role do
      throw (IO.userError s!"unexpected start_service CALL returning to {ra}")
  -- Independent fallthrough PCs in gas, reserve, dispatch order.
  let mut edges := 0
  let mut controls := 0
  for (tenant, gas, reserve, dispatch) in
      [(false, 0x10044c, 0x100475, 0x100493), (true, 0x1004bf, 0x1004e8, 0x100506)] do
    let guards : List ((ByteArray → Bool → Nat → Option Nat) × Nat × Nat × List Nat) :=
      [(ServicePlatformInitGuard.gasPC, gas, 256, [257]),
       (ServicePlatformInitGuard.reserveNext, reserve, 1, [0, 2]),
       (ServicePlatformInitGuard.dispatchNext, dispatch, 1, [0, 2])]
    for (step, next, pass, failures) in guards do
      unless step b tenant pass == some next do
        throw (IO.userError s!"expected fallthrough to {next} for RAX={pass}")
      edges := edges + 1
      for v in failures do
        unless step b tenant v == some 0x101050 do
          throw (IO.userError s!"expected failure branch before {next} for RAX={v}")
        edges := edges + 1
      -- Both CMP forms end immediately before a six-byte near Jcc.
      let stop := next - 0xff000
      for (kind, off, mask) in [("JA/JNE", stop - 5, 2), ("signed immediate", stop - 7, 128),
          ("signed displacement", stop - 1, 128)] do
        let changed := b.set! off (b[off]! ^^^ (mask : UInt8))
        if (step changed tenant pass).isSome then
          throw (IO.userError s!"decoded {kind} mutation at {off}")
        controls := controls + 1
      if (step (b.extract 0 (stop - 1)) tenant pass).isSome then
        throw (IO.userError s!"decoded truncated branch before {next}")
      controls := controls + 1
  unless edges == 16 && controls == 24 do throw (IO.userError "unexpected launch edge coverage")
  IO.println s!"PASS: 6 launch branches, {edges} boundary PCs, {controls} decoder refusals"
  let mut tested := 0
  for off in [0x140d:0x150b] do
    if ServicePlatformInitCode.check (b.set! off (b[off]! ^^^ 1)) then
      throw (IO.userError s!"missed start_service mutation at {off}")
    tested := tested + 1
  unless tested == 254 do throw (IO.userError "unexpected start_service mutation count")
  for off in [0x140c, 0x150b] do
    unless ServicePlatformInitCode.check (b.set! off (b[off]! ^^^ 1)) do
      throw (IO.userError s!"start_service depends on adjacent byte at {off}")
  if ServicePlatformInitCode.check (b.extract 0 0x150a) then
    throw (IO.userError "accepted start_service without RET")
  IO.println s!"PASS: start_service, {calls.length} CALLs, {tested} mutations, adjacency and truncation"

-- Both the supplied RAM and ServiceLoader.state load the ELF. Rewrite both
-- to their proved byte maps rather than replaying every write on every read.
open FormLang.Backend.X64ShippedAccept in
private def startupInput :
    {x // ServicePlatformInitInput.input (ServiceLoader.load staged (fun _ => 0)) = x} := by
  unfold ServicePlatformInitInput.input ServicePlatformCall.after ServicePlatformCall.before ServiceLoader.state
  rw [funext (ServiceLoader.byte staged_receipt (ServiceLoader.load staged (fun _ => 0))),
      funext (ServiceLoader.byte staged_receipt (fun _ => 0))]
  exact ⟨_, rfl⟩

#print axioms startupInput
#print axioms ServicePlatformStep.step

#print axioms ServicePlatformFirstResume.run
#print axioms ServicePlatformStepMarks.marks

open FormLang.Backend.X64ShippedAccept in
private def originalRAM : {m // ServiceLoader.load staged (fun _ => 0) = m} := by
  rw [funext (ServiceLoader.byte staged_receipt (fun _ => 0))]
  exact ⟨_, rfl⟩

#print axioms originalRAM
#print axioms ServicePlatformInstallBoot.ready
#print axioms ServicePlatformNormalize.complete

open BootByteWalk (Bytes readLE word) in
private def launchMatches (ram : Bytes) (l : ServicePlatformInstallBoot.Launch) : Bool :=
  l.pc == 0x10040d && l.cpu.r RSP == 0x10cf48 && l.cpu.m.mem 0x10cf48 == 0x10011b &&
  word l.ram 0x10cf48 == 0x10011b && l.tr == 0x1010c0 && l.ram 0x10109d == 0x8b &&
  l.idtr == PairedImage.idtr.data.toList && l.log.length == 17 &&
  l.log == BootPortSetup.uart ++ BootPortSetup.pit ++ BootPortSetup.pic &&
  (List.range 33 ++ [128,129]).all fun v =>
    let a := 0x102000 + 16*v
    let target := if v < 32 then readLE ram (0x100d14 + 4*v) 4 else
      if v == 32 then 0x100223 else if v == 128 then 0x100229 else 0x100232
    readLE l.ram a 2 + 65536 * readLE l.ram (a+6) 2 == target &&
    readLE l.ram (a+2) 2 == 8 && readLE l.ram (a+4) 2 == (if v < 128 then 0x8e00 else 0xee00) &&
    word l.ram (a+8) == 0

private def checkInstall : IO Unit := do
  let ram := originalRAM.val
  let s := ServiceModeSwitch.exampleInput
  let some t := ServiceModeSwitch.run (ServiceLoader.block ram s.ip 57) s
    | throw (IO.userError "mode switch refused")
  let setup := fun m => ServicePlatformInstallBoot.setup m t.ip
  let some l := setup ram | throw (IO.userError "live setup refused")
  unless t.ip == 0x100049 && launchMatches ram l do throw (IO.userError "wrong live launch")
  -- Landing, LTR, gate writer, UART immediate, CALL displacement, exception target.
  -- Valid alternatives may execute, but must differ from the unmodified launch.
  for a in [0x100049,0x10007a,0x100125,0x1000ce,0x100117,0x100d14] do
    let changed := fun j => if j == a then ram j ^^^ 1 else ram j
    if (setup changed).any (launchMatches ram) then
      throw (IO.userError s!"unchanged launch after mutation at {a}")
  IO.println "PASS: live mode switch, TR busy, IDTR, 35 gates, 17 OUTs, CALL and six mutations"

#print axioms checkInstall
#print axioms ServicePlatformUserSeed.seed_eq
#print axioms ServicePlatformUserFetch.first

#print axioms ServicePlatformPeerResume.run

private def peerLow := [0x10d000, 0x10e000, 0x10f000]

-- Share only byte reads, never translations or the effects of subsequent writes.
private def shareRange (m : BootByteWalk.Bytes) (a n : Nat) : {b // b = m} :=
  let bs := Array.ofFn (fun i : Fin n => m (a + i.val))
  ⟨fun j => if h : a ≤ j ∧ j - a < n then bs[j-a]'(by simp [bs]; omega) else m j, by
    funext j
    split
    · simp [bs, Nat.add_sub_of_le (by omega : a ≤ j)]
    · rfl⟩

-- The byte view of a dispatch reconstructs the same aligned word for each
-- of its eight bytes. Share those words before the next byte walk, retaining
-- the original memory for every other address (including unaligned reads).
private def shareWords (m : Nat → Nat) (a n : Nat) : {b // b = m} :=
  let ws := Array.ofFn (fun i : Fin n => m (a + 8*i.val))
  let endAddr := a + 8*n
  ⟨fun j => if j < a || endAddr ≤ j then m j else
            let k := (j-a)/8
            if h : k < n ∧ a + 8*k = j then ws[k]'(by simpa [ws] using h.1) else m j, by
    funext j
    split
    · rfl
    dsimp only
    split
    · next h => simp only [ws, Array.getElem_ofFn, h.2]
    · rfl⟩

private def shareState (x : XSt) (ranges : List (Nat × Nat)) : {y // y = x} := by
  let m := ranges.foldl (fun (b : {f // f = x.m.mem}) (a,n) =>
    let c := shareWords b.val a n
    ⟨c.val, c.property.trans b.property⟩) ⟨x.m.mem, rfl⟩
  exact ⟨{x with m := {x.m with mem := m.val}}, by rw [m.property]⟩

-- Cache handler windows, dispatch text, reset sentinels and both live quota
-- bodies before repeated byte projections.
private def shareDispatch (x : XSt) (settle : Bool) : {y // y = x} :=
  let code := if settle then [(0x100520,47),(0x117000,394)] else []
  shareState x (code ++ [(0x10cf00,1), (0x116f00,1), (0x100220,79), (0x100508,3), (0x100d90,5), (0x101000,26), (0x102800,4), (0x103000,1),
    (0x104000,1), (0x105000,2), (0x106000,5), (0x107000,4), (0x108fc0,8),
    (0x109000,6), (0x10cf10,30), (0x10d000,1), (0x10e000,1), (0x10f000,2),
    (0x110000,5), (0x111000,3), (0x111ff8,2), (0x112fc0,8), (0x113000,6), (0x116f50,22), (0x200000,58),
    (0x4001e0,1), (0x600200,14)])

-- Share the reset snapshot before checking it. Subsequent byte walks
-- revisit every wiped word, including after B returns from its wrapper.
private def shareResetB (x : XSt) (settle : Bool) : {y // y = x} :=
  let code := if settle then [(0x100520,47),(0x117620,198)] else []
  shareState x (code ++ [(0x10cf00,1), (0x116f00,1), (0x100220,62), (0x100508,3), (0x100d90,5), (0x101000,14), (0x101070,8), (0x1010c0,2),
    (0x103000,1), (0x104000,1), (0x105000,1), (0x109000,1), (0x109028,1), (0x113028,1),
    (0x10d000,1), (0x10e000,1), (0x10f000,2), (0x110000,5),
    (0x111000,3), (0x111ff8,2), (0x112fc0,8), (0x113000,2),
    (0x116f50,22), (0x200000,58), (0x4001e0,1), (0x600200,14), (0x107000,1024)])

#print axioms shareResetB
#print axioms shareDispatch

section ExitRow
open BootSerialReturn BootSerialAccess

private def checkExitFrame (e : ServicePlatformIntRun.Event) (s : XSt) (sp : Nat) : IO Unit := do
  let k := e.kernel s
  unless e.trap.cs == 8 && e.trap.ss == 0x10 && 8*e.trap.rsp0 == sp+56 &&
      BootByteWalk.word e.ram 0x1010c4 == sp+56 do throw (IO.userError "wrong exit selectors or TSS")
  unless e.trap.rip == 0x100239 && FormLang.Sys.X86Trap.cpl e.trap == 0 &&
      8*e.trap.rsp == sp && k.r RSP == sp && !BootInterrupt.decision k false do
    throw (IO.userError "wrong exit common entry or decision")
  let flags := 0x202 + s.cf.toNat + 64*s.zf.toNat + 1024*s.df.toNat
  for w in [129, 0, 0x200044, 0x23, flags, 0x205000, 0x1b], i in [:7] do
    unless k.m.mem (sp+8*i) == w && (BootGate.project s e.trap).m.mem (sp+8*i) == w do
      throw (IO.userError s!"wrong exit frame word {i}")
  unless BootInterrupt.regs.length == 15 do throw (IO.userError "wrong exit GPR count")
  for r in BootInterrupt.regs do
    unless e.trap.gpr r == s.r r && k.r r == s.r r do throw (IO.userError s!"exit changed GPR {r}")

-- Replay the common prefix once, then run the production guards on short suffixes.
open ServicePlatformDoneStep (run) in
private theorem doneAppend (lsr : Nat → Nat) (k i : Nat) (s : BootSerialReturn.S) :
    run lsr (k+i) s = (run lsr k s).bind (run lsr i) := by
  induction k generalizing s with
  | zero => simp [run]
  | succ k ih =>
    simp only [Nat.succ_add, run, Option.bind_assoc]
    exact congrArg (Option.bind (ServicePlatformDoneStep.step lsr s)) (funext ih)

open ServicePlatformDoneStep (run) in
private def doneWindow (lsr : Nat → Nat) (k : Nat) (s : BootSerialReturn.S) :
    {p : Nat → Option BootSerialReturn.S × Option BootSerialReturn.S // ∀ i,
      p i = (ServicePlatformDoneStop.attempt lsr (k+i) s,
             ServicePlatformDoneCuts.attempt lsr (k+i) s)} :=
  let r := run lsr k s
  ⟨fun i => (r.bind (ServicePlatformDoneStop.attempt lsr i),
             r.bind (ServicePlatformDoneCuts.attempt lsr i)), by
    intro i
    unfold ServicePlatformDoneStop.attempt ServicePlatformDoneCuts.attempt
    rw [doneAppend]
    cases h : run lsr k s <;> simp [r, h]⟩

private def checkPlan (label : String) (lsr : Nat → Nat) (reads a b out : Nat) : IO Unit := do
  let plan := ServicePlatformSerialPlan.plan lsr
  let actual := plan reads
  unless actual == some (reads,a,b,out) do
    throw (IO.userError s!"{label}: expected UART plan {repr (reads,a,b,out)}, got {repr actual}")
  if (plan (reads-1)).isSome then
    throw (IO.userError s!"{label}: UART plan accepted {reads-1} reads")

-- Only the two returned rows and replay CPU feed start, not DMA replies.
-- The last step models fallthrough if the debug OUT did not stop execution.
private def checkDone (a b : BootSerialReturn.S) (w : XSt) (lsr : Nat → Nat)
    (period : Nat) (controls : Bool) (charges : Option (Nat × Nat)) : IO Unit := do
  let x := (shareState w [(0x101030,8),(0x100d90,5),(0x116f48,1)]).val
  let s := ServicePlatformDoneLive.start ⟨a,b,x,[]⟩
  let n := 174 + 45*period
  let attempt := ServicePlatformDoneCuts.attempt
  let stop := ServicePlatformDoneStop.attempt
  let window := (doneWindow lsr (n-2) s).val
  if (window 0).1.isSome then throw (IO.userError s!"OUT accepted {n-2}")
  let (out, early) := window 1
  let some u := out | throw (IO.userError s!"OUT refused {n-1} steps")
  if early.isSome then throw (IO.userError s!"DONE accepted {n-1}")
  let (late, halt) := window 2
  if late.isSome then throw (IO.userError s!"OUT accepted {n}")
  let some t := halt | throw (IO.userError s!"DONE refused {n} steps")
  let expected := Receipt.line 0x201000 1 42 ++ Receipt.line 0x202000 1 255 ++ Receipt.banner true
  unless s.pc == 0x101044 && t.pc == 0x10106b && t.reads == 119*period &&
      t.log.length == t.reads + 120 && ServicePortLog.writes t.log == expected do
    throw (IO.userError s!"wrong DONE stream or endpoint at {t.pc}, {t.reads} reads")
  let some (.wr 0xf4 v) := t.log.getLast? | throw (IO.userError "missing debug OUT")
  unless v == 16 && 2*v+1 == 33 do throw (IO.userError "wrong debug status")
  unless u.log == t.log && u.reads == t.reads do throw (IO.userError "HLT changed OUT trace")
  if (window 3).2.isSome then throw (IO.userError s!"DONE accepted {n+1}")
  checkPlan s!"period {period}" lsr (119*period) (715+156*period) (716+156*period) (173+45*period)
  if controls && period == 1 then
    let some (ca,cb) := charges | throw (IO.userError "missing live handler charges")
    let some (reads,ra,rb,rout) := ServicePlatformSerialPlan.plan lsr u.reads
      | throw (IO.userError "missing live UART plan")
    let total := ca + cb + (n-1)
    unless reads == u.reads && ca == 12627 + ra && cb == 12627 + rb && rout == n-1 &&
        total == 26858 + 3*u.reads && total == 27215 do
      throw (IO.userError s!"wrong live prices {ca}, {cb}, OUT {n-1}, total {total}")
    IO.println s!"PASS: paid handlers {ca} + {cb} + DONE through OUT {n-1} = {total}, {u.reads} reads"
  if controls then
    let d := 17
    let burst := ServicePlatformSerialLate.stream d
    checkPlan s!"delay {d}" (burst 119) (d+119) (871+3*d) 872 218
    if (ServicePlatformSerialPlan.plan (burst 118) (d+150)).isSome then
      throw (IO.userError s!"UART plan accepted only 118 ready reads after delay {d}")
    if (stop lsr 0 {u with log := [.wr 0xf4 17]}).isSome then
      throw (IO.userError "OUT accepted wrong debug value")
    if (attempt (fun _ => 0) n s).isSome then throw (IO.userError "busy DONE completed")
    -- Both mutations target byte 4 of an aligned little-endian word.
    let flip := fun base : Nat =>
      let mem := fun j => if j == base then x.m.mem j ^^^ 2^32 else x.m.mem j
      {s with x := {x with m := {x.m with mem := mem}}}
    if (attempt lsr n (flip 0x101040)).isSome then throw (IO.userError "accepted changed DONE opcode")
    let some bad := attempt lsr n (flip 0x100d90) | throw (IO.userError "changed banner failed to run")
    if ServicePortLog.writes bad.log == expected then throw (IO.userError "ignored changed banner")
  IO.println s!"PASS: DONE {n} steps, {t.reads} total reads, banner, OUT 0xf4=16 at {n-1} steps, status 33, modeled HLT fallthrough"

#print axioms shareState
#print axioms ServicePlatformDoneLive.start
#print axioms ServicePlatformDoneCuts.exact_run
#print axioms ServicePlatformDoneStop.exact_run
#print axioms doneWindow
#print axioms ServicePlatformSerialPlan.plan
#print axioms ServicePlatformSerialLate.stream
#print axioms checkPlan
#print axioms checkDone

-- Materialize each proved-equal view once, not on every byte fetch.
private def handlerBytes (m : BootByteWalk.Bytes) : IO BootByteWalk.Bytes := do
  let ranges := [(0x100223,237), (0x100383,138), (0x10050b,22), (0x101010,52)]
  ranges.foldlM (fun ram (a,n) => pure (shareRange ram a n).val) m

private def checkHandlerFrame (x : XSt) (s : BootSerialReturn.S) : IO Unit := do
  let sp := x.r RSP
  unless s.x.r RSP + 128 == sp && s.x.m.mem (s.x.r RSP) == 0x100295 &&
      s.x.r 0 == x.m.cr3 && s.x.m.cr3 == x.m.cr3 && !s.x.df do
    throw (IO.userError "wrong handler stack, CALL return, CR3 or DF")
  for r in BootInterrupt.regs, k in [:15] do
    unless s.x.m.mem (sp - 8*(k+1)) == x.r r do
      throw (IO.userError s!"wrong handler save for register {r}")

#print axioms ServicePlatformFrontStep.entered
#print axioms ServicePlatformRouteStep.handler
#print axioms checkHandlerFrame

open ServicePlatformResetStep in
private def checkResetCall (job controls : Bool) (m : BootByteWalk.Bytes)
    (t : BootSerialReturn.S) : IO XSt := do
  let some u := enter m t | throw (IO.userError "reset CALL refused")
  let sp := u.r RSP
  let base := BootTraceSample.physical job
  unless sp + 24 == t.x.r RSP && u.m.mem sp == 0x100521 && u.m.mem (sp+16) == 0x100307 &&
      u.r 6 == 1024 && u.r 7 == base / 8 && u.r 2 == 0 do
    throw (IO.userError "wrong reset stack, count, pointer or charge")
  if controls then
    let vector := ServicePlatformStep.put t.x (t.x.r RSP + 120) 128
    if (enter m {t with x := vector}).isSome || (enter m {t with pc := t.pc+1}).isSome then
      throw (IO.userError "reset accepted yield vector or wrong row return PC")
    -- XOR clears incoming RDX. Inject charge immediately before TEST instead.
    let some s := run m 7 t | throw (IO.userError "classification refused")
    let charged := {s with x := s.x.set 2 1}
    let some alt := run m 2 charged | throw (IO.userError "charge branch refused")
    unless s.pc == 0x1002fd && alt.pc == 0x100310 && (run m 8 charged).isNone do
      throw (IO.userError "nonzero charge did not leave reset path")
    for a in [0x100302,0x10050b,0x10050f,0x100513,0x100517,0x10051c,0x10051d] do
      let bad := fun j => if j == a then m j ^^^ 1 else m j
      if (enter bad t).isSome then throw (IO.userError s!"reset accepted corrupt byte at {a}")
  return u

#print axioms ServicePlatformResetStep.entered
#print axioms ServicePlatformExitReplay.linked_eq
#print axioms checkResetCall

-- Share only the reset result. The old projection skips settlement and
-- starts dispatch from y, not from the result of the new execution.
open BootCallSite (service) in
private def resetSnapshot (i : Bool) (u : XSt) :
    {v : Option (Int × XSt) × Option XSt //
      v.1 = Carve.Low.run 11283 Scrub.reset 0 u ∧ v.2 = ServicePlatformExitReplay.body i u} :=
  let reset := Carve.Low.run 11283 Scrub.reset 0 u
  let projected : Option XSt := do
    let (p,y) ← reset
    guard (p = 28)
    let .ret ← fetchX Scrub.reset p | none
    guard (y.m.mem (y.r RSP) = 0x100521)
    guard (ServiceLifecycle.route y.m.mem (y.r 3) = some i)
    ServicePlatformYieldStep.runTo (if i then 21 else 22)
      (if i then service.donePC else service.resumePC) (ServiceDispatch.stage y)
  ⟨(reset,projected), rfl,rfl⟩

#print axioms resetSnapshot

-- Carry a proof of cumulative fuel without replaying earlier checkpoints.
open BootSerialReturn (S) in
open ServicePlatformHandlerRun (run trans) in
private def advance (step : S → Option S) (start : S)
    (prev : {p : S × Nat // run step p.2 start = some p.1}) (n : Nat) :
    Option {p : S × Nat // run step p.2 start = some p.1} :=
  match h : run step n prev.val.1 with
  | none => none
  | some t => some ⟨(t,prev.val.2+n), trans prev.property h⟩

#print axioms advance

-- Continue the live ledger, not the independent reset projection used below.
private def checkRetire (job : Bool) (lsr : Nat → Nat) (m : BootByteWalk.Bytes)
    (start : BootSerialReturn.S)
    (settled : {p : BootSerialReturn.S × Nat // ServicePlatformSettleRun.run lsr m p.2 start = some p.1}) :
    IO (BootSerialReturn.S × Nat) := do
  let stop := settled.val.1
  let next := advance (ServicePlatformSettleDispatchRun.step lsr m) start
  let run := ServicePlatformSettleDispatchRun.run lsr m
  let own := if job then 0x113000 else 0x109000
  let peer := if job then 0x109000 else 0x113000
  let pick := if job then 0 else peer
  let sp := if job then 0x116f50 else 0x10cf50
  let pc := if job then 0x101044 else 0x100337
  let k := 7 + Dispatch.ticks (stop.x.m.mem peer) + 6
  let some issuedRun := next ⟨settled.val, ServicePlatformSettleDispatchRun.extend settled.property⟩ 5 | throw (IO.userError "dispatch CALL refused")
  let issued := issuedRun.val.1
  unless issued.pc == 0x100640 && issued.x.r RSP == sp-8 && issued.x.m.mem (sp-8) == 0x100326 &&
      stop.x.m.mem peer == pick && k == (if job then 21 else 22) do
    throw (IO.userError "wrong dispatch entry or fuel")
  let some retRun := next issuedRun k | throw (IO.userError "dispatch body refused")
  let some backRun := next retRun 1 | throw (IO.userError "dispatch RET refused")
  let back := backRun.val.1
  let some branchRun := next backRun 2 | throw (IO.userError "dispatch reload/test refused")
  let branch := branchRun.val.1
  let some outRun := next branchRun 1 | throw (IO.userError "dispatch branch refused")
  let out := outRun.val.1
  let fuel := outRun.val.2 - settled.val.2
  let w := out.x
  unless back.pc == 0x100326 && back.x.r RSP == sp && branch.pc == 0x100331 &&
      out.pc == pc && (run 1 out).isNone && out.log == stop.log && out.reads == stop.reads &&
      w.m.cr3 == (if job then 0x10d000 else 0x103000) && w.r RSP == sp &&
      w.m.mem (sp-8) == 0x100326 && w.m.mem own == 0 && w.m.mem peer == pick &&
      w.m.mem BootInterrupt.current == own && w.m.mem 0x101130 == pick && w.r 0 == pick && w.zf == job do
    throw (IO.userError "wrong live retirement or dispatch endpoint")
  for j in [false,true] do
    for i in [:7] do
      let a := 8 * (FormLang.Sys.KBootQuota.addr j + i)
      unless w.m.mem a == stop.x.m.mem a do throw (IO.userError "dispatch changed ledger")
  for a in [0x100310,0x100321,0x100326] do
    let bad := fun b => if b == a then 0 else m b
    if (ServicePlatformSettleDispatchRun.run lsr bad fuel stop).isSome then
      throw (IO.userError s!"accepted broken dispatch instruction {a}")
  let some ready := run 4 stop | throw (IO.userError "dispatch setup refused")
  if ready.pc != 0x100321 || (run (fuel-4) {ready with pc := 0x100326}).isSome ||
      (run 1 {issued with x := ServicePlatformStep.put issued.x issued.pc 0}).isSome then
    throw (IO.userError "accepted skipped CALL or broken dispatch target")
  IO.println s!"PASS: live retirement job {job.toNat}, {fuel} steps, ledger, selection, controls"
  return outRun.val

#print axioms checkRetire

open ServicePlatformSettleABI in
private def checkSettle (job : Bool) (lsr : Nat → Nat) (m : BootByteWalk.Bytes)
    (t : BootSerialReturn.S) (entry : XSt) (rowFuel : Nat) : IO (BootSerialReturn.S × Nat) := do
  let (reset,projected) := (resetSnapshot job entry).val
  let some (28,y) := reset | throw (IO.userError "settlement reset refused")
  let some .ret := fetchX Scrub.reset 28 | throw (IO.userError "missing reset RET")
  let pc := y.m.mem (y.r RSP)
  unless pc == 0x100521 && y.r RSP == slot job do throw (IO.userError "wrong reset return")
  let base := BootTraceSample.physical job
  let x := (shareState (ServicePlatformInitABI.back y) [(base,1024),(0x600200,14),
    (0x101000,2),(slot job - 48,9),(finishTarget job,196),(0x100640,11)]).val
  let start := ServicePlatformSettleStep.atPC t x pc
  let m := (shareRange m 0x100521 284).val
  let m := (shareRange m 0x100310 41).val
  let next := advance (ServicePlatformSettleRun.step lsr m) start
  let run := ServicePlatformSettleRun.run lsr m
  let own := if job then 0x113000 else 0x109000
  let peer := if job then 0x109000 else 0x113000
  let row := fun i => 8 * FormLang.Sys.KBootQuota.addr i
  let quota := fun (z : XSt) => (List.range 7).map (fun i => z.m.mem (row job + 8*i))
  let some scanRun := next ⟨(start,0), rfl⟩ 3 | throw (IO.userError "scan setup refused")
  let scan := scanRun.val.1
  unless scan.pc == 0x10052c && scan.x.r 7 == base && scan.x.r 1 == 1024 && !scan.x.df do
    throw (IO.userError "wrong scan start")
  -- Keep actual loop checkpoints for the three failing JNE controls.
  let some midRun := next scanRun 512 | throw (IO.userError "first half refused")
  let mid := midRun.val.1
  let some lastRun := next midRun 511 | throw (IO.userError "second half refused")
  let last := lastRun.val.1
  let some cleanRun := next lastRun 1 | throw (IO.userError "last comparison refused")
  let clean := cleanRun.val.1
  unless clean.pc == 0x10052f && clean.x.zf && clean.x.r 1 == 0 && clean.x.r 7 == base+8192 do
    throw (IO.userError "incomplete scan")
  let some callRun := next cleanRun (if job then 10 else 8) | throw (IO.userError "finish CALL refused")
  let call := callRun.val.1
  unless call.pc == finishTarget job && call.x.m.mem (slot job) == finishPC job &&
      quota call.x == [257,2,0,2,0,0,0] do throw (IO.userError "wrong finish entry")
  let some paidRun := next callRun 141 | throw (IO.userError "finish refused")
  let paid := paidRun.val.1
  unless paid.pc == finishPC job && paid.x.r 0 == 1 && quota paid.x == [257,0,1,0,0,0,0] do
    throw (IO.userError "finish did not settle live quota")
  let some staleRun := next paidRun 74 | throw (IO.userError "stale reserve refused")
  let stale := staleRun.val.1
  unless stale.pc == stalePC job && stale.x.r 0 == 0 && stale.x.m.mem (slot job) == stale.pc &&
      quota stale.x == quota paid.x do throw (IO.userError "stale reserve changed quota")
  let some stopRun := next staleRun (if job then 7 else 8) | throw (IO.userError "settlement RET refused")
  let stop := stopRun.val.1
  let z := stop.x
  unless stop.pc == 0x100310 && (run 1 stop).isNone && stop.reads == t.reads && stop.log == t.log &&
      z.r RSP == slot job + 24 && z.r 3 == own && z.r 7 == own && z.r 6 == peer && z.r 2 == 0 &&
      quota z == quota paid.x do throw (IO.userError "wrong settlement endpoint")
  for i in [:1024] do
    unless z.m.mem (base+8*i) == 0 do throw (IO.userError s!"settlement revived word {i}")
  for (a,n) in [(peer,1),(row (!job),7),(0x101000,2)] do
    for i in [:n] do
      unless z.m.mem (a+8*i) == x.m.mem (a+8*i) do throw (IO.userError "changed peer or charge")
  for (i,s) in [(0,scan),(512,mid),(1023,last)] do
    let dirty := {s with x := ServicePlatformStep.put s.x (base+8*i) 1}
    let some fail := run 2 dirty | throw (IO.userError "dirty scan refused before JNE")
    unless fail.pc == 0x101050 && fail.x.r 1 == 1023-i && fail.x.r 7 == base+8*(i+1) do
      throw (IO.userError s!"missed dirty word {i}")
  let bad := fun a => if a == scan.pc then 0 else m a
  if (ServicePlatformSettleRun.run lsr bad 1 scan).isSome ||
      (run 1 {call with x := ServicePlatformStep.put call.x call.pc 0}).isSome then
    throw (IO.userError "accepted damaged scan or live finish opcode")
  IO.println s!"PASS: settlement job {job.toNat}, {stopRun.val.2} steps, scan, finish, stale reserve, RET, controls"
  if projected.isNone then throw (IO.userError "projected dispatch refused")
  let (out,suffix) ← checkRetire job lsr m start stopRun
  for i in [false,true] do
    let actual := (List.range 7).map (fun k => out.x.m.mem (row i + 8*k))
    let expected := if i && !job then [257,2,0,2,0,0,0] else [257,0,1,0,0,0,0]
    unless actual == expected do throw (IO.userError s!"after {job}, quota {i}: {actual}")
  -- Front, status-one guard, row, reset CALL, lowered scrub plus RET, linked suffix.
  return (out, 28 + 11 + rowFuel + 15 + (11283 + 1) + suffix)

#print axioms checkSettle

-- The cold ready fixture carries the actual dispatch CPUs through both settlements.
private def checkShutdownB (e : ServicePlatformIntRun.Event) (cpu : XSt)
    (controls : Bool) (period : Nat) (rowA : BootSerialReturn.S × Option Nat) : IO Unit := do
  let x := ServicePlatformExitWarm.irqAt true (e.kernel cpu)
  let m ← handlerBytes e.ram
  let some s := ServicePlatformRouteStep.handler m x
    | throw (IO.userError "B exit guard refused")
  checkHandlerFrame x s
  unless s.pc == 0x1003cc && !s.x.cf && !s.x.zf do
    throw (IO.userError "wrong B row entry PC or flags")
  let lsr := fun i : Nat => if (i+1) % period == 0 then 0x20 else 0
  let readsA := rowA.1.reads
  let poll := fun j => lsr (readsA+j)
  -- ff executes one more hexadecimal adjustment than 2a.
  let n := if period == 1 then 872 else 1028
  let some t := ServicePlatformExitFuel.attempt poll m n s
    | throw (IO.userError s!"B row refused {n} steps")
  unless t.pc == outer.ra && t.reads == 52*period && t.log.length == t.reads + 52 &&
      ServicePortLog.writes t.log == Receipt.line 0x202000 1 255 do
    throw (IO.userError s!"wrong B row at {n} steps")
  for fuel in [n-1,n+1] do
    if (ServicePlatformExitFuel.attempt poll m fuel s).isSome then throw (IO.userError s!"B row accepted {fuel}")
  if controls && (ServicePlatformExitFuel.attempt (fun _ => 0) m n s).isSome then
    throw (IO.userError "busy B row returned")
  let entry ← checkResetCall true controls m t
  let selected ← if controls && period == 1 then
      let (out,cost) ← checkSettle true poll m t entry n
      pure (some (out.x,some cost))
    else pure ((ServicePlatformExitReplay.linked true m t).map fun w => (w,none))
  let some (w,charge) := selected | throw (IO.userError "B reset or dispatch refused")
  unless w.m.cr3 == 0x10d000 && w.r RSP == 0x116f50 && w.m.mem 0x116f48 == 0x100326 &&
      w.m.mem 0x109000 == 0 && w.m.mem 0x113000 == 0 && w.m.mem BootInterrupt.current == 0x113000 &&
      w.m.mem 0x101130 == 0 && w.r 0 == 0 && w.zf && BootCallSite.service.donePC == 0x101044 do
    throw (IO.userError "wrong B retirement, root, return or DONE selection")
  for base in [0x107000,0x111000] do
    for i in [:1024] do
      unless w.m.mem (base + 8*i) == 0 do throw (IO.userError s!"uncleared word {base + 8*i}")
  for a in [0x109028,0x10cf00,0x113028,0x116f00] do
    unless w.m.mem a == BootByteWalk.word e.ram a do throw (IO.userError s!"B reset changed {a}")
  IO.println s!"PASS: stepped B 1/255 row, {n} steps, {t.reads} reads after {readsA}, both wiped, DONE"
  checkDone rowA.1 t w lsr period controls (rowA.2.bind fun ca => charge.map fun cb => (ca,cb))

#print axioms checkShutdownB

open BootByteWalk (Bytes word) in
private def checkExitB (b : ServicePlatformFirstResume.Output) (guest cpu : XSt) (ip : Nat)
    (m : Bytes) (controls : Bool) (period : Nat) (rowA : BootSerialReturn.S × Option Nat) : IO Unit := do
  let ranges := [(0x1010ae,10), (0x1010c4,8), (0x102810,16), (0x100232,8), (0x10f000,8)]
  let m ← ranges.foldlM (fun ram (a,n) => pure (shareRange ram a n).val) m
  let some e := ServicePlatformExitRun.deliverAt true b.user cpu ip m id
    | throw (IO.userError "B exit delivery refused")
  checkExitFrame e cpu 0x116fc8
  for r in saved do
    unless e.trap.gpr r == guest.r r do throw (IO.userError s!"B exit lost restored register {r}")
  unless word e.ram BootInterrupt.current == 0x113000 && word e.ram 0x113000 == 0x113000 &&
      word e.ram 0x111000 == 1 && word e.ram 0x111008 == 255 && word e.ram 0x109000 == 0 do
    throw (IO.userError "B exit lost answer or token state")
  for i in [:1024] do
    unless word e.ram (0x107000 + 8*i) == 0 do throw (IO.userError s!"B exit revived A word {i}")
  IO.println "PASS: B INT 129 common entry, TSS, selectors, frame, GPRs, answer and A scrub"
  checkShutdownB e cpu controls period rowA
  if !controls then return
  let deliver := ServicePlatformExitRun.deliverAt true b.user cpu
  if (deliver (ip+2) m id).isSome then throw (IO.userError "B exit advanced twice")
  for a in [0x1010c4, 0x102815, 0x100232, 0x10f000] do
    let bad := fun j => if j == a then m j ^^^ 1 else m j
    if (deliver ip bad id).isSome then throw (IO.userError s!"B exit accepted mutation at {a}")
  IO.println "PASS: B exit PC, TSS, descriptor, opcode and low mapping controls"

#print axioms ServicePlatformExitRun.deliverAt
#print axioms checkExitB

open ServicePlatformInvokeFuel (attempt) in
open ServicePlatformInvokeExit (finish store) in
open BootByteWalk (Bytes word) in
private def checkInvokeB (resume : ServicePlatformFirstResume.Output) (guest : XSt) (ram : Bytes) (controls : Bool) (period : Nat) (rowA : BootSerialReturn.S × Option Nat) : IO Unit := do
  let ranges := [(0x200000,464), (0x111000,24), (0x112fc0,64),
    (0x10d000,8), (0x10e000,8), (0x10f008,8), (0x110000,40)]
  let ram ← ranges.foldlM (fun m (a,n) => pure (shareRange m a n).val) ram
  let some (pc,z,b) := attempt 62 0x200050 guest ram | throw (IO.userError "B wrapper refused")
  unless pc == 0x200039 && z.r RSP == 0x205000 && word b 0x112ff8 == pc &&
      z.r 0 == 1 && z.r 2 == 255 do throw (IO.userError "wrong B return or result registers")
  for r in saved, i in [:6] do
    unless word b (0x112ff0 - 8*i) == guest.r r && z.r r == guest.r r do
      throw (IO.userError s!"wrong B saved slot or restored register {r}")
  let some (q,_,first) := store pc z b | throw (IO.userError "B first store refused")
  unless q == 0x20003d && word b 0x111000 == 0 && word first 0x111000 == 1 &&
      word first 0x111008 == word b 0x111008 && word first 0x111008 != 255 &&
      word first 0x110010 == (word ram 0x110010 ||| 0x40) do
    throw (IO.userError "wrong B intermediate status or dirty bit")
  let some (next,cpu,out) := finish pc z b | throw (IO.userError "B exit refused")
  unless next == 0x200044 && word out 0x111000 == 1 && word out 0x111008 == 255 &&
      word out 0x110010 == word first 0x110010 do throw (IO.userError "wrong B exit or result")
  for i in [:1024] do
    unless word out (0x107000 + 8*i) == 0 do throw (IO.userError s!"B wrapper revived A word {i}")
  unless word out 0x109000 == 0 && word out 0x101000 == 2 && word out 0x101008 == 2 do
    throw (IO.userError "B wrapper lost retirement or paid ledger")
  checkExitB resume guest cpu next out controls period rowA
  IO.println "PASS: B wrapper saves, RET, ordered 1/255 stores, INT 129 decode, scrub and ledger"
  if !controls then return
  for k in [61,63] do
    if (attempt k 0x200050 guest ram).isSome then throw (IO.userError s!"B accepted fuel {k}")
  let broken := fun a => if a == 0x200050 then 0xff else ram a
  let denied := fun a => if a == 0x110020 then ram a &&& 0xfd else ram a
  for m in [broken, denied] do
    if (attempt 62 0x200050 guest m).isSome then throw (IO.userError "B accepted opcode or stack fault")
  let ro := fun a => if a == 0x110010 then b a &&& 0xfd else b a
  let wrong := fun a => if a == 0x200043 then 128 else b a
  if (finish pc z ro).isSome || (finish pc z wrong).isSome then
    throw (IO.userError "B accepted read-only data or wrong exit vector")
  IO.println "PASS: B wrapper fuel, opcode, stack, data and exit vector controls"

#print axioms checkInvokeB

open ServicePlatformShimStep (finishJob beginJob) in
open BootByteWalk (word) in
open ServicePlatformFirstWrites (put) in
private def checkTranslatedB (out : ServicePlatformFirstResume.Output) (post : BootByteWalk.Bytes)
    (controls : Bool) (period : Nat) (rowA : BootSerialReturn.S × Option Nat) : IO Unit := do
  -- B uses data slot 2 and stack slot 4 in its own leaf table.
  let ranges := [(0x10d000,8), (0x10e000,8), (0x10f008,8), (0x110000,40),
    (0x111000,24), (0x200000,80)]
  let post ← ranges.foldlM (fun m (a,n) => pure (shareRange m a n).val) post
  let some (guest,ram) := finishJob .b out (.load 7 0) 4 post
    | throw (IO.userError "B shim failed before guest entry")
  unless guest.r 7 == 0 && guest.r 6 == Placement.cursor .b && guest.r 2 == 1 &&
      guest.r 1 == 1 && guest.r RSP == 0x204ff8 && guest.r GP == 0 do
    throw (IO.userError "wrong B guest registers")
  unless word ram 0x112ff8 == 0x200039 && ram 0x112ff7 == post 0x112ff7 &&
      word ram 0x110020 == (word post 0x110020 ||| 0x60) &&
      word ram 0x110010 == (word post 0x110010 ||| 0x20) do
    throw (IO.userError "wrong B CALL store or page marks")
  for i in [:1024] do
    unless word ram (0x107000 + 8*i) == 0 do throw (IO.userError s!"B shim revived A word {i}")
  unless word ram 0x109000 == 0 && word ram 0x101000 == 2 && word ram 0x101008 == 2 do
    throw (IO.userError "B shim lost retirement or paid ledger")
  checkInvokeB out guest ram controls period rowA
  if (finishJob .b out (.load 7 0) 5 post).isSome then
    throw (IO.userError "B accepted wrong LOAD length")
  let some (_,first,_) := beginJob .b out (.load 7 0) 4 (put post 0x111000 42)
    | throw (IO.userError "B refused changed operand")
  unless first.r 7 == 42 do throw (IO.userError "B ignored changed operand")
  let noData := fun a => if a == 0x110010 then post a &&& 0xfb else post a
  if (beginJob .b out (.load 7 0) 4 noData).isSome then
    throw (IO.userError "B read supervisor data")
  if (finishJob .b out (.load 7 0) 4 (put post 0x111010 257)).isSome then
    throw (IO.userError "B accepted gas 257")
  let broken := fun a => if a == 0x200006 then 0xff else post a
  if (finishJob .b out (.load 7 0) 4 broken).isSome then
    throw (IO.userError "B accepted corrupt second opcode")
  for mask in [0xfb, 0xfd] do
    let blocked := fun a => if a == 0x110020 then post a &&& mask else post a
    if (finishJob .b out (.load 7 0) 4 blocked).isSome then
      throw (IO.userError "B wrote protected stack")
  IO.println "PASS: delayed B translated header, CALL, page marks, scrub, ledger and controls"

#print axioms shareRange
#print axioms ServicePlatformShimStep.finishJob
#print axioms checkTranslatedB

open ServicePlatformPeerResume in
open BootByteWalk (word) in
open ServicePlatformFirstWrites (put) in
private def checkContinue (w : XSt) (scratch : FormLang.Sys.X86Trap.St) (controls : Bool) (period : Nat) (rowA : BootSerialReturn.S × Option Nat) : IO Unit := do
  let some out := runAt true w scratch | throw (IO.userError "delayed B refused")
  let u := out.user
  unless out.cpu.r 0 == 0x113000 && word out.ram BootInterrupt.current == 0x113000 &&
      out.cpu.m.cr3 == 0x10d000 && out.cpu.r RSP == 0x116f50 &&
      word out.ram 0x1010c4 == 0x117000 && 8*u.rsp0 == 0x117000 &&
      u.rip == 0x200002 && u.cs == 0x23 && u.rflags == 0x202 &&
      8*u.rsp == 0x205000 && u.ss == 0x1b && FormLang.Sys.X86Trap.cpl u == 3 &&
      u.gpr 12 == Placement.dataVA .b do
    throw (IO.userError "wrong delayed B publication, stack or user return")
  for r in BootInterrupt.regs.reverse, i in [:15] do
    unless u.gpr r == w.m.mem (0x116f50 + 8*i) do
      throw (IO.userError s!"wrong delayed B GPR {r}")
  let some (.load 7 0, 4, post) := ServicePlatformRejoinFetch.fetch out
    | throw (IO.userError "wrong delayed B instruction")
  for i in [:1024] do
    unless word post (0x107000 + 8*i) == 0 do throw (IO.userError s!"A word {i} revived")
  for (base,n) in [(0x111000,1), (0x111ff8,2), (0x112ff8,1), (0x116f50,22),
      (0x101000,2), (0x4001e0,1), (0x600200,14)] do
    for i in [:n] do
      let a := base + 8*i
      unless word post a == w.m.mem a do throw (IO.userError s!"B return changed {a}")
  unless word post 0x109000 == 0 && word post 0x101000 == 2 && word post 0x101008 == 2 do
    throw (IO.userError "B return lost retirement or paid ledger")
  checkTranslatedB out post controls period rowA
  let m := ServicePlatformInitBytes.byte w
  if (beginJobAt true (w.set 0 0x109000) m).isSome ||
      (beginJobAt true w (put m 0x113008 0x103000)).isSome then
    throw (IO.userError "B accepted stale selection or root")
  if (runAt true (ServicePlatformStep.put w 0x116fd8 (2^48)) scratch).isSome then
    throw (IO.userError "B accepted noncanonical delayed RIP")
  let denied := fun a => if a == 0x110000 then out.ram a &&& 0xfb else out.ram a
  let corrupt := fun a => if a == 0x200002 then 0xff else out.ram a
  for ram in [denied, corrupt] do
    if (ServicePlatformRejoinFetch.fetch { out with ram := ram }).isSome then
      throw (IO.userError "B decoded denied text or corrupt opcode")
  IO.println "PASS: post-reset B delayed return, saved GPRs, translated LOAD, scrub, ledger and controls"

#print axioms checkContinue

-- Modeled word execution only, not physical hardware or the quota hook.
private def checkExitReplay (t : BootSerialReturn.S) (m : BootByteWalk.Bytes)
    (scratch : FormLang.Sys.X86Trap.St) (warm : Bool) (period n : Nat) : IO Unit := do
  let entry ← checkResetCall false warm m t
  let selected ← if !warm && period == 1 then
      let (out,cost) ← checkSettle false (fun _ => 0x20) m t entry n
      pure (some (out.x,some cost))
    else pure ((ServicePlatformExitReplay.linked false m t).map fun w => (w,none))
  let some (w,charge) := selected | throw (IO.userError "A reset or dispatch refused")
  let w := (shareResetB w (!warm && period == 1)).val
  -- Reset's fifth push saves R14 inside mutable stack scratch, not in the frame.
  let some (pc, pre) := Carve.Low.run 4 Scrub.reset 0 entry | throw (IO.userError "reset saves refused")
  let some (_, saved) := Carve.Low.run 1 Scrub.reset pc pre | throw (IO.userError "reset R14 save refused")
  let old := BootByteWalk.word m 0x10cf10
  unless entry.m.mem 0x10cf10 == old && pre.m.mem 0x10cf10 == old &&
      pre.r RSP == 0x10cf18 && saved.r RSP == 0x10cf10 &&
      saved.m.mem 0x10cf10 == entry.r 14 && w.m.mem 0x10cf10 == saved.m.mem 0x10cf10 do
    throw (IO.userError "wrong reset R14 spill")
  if warm then
    unless w.m.mem 0x10cf10 == old do throw (IO.userError "warm reset changed scratch sample")
  else
    unless old == 0xa55a && entry.r 14 == 0x123456780000000f &&
        w.m.mem 0x10cf00 == 0xcafe && w.m.mem 0x109028 == 0x5aa5 do
      throw (IO.userError "wrong cold reset scratch or sentinels")
  unless w.m.cr3 == 0x103000 && w.r RSP == 0x10cf50 && w.m.mem 0x10cf48 == 0x100326 &&
      w.m.mem 0x109000 == 0 && w.m.mem 0x113000 == 0x113000 &&
      w.m.mem BootInterrupt.current == 0x109000 && w.m.mem 0x101130 == 0x113000 &&
      w.r 0 == 0x113000 && !w.zf do
    throw (IO.userError "wrong A retirement, CR3, return or B selection")
  for i in [:1024] do
    unless w.m.mem (0x107000 + 8*i) == 0 do throw (IO.userError s!"uncleared A word {i}")
  for (base,n) in [(0x111000,1), (0x111ff8,2), (0x112ff8,1),
      (BootInterrupt.frame true,22), (0x109028,1), (0x10cf00,1)] do
    for i in [:n] do
      let a := base + 8*i
      unless w.m.mem a == BootByteWalk.word m a do throw (IO.userError s!"A reset changed {a}")
  IO.println "PASS: modeled reset and dispatch, A wiped and dead, B selected, peer frame and sentinels intact"
  checkContinue w scratch (!warm) period (t,charge)

#print axioms ServicePlatformExitReplay.replay
#print axioms checkExitReplay

private def checkRouteControls (m : BootByteWalk.Bytes) (x : XSt) : IO Unit := do
  let put := fun (y : XSt) (a v : Nat) =>
    { y with m := { y.m with mem := fun j => if j == a then v else y.m.mem j } }
  let p := BootTraceSample.physical false
  let sp := x.r RSP
  -- Keep CS valid on the shifted stack so the stack comparison itself fails.
  let shifted := put (x.set RSP (sp-8)) (sp+16) 0x23
  for bad in [shifted, put x (sp+24) 8, put x (x.m.mem BootInterrupt.current + 8) 0,
      put x sp 32] do
    if (ServicePlatformFrontStep.enter m bad).isSome then
      throw (IO.userError "synchronous CALL accepted wrong stack, CS, root or timer")
  let zero := put x p 0
  for bad in [put x (x.r RSP) 128, put x (x.r RSP) 130, put x p 2, put x (p+8) 256, zero] do
    if (ServicePlatformRouteStep.handler m bad).isSome then
      throw (IO.userError "guard accepted invalid vector, status or value")
  let ok := put zero (p+8) 0
  let some s := ServicePlatformRouteStep.handler m ok | throw (IO.userError "guard refused 0/0")
  unless s.pc == 0x1003cc && !s.x.cf && s.x.zf do throw (IO.userError "wrong 0/0 entry")
  for a in [0x100239,0x10023a,0x100240,0x100246,0x10025d,0x100265,0x10026c,0x10026f,
      0x100275,0x100278,0x10027c,0x100282,0x100288,0x100290,0x100291,
      0x100383,0x10039d,0x1003a7,0x1003b5,0x1003bf,0x1003c6] do
    let bad := fun j => if j == a then 0 else m j
    if (ServicePlatformRouteStep.handler bad ok).isSome then
      throw (IO.userError s!"guard accepted corrupt opcode at {a}")
  IO.println "PASS: handler stack, CS, root, timer, CALL, exit guard vector, status, range, zero pair and opcode controls"

#print axioms ServicePlatformRouteStep.replay
#print axioms ServicePlatformRouteStep.guarded
#print axioms checkRouteControls
private def checkExitRow (k : XSt) (m : BootByteWalk.Bytes)
    (scratch : FormLang.Sys.X86Trap.St) (controls : Bool) : IO Unit := do
  let x := ServicePlatformExitWarm.irq k
  let m ← handlerBytes m
  let some s := ServicePlatformRouteStep.handler m x
    | throw (IO.userError "A exit guard refused")
  checkHandlerFrame x s
  unless s.pc == 0x1003cc && !s.x.cf && !s.x.zf do
    throw (IO.userError "wrong A row entry PC or flags")
  for (period,n,reads) in [(1,871,52),(2,1027,104)] do
    let lsr := fun i : Nat => if (i+1) % period == 0 then 0x20 else 0
    let some t := ServicePlatformExitFuel.attempt lsr m n s | throw (IO.userError s!"A row refused {n} steps")
    unless t.pc == outer.ra && t.reads == reads && t.log.length == reads + 52 &&
        ServicePortLog.writes t.log == Receipt.line 0x201000 1 42 do
      throw (IO.userError s!"wrong A row at {n} steps")
    if controls || period == 1 then checkExitReplay t m scratch controls period n
    if controls then
      for fuel in [n-1,n+1] do
        if (ServicePlatformExitFuel.attempt lsr m fuel s).isSome then throw (IO.userError s!"A row accepted {fuel}")
  if controls then
    checkRouteControls m x
    if (ServicePlatformExitFuel.attempt (fun _ => 0) m 1027 s).isSome then throw (IO.userError "busy A row returned")
    for a in [0x1003cc,0x101010,0x101031] do
      let bad := fun j => if j == a then 0 else m j
      if (ServicePlatformExitFuel.attempt (fun _ => 0x20) bad 871 s).isSome then
        throw (IO.userError s!"A row accepted corrupt opcode at {a}")
    IO.println "PASS: stepped A valid row, 871/1027 steps, 52/104 reads, receipt, fuel, busy and opcode controls"

#print axioms ServicePlatformExitFuel.exact_run
#print axioms ServicePlatformExitFuel.unique
#print axioms ServicePlatformExitReport.report
#print axioms checkExitRow
end ExitRow

open ServicePlatformExitRun (deliver) in
open BootByteWalk (Bytes word) in
private def checkExitDelivery (u : FormLang.Sys.X86Trap.St) (s : XSt) (next : Nat)
    (out : Bytes) (controls : Bool) : IO Unit := do
  let ranges := [(0x1010ae,10), (0x1010c4,8), (0x102810,16), (0x100232,8), (0x105000,8)]
  let out ← ranges.foldlM (fun m (a,n) => pure (shareRange m a n).val) out
  let some e := deliver u s next out id | throw (IO.userError "A exit delivery refused")
  checkExitFrame e s 0x10cfc8
  let k := e.kernel s
  unless word e.ram BootInterrupt.current == 0x109000 && word e.ram 0x109000 == 0x109000 &&
      word e.ram 0x107000 == 1 && word e.ram 0x107008 == 42 do
    throw (IO.userError "A exit lost active token or result")
  for (base,n) in [(0x101000,2), (0x4001e0,1), (0x600200,14), (0x109028,1), (0x116f50,22)] do
    for i in [:n] do
      let a := base + 8*i
      unless word e.ram a == word out a do throw (IO.userError s!"A delivery changed {a}")
  checkExitRow k e.ram e.trap controls
  IO.println "PASS: A exit INT 129, common entry, frame, decision, GPRs, token, quota, B and results"
  if !controls then return
  if (deliver u s (next+2) out id).isSome then throw (IO.userError "A exit advanced twice")
  for bad in [{ s with m := { s.m with cr3 := 0x10d000 } },
      { s with m := { s.m with cpl := 0 } }, s.set RSP 0x204ff8] do
    if (deliver u bad next out id).isSome then throw (IO.userError "A exit accepted wrong root/CPL/SP")
  let changes : List (Nat × UInt8) := [(0x1010c4,1), (0x102810,1), (0x102815,0x60)]
    ++ (List.range 8).map (fun i => (0x100232+i, 1))
  for (a,mask) in changes ++ [(0x10023a,1)] do
    let m := fun j => if j == a then out j ^^^ mask else out j
    unless (deliver u s next m id).isSome == (a == 0x10023a) do
      throw (IO.userError s!"wrong A exit mutation outcome at {a}")
  IO.println "PASS: A exit continuation, root/CPL/SP, TSS, gate, DPL, vector and fallthrough controls"

#print axioms checkExitDelivery

open ServicePlatformInvokeStep (run leave fetch step) in
open ServicePlatformInvokeExit (finish store) in
open ServicePlatformFirstWrites (put) in
open BootByteWalk (Bytes word) in
private def checkInvoke (u : FormLang.Sys.X86Trap.St) (guest : XSt) (ram : Bytes) (controls : Bool) : IO Unit := do
  -- Cache post-CALL bytes only. Each instruction still observes subsequent writes.
  let ranges := [(0x200000,450+14), (0x107000,32), (0x108fc0,64),
    (0x103000,8), (0x104000,8), (0x105008,8), (0x106000,40)]
  let ram ← ranges.foldlM (fun m (a,n) => pure (shareRange m a n).val) ram
  let some (pc,y,m) := run 60 0x200050 guest ram | throw (IO.userError "A wrapper refused")
  unless pc == 0x2001c1 && y.r RSP == 0x204ff8 && word m 0x108ff8 == 0x200039 do
    throw (IO.userError "wrong A RET cut")
  for r in saved, i in [:6] do
    unless word m (0x108ff0 - 8*i) == guest.r r && y.r r == guest.r r do
      throw (IO.userError s!"wrong A saved slot or restored register {r}")
  let some (pc2,z,b) := leave pc y m | throw (IO.userError "A RET refused")
  unless pc2 == 0x200039 && z.r RSP == 0x205000 && z.r 0 == 1 && z.r 2 == 42 do
    throw (IO.userError "wrong A return or result registers")
  let some (next,s,out) := finish pc2 z b | throw (IO.userError "A exit refused")
  unless next == 0x200044 && word out 0x107000 == 1 && word out 0x107008 == 42 &&
      word out 0x106008 == (word ram 0x106008 ||| 0x40) do
    throw (IO.userError "wrong A exit PC, result stores or dirty bit")
  for (base,n) in [(0x101000,2), (0x4001e0,1), (0x600200,14), (0x10cf50,22),
      (0x116f50,22), (0x108fc0,1), (0x108ff8,1), (0x111000,1), (0x10cf10,1), (0x109028,1)] do
    for i in [:n] do
      let a := base + 8*i
      unless word out a == word ram a do throw (IO.userError s!"A exit changed protected word {a}")
  checkExitDelivery u s next out controls
  IO.println "PASS: A wrapper saves, RET, ordered result and protected words"
  if !controls then return
  let kernel := { guest with m := { guest.m with cpl := 0 } }
  let broken := fun a => if a == 0x200050 then 0xff else ram a
  if (fetch 0x200050 kernel ram).isSome || (step 0x200050 guest broken).isSome then
    throw (IO.userError "A accepted wrong CPL or wrapper opcode")
  let denied := fun a => if a == 0x106020 then m a &&& 0xfb else m a
  if (leave pc y denied).isSome then throw (IO.userError "A read supervisor return slot")
  let some (alt,_,_) := leave pc y (put m 0x108ff8 0x200040)
    | throw (IO.userError "A refused changed RET slot")
  unless alt == 0x200040 do throw (IO.userError "A ignored changed RET slot")
  let ro := fun a => if a == 0x106008 then b a &&& 0xfd else b a
  if (store pc2 z ro).isSome then throw (IO.userError "A wrote read-only data")
  let some (q,_,first) := store pc2 z b | throw (IO.userError "A first store refused")
  unless q == 0x20003d && word b 0x107000 == 41 && word first 0x107000 == 1 &&
      word first 0x107008 == word b 0x107008 && word first 0x107008 != 42 do
    throw (IO.userError "A missing intermediate status-only store")
  let wrong := fun a => if a == 0x200043 then 128 else b a
  if (finish pc2 z wrong).isSome then throw (IO.userError "A accepted wrong exit vector")
  IO.println "PASS: A CPL, opcode, permissions, changed RET, status-only store and vector controls"

#print axioms checkInvoke
#print axioms ServicePlatformInvokeFast.window_eq

open ServicePlatformPeerResume in
open ServicePlatformShimStep (finish beginAt step) in
open ServicePlatformFirstWrites (put) in
open BootByteWalk (word) in
private def checkRejoin (back : XSt) (scratch : FormLang.Sys.X86Trap.St)
    (controls : Bool) : IO Unit := do
  let some out := runAt false back scratch | throw (IO.userError "A rejoin refused")
  let u := out.user
  unless out.cpu.r 0 == 0x109000 && word out.ram BootInterrupt.current == 0x109000 &&
      out.cpu.m.cr3 == 0x103000 && out.cpu.r RSP == 0x10cf50 &&
      word out.ram 0x1010c4 == 0x10d000 && 8*u.rsp0 == 0x10d000 &&
      u.rip == 0x200002 && u.cs == 0x23 && u.rflags == 0x202 &&
      8*u.rsp == 0x205000 && u.ss == 0x1b && FormLang.Sys.X86Trap.cpl u == 3 do
    throw (IO.userError "wrong A rejoin publication, stack or user return")
  for r in BootInterrupt.regs.reverse, i in [:15] do
    unless u.gpr r == back.m.mem (0x10cf50 + 8*i) do
      throw (IO.userError s!"wrong rejoined A GPR {r}")
  let some (.load 7 0, 4, post) := ServicePlatformRejoinFetch.fetch out
    | throw (IO.userError "wrong A rejoin instruction")
  let ranges := [(0x103000,8), (0x104000,8), (0x105008,8), (0x106000,40),
    (0x107000,24), (0x200000,80)]
  let post ← ranges.foldlM (fun m (a,n) => pure (shareRange m a n).val) post
  let some (guest,ram) := finish out (.load 7 0) 4 post
    | throw (IO.userError "A shim failed before guest entry")
  unless guest.r 7 == 41 && guest.r 6 == Placement.cursor .a && guest.r 2 == 1 &&
      guest.r 1 == 1 && guest.r RSP == 0x204ff8 && guest.r GP == 0 do
    throw (IO.userError "wrong A guest registers")
  unless word ram 0x108ff8 == 0x200039 && ram 0x108ff7 == post 0x108ff7 &&
      word ram 0x106020 == (word post 0x106020 ||| 0x60) &&
      word ram 0x106008 == (word post 0x106008 ||| 0x20) do
    throw (IO.userError "wrong A CALL store or page marks")
  for i in [:22] do
    let a := 0x116f50 + 8*i
    unless word ram a == back.m.mem a do throw (IO.userError s!"A continuation changed B word {i}")
  for a in [0x101000, 0x101008] do
    unless word ram a == 2 do throw (IO.userError s!"A continuation changed admission at {a}")
  checkInvoke u guest ram controls
  if !controls then return
  if (finish out (.load 7 0) 5 post).isSome then throw (IO.userError "A accepted wrong LOAD length")
  let noData := fun a => if a == 0x106008 then post a &&& 0xfb else post a
  if (beginAt out (.load 7 0) 4 noData).isSome then throw (IO.userError "A read supervisor data")
  let some (pc,first,next) := beginAt out (.load 7 0) 4 (put post 0x107000 42)
    | throw (IO.userError "A refused changed operand")
  unless first.r 7 == 42 do throw (IO.userError "A ignored changed operand")
  let broken := fun a => if a == 0x200006 then 0xff else next a
  if (step pc first broken).isSome then throw (IO.userError "A accepted corrupt second opcode")
  for mask in [0xfb, 0xfd] do
    let blocked := fun a => if a == 0x106020 then next a &&& mask else next a
    if (step 0x200034 first blocked).isSome then throw (IO.userError "A wrote protected stack")
  if (finish out (.load 7 0) 4 (put post 0x107010 257)).isSome then
    throw (IO.userError "A accepted gas 257")
  let m := ServicePlatformInitBytes.byte back
  for wrong in [back.set 0 0x113000, { back with m := { back.m with cr3 := 0x103000 } }] do
    if (beginJobAt false wrong m).isSome then throw (IO.userError "A accepted wrong job or incoming root")
  if (beginJobAt false back (put m 0x109008 0x10d000)).isSome then
    throw (IO.userError "A accepted wrong requested root")
  let some (x,n) := beginJobAt false back m | throw (IO.userError "A switch refused")
  let some (y,p) := armAt false x n | throw (IO.userError "A arm refused")
  -- All restore controls reread this same instruction block and supervisor path.
  let p ← [(0x10035c,39), (0x103000,8), (0x104000,8), (0x105000,8)].foldlM
    (fun m (a,n) => pure (shareRange m a n).val) p
  for (a,v) in [(0x10cfd8,2^48), (0x10cfe0,0), (0x10cfe8,0), (0x10cff0,2^48), (0x10cff8,0)] do
    if (restoreAt false y (put p a v) scratch).isSome then
      throw (IO.userError s!"A accepted invalid return field at {a}")
  let skipped := put (put p 0x10cfc8 123) 0x10cfd0 456
  let some alt := restoreAt false y skipped scratch | throw (IO.userError "A required skipped slots")
  unless alt.user.rip == u.rip && alt.user.rsp == u.rsp do throw (IO.userError "A skip changed return")
  let denied := fun a => if a == 0x106000 then out.ram a &&& 0xfb else out.ram a
  let corrupt := fun a => if a == 0x200002 then 0xff else out.ram a
  for ram in [denied, corrupt] do
    if (ServicePlatformRejoinFetch.fetch { out with ram := ram }).isSome then
      throw (IO.userError "A decoded denied text or corrupt opcode")

#print axioms ServicePlatformShimStep.finish
#print axioms checkRejoin
#print axioms ServicePlatformRejoinFetch.instruction

-- The projected dispatch is an oracle only. Restore from the executed CPU.
private def checkVoluntary (i : Bool) (o : ServicePlatformFirstResume.Output)
    (e : ServicePlatformIntRun.Event) (expected : XSt) : IO XSt := do
  -- Repeated decode walks use shareRange’s proved-equal byte view, not a new image.
  let e := { e with ram := (shareRange e.ram 0x100223 0x1ea).val }
  let start := ServicePlatformFrontStep.start (ServicePlatformVoluntaryInput.cpu i o e)
  let run := ServicePlatformVoluntaryRun.run (fun _ => 0x20)
  let some s := run e.ram 80 start | throw (IO.userError "voluntary handler refused")
  unless s.pc == 0x100337 && s.log.isEmpty && s.reads == 0 &&
      s.x.m.cr3 == expected.m.cr3 && s.x.m.cr3 == o.cpu.m.cr3 &&
      s.x.r 0 == expected.r 0 && s.x.r RSP == expected.r RSP && s.x.zf == expected.zf do
    throw (IO.userError s!"wrong voluntary endpoint for {i} at {s.pc}")
  let frame := BootInterrupt.frame i
  for a in [0x101130, BootInterrupt.current, 0x109000, 0x113000] ++
      (List.range 29).map (fun j => frame - 56 + 8*j) do
    for j in [:8] do
      unless ServicePlatformInitBytes.byte s.x (a+j) == ServicePlatformInitBytes.byte expected (a+j) do
        throw (IO.userError s!"voluntary byte mismatch at {a+j}")
  let some prev := run e.ram 79 start | throw (IO.userError "voluntary prefix refused")
  if prev.pc == 0x100337 || (run e.ram 1 s).isSome then
    throw (IO.userError "wrong voluntary fuel boundary")
  let badSS := { e with ram := ServicePlatformFirstWrites.put e.ram (frame + 168) 0 }
  -- Invalid SS can take another path, but must not reach the live restore cut.
  let badStart := ServicePlatformFrontStep.start (ServicePlatformVoluntaryInput.cpu i o badSS)
  if (run badSS.ram 80 badStart).any (fun t => t.pc == 0x100337) then
    throw (IO.userError "voluntary handler accepted invalid SS")
  -- Corrupt the saved-SS validation opcode and voluntary trace RET independently.
  for a in [0x1002b7, 0x10040c] do
    let bad := fun j => if j == a then e.ram j ^^^ 1 else e.ram j
    if (run bad 80 start).isSome then
      throw (IO.userError s!"voluntary handler accepted mutation at {a}")
  return s.x

#print axioms checkVoluntary

open ServicePlatformFirstWrites (put) in
open BootByteWalk (word) in
private def checkPeer (w : XSt) (out : ServicePlatformFirstResume.Output) (cold : Bool) : IO Unit := do
  let u := out.user
  unless out.cpu.r 0 == 0x113000 && word out.ram BootInterrupt.current == 0x113000 &&
      out.cpu.m.cr3 == 0x10d000 && out.cpu.r RSP == 0x116f50 &&
      word out.ram 0x1010c4 == 0x117000 && 8*u.rsp0 == 0x117000 &&
      u.rip == 0x200000 && u.cs == 0x23 && u.rflags == 0x202 &&
      8*u.rsp == 0x205000 && u.ss == 0x1b && FormLang.Sys.X86Trap.cpl u == 3 do
    throw (IO.userError "wrong peer publication, stack or user return")
  for r in BootInterrupt.regs do
    unless u.gpr r == (if r == 12 then Placement.dataVA .b else 0) do
      throw (IO.userError s!"wrong B GPR {r}")
  for a in peerLow do
    let v := w.m.mem a
    unless ((v &&& 32) == 0) == cold && word out.ram a == (v ||| 32) do
      throw (IO.userError s!"wrong B supervisor accessed bit at {a}")
  let some (.int 128, 2, post) := ServicePlatformUserFetch.fetch out
    | throw (IO.userError "B user INT 128 refused")
  for a in [0x10d000, 0x10e000, 0x10f008, 0x110000] do
    unless post a == (out.ram a ||| 32) do
      throw (IO.userError s!"wrong B user accessed bit at {a}")
  for a in [0x101000, 0x101008] do
    unless word post a == 2 do throw (IO.userError s!"changed ledger at {a}")
  for i in [:22] do
    let a := 0x10cf50 + 8*i
    unless word post a == w.m.mem a do throw (IO.userError s!"changed A frame word {i}")

  let gf : Nat → Nat := id
  let some e := ServicePlatformIntRun.runAt true out gf
    | throw (IO.userError "B INT refused")
  let sp := 0x116fc8
  let k := e.kernel out.cpu
  unless FormLang.Sys.X86Trap.cpl e.trap == 0 && e.trap.rip == 0x100239 &&
      8*e.trap.rsp == sp && k.r RSP == sp && BootInterrupt.decision k true do
    throw (IO.userError "wrong B common entry or decision")
  for r in BootInterrupt.regs do
    unless e.trap.gpr r == u.gpr r && k.r r == u.gpr r do
      throw (IO.userError s!"B INT changed GPR {r}")
  let fields := [128, 0, u.rip+2, u.cs, u.rflags, 8*u.rsp, u.ss]
  for v in fields, i in [:7] do
    unless k.m.mem (sp+8*i) == v do throw (IO.userError s!"wrong B INT word {i}")
  for a in [0x101000, 0x101008] do
    unless k.m.mem a == 2 do throw (IO.userError s!"B INT changed ledger at {a}")
  for i in [:22] do
    let a := 0x10cf50 + 8*i
    unless k.m.mem a == w.m.mem a do throw (IO.userError s!"B INT changed A frame word {i}")
  -- Feed this gate event directly to the B handler, then use the warm projection.
  let some issued := ServicePlatformYieldRun.runAt true out e
    | throw (IO.userError "B yield CALL refused")
  let some back := ServicePlatformYieldStep.run issued.args
    | throw (IO.userError "B live dispatch refused")
  let back ← checkVoluntary true out e back
  let back := (shareDispatch back cold).val
  let x := issued.args
  unless x.r 7 == 0x113000 && x.r 2 == 0x113000 && x.r 6 == 0x109000 &&
      x.r RSP == 0x116f50 && back.r RSP == 0x116f50 && x.m.mem 0x116f48 == 0x100295 &&
      word issued.ram 0x116f48 == 0x100326 && back.m.mem 0x116f48 == 0x100326 &&
      back.m.mem 0x113000 == 0x113000 && back.m.mem 0x101130 == 0x109000 &&
      back.r 0 == 0x109000 && !back.zf do
    throw (IO.userError "wrong B stack, publication or A selection")
  for r in FormLang.Backend.X64.saved, i in [:6] do
    unless back.m.mem (0x116f40 - 8*i) == x.r r do
      throw (IO.userError s!"wrong B dispatcher spill for GPR {r}")
  let saved := BootInterrupt.regs.reverse.map e.trap.gpr
  unless saved.length == 15 do throw (IO.userError "wrong B save count")
  for v in saved ++ fields, i in [:22] do
    let b := 0x116f50 + 8*i
    let a := 0x10cf50 + 8*i
    unless word issued.ram b == v && x.m.mem b == v && back.m.mem b == v do
      throw (IO.userError s!"wrong B yield frame word {i}")
    unless word issued.ram a == w.m.mem a && back.m.mem a == w.m.mem a do
      throw (IO.userError s!"B yield changed A frame word {i}")
  for a in [0x101000, 0x101008] do
    unless word issued.ram a == 2 && back.m.mem a == 2 do
      throw (IO.userError s!"B yield changed paid ledger at {a}")
  checkRejoin back e.trap (!cold)
  if cold then return
  let wrong := { out with cpu := { out.cpu with m := { out.cpu.m with cr3 := 0x103000 } } }
  let stage := ServicePlatformYieldRun.stageAt true
  if (stage wrong e).isSome then throw (IO.userError "B yield accepted A root")
  let badCode := fun j => if j == 0x100239 then e.ram j ^^^ 1 else e.ram j
  for ram in [badCode, put e.ram sp 32] do
    if (stage out { e with ram := ram }).isSome then
      throw (IO.userError "B yield accepted wrong code or vector")
  if (ServicePlatformYieldStep.run (ServicePlatformStep.put x 0x109000 0)).isSome then
    throw (IO.userError "inactive A took live B dispatch path")
  -- Isolate the save block so stale zeros cannot pass for fresh stores.
  let dirty := fun j => if 0x116f50 ≤ j ∧ j < sp then 0xcc else e.ram j
  let cleaned := ServicePlatformYieldSave.saveAt true dirty e.trap.gpr
  for v in saved, i in [:15] do
    unless word cleaned (0x116f50 + 8*i) == v do
      throw (IO.userError s!"B save left stale word {i}")
  if (ServicePlatformIntRun.deliverAt true wrong gf 128 2 post).isSome then
    throw (IO.userError "B INT accepted A root")
  -- TSS, gate target, B supervisor PDE (user text uses +8), stub opcode and jump.
  let deliver := ServicePlatformIntRun.deliverAt true out gf 128 2
  for a in [0x1010c4, 0x102800, 0x10f000, 0x100229, 0x100231] do
    if (deliver (fun j => if j == a then post j ^^^ 1 else post j)).isSome then
      throw (IO.userError s!"B INT accepted mutation at {a}")
  let poison : BootByteWalk.Bytes := fun a =>
    if a == sp-1 then 0xa5 else if a == sp+56 then 0x5a else
    if sp ≤ a ∧ a < sp+56 then 0xcc else post a
  let some clean := deliver poison | throw (IO.userError "B INT refused poisoned frame")
  for v in fields, i in [:7] do
    unless word clean.ram (sp+8*i) == v do throw (IO.userError s!"B INT left stale word {i}")
  unless clean.ram (sp-1) == 0xa5 && clean.ram (sp+56) == 0x5a do
    throw (IO.userError "B INT overwrote adjacent sentinel")

-- Replay linked bytes without the outer equality guards. Each window checks
-- its own destination PC and must exhaust the bytes at exactly one fuel.
open BootByteWalk (Bytes word) in
private def checkSwitch (peer : Bool) (x : XSt) (m : Bytes)
    (out : ServicePlatformFirstResume.Output) : IO Unit := do
  let bytes := fun pc n => ByteArray.mk (ServiceLoader.block m pc n).toArray
  let window := fun pc dst n (code : ByteArray) cpu ram => do
    let run := fun k bs => ServicePlatformSwitchStep.window pc dst k bs cpu ram
    if (run (n-1) code).isSome || (run (n+1) code).isSome then
      throw (IO.userError s!"inexact setup fuel at {pc}")
    -- Change the JMP displacement or MOV CR3 ModR/M, not the byte guard.
    if pc != 0x100346 && (run n (code.set! (code.size-1) 0xff)).isSome then
      throw (IO.userError s!"accepted setup mutation at {pc}")
    let some result := run n code | throw (IO.userError s!"setup refused at {pc}")
    pure result
  let (selected,b) ← if peer then pure (x,m) else
    window 0x10011b 0x100337 2 (bytes 0x10011b 10) x m
  let (switched,c) ← window 0x100337 0x100346 3 (bytes 0x100337 15) selected b
  let (ready,d) ← window 0x100346 0x10035c 3 (bytes 0x100346 22) switched c
  unless selected.r 0 == BootPair.token peer && word c BootInterrupt.current == selected.r 0 &&
      switched.m.cr3 == out.cpu.m.cr3 && ready.r RSP == BootInterrupt.frame peer &&
      word d 0x1010c4 == 8*out.user.rsp0 do throw (IO.userError "wrong switch state")
  let code := bytes 0x10035c 39
  let s := ServicePlatformSwitchRegs.live out.cpu (BootRestore.view out.cpu peer FormLang.Sys.X86Trap.u0)
  let run := fun bs n => ServicePlatformSwitchReturn.run bs s n
  let some u := run code 22 | throw (IO.userError "22-step restore refused")
  unless u.rip == out.user.rip && u.rsp == out.user.rsp && u.cs == out.user.cs &&
      u.ss == out.user.ss && u.rflags == out.user.rflags &&
      BootInterrupt.regs.all (fun r => u.gpr r == out.user.gpr r) do
    throw (IO.userError "wrong decoded return")
  if (run code 21).isSome || (run code 23).isSome then throw (IO.userError "inexact restore fuel")
  -- MOV DS, POP R15, ADD immediate, IRETQ.
  for j in [2,11,36,38] do
    if (run (code.set! j 0xff) 22).isSome then throw (IO.userError s!"accepted restore mutation {j}")

#print axioms checkSwitch

open ServicePlatformPeerResume in
open BootByteWalk (Bytes) in
open ServicePlatformFirstWrites (put) in
private def peerControls (w : XSt) (scratch : FormLang.Sys.X86Trap.St)
    (out : ServicePlatformFirstResume.Output) : IO Unit := do
  let m := ServicePlatformInitBytes.byte w
  checkSwitch true w m out
  let flip := fun (ram : Bytes) a j => if j == a then ram j ^^^ 1 else ram j
  for wrong in [w.set 0 0x109000, { w with m := { w.m with cr3 := 0x10d000 } }] do
    if (run wrong scratch).isSome then throw (IO.userError "accepted wrong peer or incoming root")
  for ram in [put m 0x113008 0x103000, flip m 0x100337] do
    if (beginJob w ram).isSome then throw (IO.userError "accepted wrong B root or publication code")
  let some (x,n) := beginJob w m | throw (IO.userError "B switch refused")
  for a in [0x10d000, 0x100346] do
    if (arm x (flip n a)).isSome then throw (IO.userError s!"B accepted low root or arm mutation at {a}")
  let some (y,p) := arm x n | throw (IO.userError "B arm refused")
  for ram in [flip p 0x10035c, put p 0x116fe0 0] do
    if (restore y ram scratch).isSome then throw (IO.userError "B accepted restore opcode or invalid CS")
  let denied := fun a => if a == 0x110000 then out.ram a &&& 0xfb else out.ram a
  if (ServicePlatformUserFetch.fetch { out with ram := denied }).isSome then
    throw (IO.userError "B fetched supervisor-only user text")

#print axioms checkPeer
#print axioms ServicePlatformIntRun.runAt
#print axioms ServicePlatformIntRun.deliverAt
#print axioms peerControls

-- Replay CALL through dispatcher RET and reload/TEST in the warm word projection.
open BootByteWalk (word) in
open ServicePlatformFirstWrites (put) in
private def checkYield (input : ServicePlatformFirstResume.Output)
    (e : ServicePlatformIntRun.Event) (controls : Bool) : IO Unit := do
  let u := input.user
  let marked := put (put (put e.ram 0x10cf10 0xa55a) 0x109028 0x5aa5) 0x10cf00 0xcafe
  -- The second event also starts B cold, with stale TSS and ignored vector/error words.
  let stale := put (put (put marked 0x1010c4 1) 0x116fc8 123) 0x116fd0 456
  let cold := fun a => if peerLow.contains a then stale a &&& 0xdf else stale a
  -- Vary saved registers without invalidating A’s data pointer or guest GP.
  let changed := { e with ram := cold, trap := { e.trap with
    gpr := fun r => if r == 12 || r == GP then e.trap.gpr r else 0x1234567800000001 + r } }
  for event in (if controls then [e, changed] else [e]), idx in [:2] do
    let some issued := ServicePlatformYieldRun.run input event
      | throw (IO.userError "yield CALL refused")
    let x := issued.args
    let some w := ServicePlatformYieldStep.run x
      | throw (IO.userError "yield peer dispatch refused")
    if controls then
      let w ← checkVoluntary false input event w
      let w := (shareDispatch w (idx == 1)).val
      let some peer := ServicePlatformPeerResume.run w input.user
        | throw (IO.userError s!"B resume refused for event {idx}")
      checkPeer w peer (idx == 1)
      if idx == 0 then peerControls w input.user peer
      else unless word peer.ram 0x116fc8 == 123 && word peer.ram 0x116fd0 == 456 &&
          word (ServicePlatformInitBytes.byte w) 0x1010c4 == 1 do
        throw (IO.userError "B skip or stale TSS control lost")
    unless x.m.mem 0x10cf48 == 0x100295 && word issued.ram 0x10cf48 == 0x100326 &&
        w.m.mem 0x10cf48 == 0x100326 && x.r RSP == 0x10cf50 && w.r RSP == 0x10cf50 &&
        w.r 0 == 0x113000 && !w.zf && w.m.mem 0x101130 == 0x113000 &&
        w.m.mem 0x109000 == 0x109000 do
      throw (IO.userError "wrong yield stack, publication or reload")
    for r in FormLang.Backend.X64.saved, i in [:6] do
      unless w.m.mem (0x10cf40 - 8*i) == x.r r do
        throw (IO.userError s!"wrong dispatcher spill for GPR {r}")
    let saved := BootInterrupt.regs.reverse.map event.trap.gpr
    unless saved.length == 15 do throw (IO.userError "unexpected saved register count")
    let fields := [128, 0, 0x200002, u.cs, u.rflags, 8*u.rsp, u.ss]
    for v in saved ++ fields, i in [:22] do
      let a := 0x10cf50 + 8*i
      unless word issued.ram a == v && x.m.mem a == v && w.m.mem a == v do
        throw (IO.userError s!"wrong yield frame word {i}")
    -- Immediately outside dispatch scratch/frame, current, quota and peer.
    for a in [0x10cf10, 0x10d000, BootInterrupt.current, 0x109028, 0x113000] do
      let v := word event.ram a
      unless word issued.ram a == v && x.m.mem a == v && w.m.mem a == v do
        throw (IO.userError s!"yield changed exterior word {a}")
    if (ServicePlatformYieldStep.run (ServicePlatformStep.put x 0x113000 0)).isSome then
      throw (IO.userError "inactive peer took live dispatch path")
  if !controls then return
  -- Mutate at each block's input rather than replaying the same handler walk.
  let flip := fun a j => if j == a then e.ram j ^^^ 1 else e.ram j
  -- Common handler opcode and the present bit on root A's low entry.
  for a in [0x100239, 0x103000] do
    if (ServicePlatformYieldRun.stage input { e with ram := flip a }).isSome then
      throw (IO.userError s!"yield accepted handler or root mutation at {a}")
  for (a,v) in [(BootInterrupt.current,0), (0x109008,0), (0x10cfe0,8), (0x10cfc8,32)] do
    if (ServicePlatformYieldRun.stage input { e with ram := put e.ram a v }).isSome then
      throw (IO.userError s!"yield accepted bad word at {a}")
  let saved := ServicePlatformYieldSave.save e.ram e.trap.gpr
  for a in [0x100383, 0x10040c] do
    if (ServicePlatformYieldRun.trace (fun j => if j == a then saved j ^^^ 1 else saved j)).isSome then
      throw (IO.userError s!"yield accepted altered trace at {a}")
  let some traced := ServicePlatformYieldRun.trace saved | throw (IO.userError "trace refused")
  let call := ServicePlatformYieldRun.call input e
  unless (call traced).isSome do throw (IO.userError "unmodified yield call refused")
  for a in [0x100321, BootCallSite.service.callee] do
    if (call (fun j => if j == a then traced j ^^^ 1 else traced j)).isSome then
      throw (IO.userError s!"yield accepted altered call or dispatcher at {a}")
  for (a,v) in [(0x10cff8,0), (0x10cfd8,0x201000), (0x10cff0,0x205001)] do
    if (call (put traced a v)).isSome then
      throw (IO.userError s!"yield accepted bad continuation at {a}")

#print axioms checkYield

open BootByteWalk (Bytes word) in
private def checkIntRun (out : ServicePlatformFirstResume.Output) (controls : Bool) : IO Unit := do
  let sp := 0x10cfc8
  -- Force every byte to be written, even where IRET left matching words.
  let poison : Bytes := fun a =>
    if a == sp-1 then 0xa5 else if a == sp+56 then 0x5a else
    if sp ≤ a ∧ a < sp+56 then 0xcc else out.ram a
  for input in [out, { out with ram := poison }], i in [:2] do
    let some e := ServicePlatformIntRun.run input id
      | throw (IO.userError "first INT refused")
    let k := e.kernel input.cpu
    let u := input.user
    unless e.trap.rip == 0x100239 && FormLang.Sys.X86Trap.cpl e.trap == 0 &&
        e.trap.rsp == sp/8 && k.r RSP == sp && BootInterrupt.decision k false do
      throw (IO.userError "wrong INT common entry or decision")
    for r in BootInterrupt.regs do
      unless k.r r == u.gpr r do throw (IO.userError s!"INT changed GPR {r}")
    for w in [128, 0, 0x200002, u.cs, u.rflags, 8*u.rsp, u.ss], i in [:7] do
      unless k.m.mem (sp+8*i) == w do throw (IO.userError s!"wrong INT word {i}")
    for a in [sp-1, sp+56] do
      unless e.ram a == input.ram a do throw (IO.userError s!"INT overwrote {a}")
    for a in [0x1010c4, BootInterrupt.current] do
      unless word e.ram a == word input.ram a do throw (IO.userError s!"INT changed {a}")

    -- The poison sentinel at sp+56 corrupts B’s low root entry.
    checkYield input e (controls && i == 0)

  -- Short IDTR, moved base, selector, DPL 0, target, high half and TSS.RSP0.
  let changes : List (Nat × UInt8) := [(0x1010af,8), (0x1010b0,1), (0x102802,1),
    (0x102805,0x60), (0x102800,1), (0x102808,1), (0x1010c4,1)]
  for (a, mask) in changes ++ (List.range 9).map (fun i => (0x100229+i, 1)) do
    let ram := fun j => if j == a then out.ram j ^^^ mask else out.ram j
    if (ServicePlatformIntRun.run { out with ram } id).isSome then
      throw (IO.userError s!"INT accepted mutation at {a}")

#print axioms checkIntRun

-- Build the handoff snapshot once, rather than once per byte of both gates.
open BootByteWalk (Bytes) in
private def sharedBacking (ram live : Bytes) :
    {m // ServicePlatformUserSeed.backing ram live = m} := by
  let table := BootIDT.built (ServicePlatformSnapshot.image ram ram) PairedImage.idtSetup
  unfold ServicePlatformUserSeed.backing ServicePlatformIntDescriptor.overlay
  rw [show BootIDT.built (ServicePlatformSnapshot.image ram ram) PairedImage.idtSetup = table from rfl]
  exact ⟨_, rfl⟩

#print axioms sharedBacking

-- Warm both low chains over the observed return, not a fresh loader image.
open ServicePlatformFirstWrites in
open BootByteWalk (word) in
private def checkFirstResume (y : XSt) : IO Unit := do
  let y := (shareDispatch y true).val
  let backing := (sharedBacking originalRAM.val
    (ServicePlatformStepMarks.marks [.a,.b] (ServicePlatformInitBytes.byte y))).val
  let m := (shareRange (shareRange backing 0x102800 8).val 0x102810 8).val
  let frame := BootInterrupt.frame false
  let dirty := put (put m BootInterrupt.current 1) 0x1010c4 2
  let skipped := put (put dirty (frame + 15*8) 123) (frame + 16*8) 456
  for t in [Tenant.a, .b] do
    let run := fun ram => ServicePlatformFirstResume.run t y ram FormLang.Sys.X86Trap.u0
    for ram in [m, skipped], i in [:2] do
      let some out := run ram | throw (IO.userError s!"first return refused under root {root t}")
      let u := out.user
      -- Exercise every delivery. Run the extra mutations once on a poisoned frame.
      if i == 0 && root t == root .a then checkSwitch false y ram out
      checkIntRun out (i == 0 && root t == root .a)
      unless word out.ram BootInterrupt.current == 0x109000 && out.cpu.m.cr3 == 0x103000 &&
          word out.ram 0x1010c4 == 0x10d000 && u.rsp0 == 0x10d000 / 8 &&
          out.ram 0x101000 == 2 && out.ram 0x101008 == 2 &&
          u.cs == 0x23 && u.rip == 0x200000 && u.rsp == 0x205000 / 8 &&
          FormLang.Sys.X86Trap.cpl u == 3 do
        throw (IO.userError s!"wrong first return under root {root t}")
      let some (.int 128, 2) := Guest.Shim.fetch (ServiceLoader.block out.ram 0x200000 80) u.rip
        | throw (IO.userError "missing first user INT 128")
      let some (.int 128, 2, post) := ServicePlatformUserFetch.fetch out
        | throw (IO.userError s!"user fetch failed under starting root {root t}")
      -- Both starting roots switch to A before IRET.
      for a in [0x103000, 0x104000, 0x105008, 0x106000] do
        unless post a == (out.ram a ||| 0x20) do
          throw (IO.userError s!"incorrect user fetch accessed bit at {a}")
      if (ServicePlatformUserFetch.fetch { out with user := { u with cs := 0x20 } }).isSome then
        throw (IO.userError "user fetch accepted CPL 0")
    -- Supervisor restore must still succeed without executable user text.
    let pte := word m 0x106000
    for (label, ram) in [("absent PDE", put m 0x105008 0),
        ("supervisor PTE", put m 0x106000 (pte &&& 0xfffffffffffffffb)),
        ("NX PTE", put m 0x106000 (pte ||| 2^63))] do
      let some out := run ram | throw (IO.userError s!"restore refused {label}")
      if (ServicePlatformUserFetch.fetch out).isSome then
        throw (IO.userError s!"user fetch accepted {label}")
    let some changed := run (fun j => if j == 0x200001 then 0x81 else m j)
      | throw (IO.userError "restore refused altered INT vector")
    let some (.int 129, 2, _) := ServicePlatformUserFetch.fetch changed
      | throw (IO.userError "user fetch missed altered INT vector")
    if (ServicePlatformIntRun.run changed id).isSome then
      throw (IO.userError "delivery accepted INT 129")
    for a in [0x10011b, 0x100337, 0x100346, 0x10035c] do
      if (run (fun j => if j == a then m j ^^^ 1 else m j)).isSome then
        throw (IO.userError s!"accepted altered first-return code at {a}")
    -- Job CR3, user code descriptor, GDTR, saved CS and nonpresent low root.
    for a in [0x109008, 0x101090, 0x1010a8, frame + 18*8, root t * 4096] do
      if (run (put m a 0)).isSome then
        throw (IO.userError s!"accepted invalid first-return data at {a}")
  IO.println "PASS: both warm roots, first return, overwrite/skip, user INT 128, A bits, permission and vector controls"
  IO.println "PASS: yield CALL, saved frame, peer dispatch through reload/TEST and rejection controls"
  IO.println "PASS: both 80-step voluntary handlers, silent peer restores, fuel, SS, validation and RET controls"
  IO.println "PASS: B yield saves, paid ledger, intact A frame and warm dispatch selecting A"
  IO.println "PASS: A rejoin, 15 saved GPRs, 12 translated shim instructions, CALL store and controls"
  IO.println "PASS: warm and unmarked B restore, 15 GPRs, translated INT 128, saved A frame and peer controls"
  IO.println "PASS: INT common entry, seven frame words, GPRs, decision, vector, IDT, TSS and nine stub controls"
  IO.println "PASS: warm and cold B INT, A frame, ledger, B root, TSS, gate, low walk, stub and overwrite controls"

#print axioms checkFirstResume

open ServicePlatformStep in
private def checkStartup (initial : XSt) (badGas : Bool) : IO Unit := do
  let mut pc := 0x10040d
  let mut x := initial
  let mut caller := 0
  let mut rets := 0
  for n in [:878] do
    match fetch pc x with
    | some (.inl _, _) => caller := caller + 1
    | some (.inr .ret, _) => rets := rets + 1
    | _ => pure ()
    let some (q,y) := step pc x | throw (IO.userError s!"startup stuck at {pc} after {n} steps")
    if q == 0x101050 && badGas && n+1 == 183 then return
    if q == 0x10011b then
      unless !badGas && n+1 == 782 && caller == 44 && rets == 5 && (step q y).isNone &&
          y.r RSP == 0x10cf50 && y.m.mem 0x101000 == 2 && y.m.mem 0x101008 == 2 do
        throw (IO.userError s!"unexpected startup return after {n+1} steps")
      checkFirstResume y
      return
    pc := q
    x := y
  throw (IO.userError "startup exceeded 878 steps")

#eval show IO Unit from do
  let path := (← IO.getEnv "FORM_PROOF_IMAGE").getD ".lake/serverless/paired.elf"
  let template ← IO.FS.readBinFile path
  unless template.size == 105836 do throw (IO.userError "unexpected paired template size")
  let b := stage (stage template .a 41 1) .b 0 2
  unless template == FormLang.Backend.X64ShippedImage.shipped do
    throw (IO.userError "template differs from the kernel-checked embedded ELF")
  unless b == FormLang.Backend.X64ShippedAccept.staged do
    throw (IO.userError "staged request differs from the kernel-checked image")
  IO.println "PASS: template and staged ELF match both embedded images byte for byte"
  unless bootMatches b do throw (IO.userError "unexpected staged boot observations")
  let mut tested := 0
  for (lo, hi) in [(0x1049, 0x1058), (0x10c9, 0x1116), (0x1116, 0x111b)] do
    for off in [lo:hi] do
      if bootMatches (b.set! off (b[off]! ^^^ 1)) then
        throw (IO.userError s!"missed boot mutation at {off}")
      tested := tested + 1
  unless tested == 97 do throw (IO.userError "unexpected boot mutation count")
  for off in [0x1048, 0x1058, 0x10c8, 0x111b] do
    unless bootMatches (b.set! off (b[off]! ^^^ 1)) do
      throw (IO.userError s!"boot observation depends on adjacent byte at {off}")
  if (ServicePlatformLanding.run (b.extract 0x1049 0x1057) 0x100049).isSome ||
      (BootPortSetup.run (b.extract 0x10c9 0x1115).data.toList 0 0 0).isSome ||
      (ServicePlatformLanding.decodeCall (b.extract 0x1116 0x111a) 0x100116).isSome then
    throw (IO.userError "decoded truncated boot instruction")
  IO.println s!"PASS: landing, 17 port outputs, CALL, {tested} mutations, adjacency and truncation"
  checkInstall
  checkLaunch b
  let x := startupInput.val
  checkStartup x false
  checkStartup (ServicePlatformStep.put x 0x107010 257) true
  -- Flip the first opcode byte at offset 5 in its aligned live word.
  let malformed := ServicePlatformStep.put x 0x100408 (x.m.mem 0x100408 ^^^ 2^40)
  if (ServicePlatformStep.step 0x10040d malformed).isSome then
    throw (IO.userError "accepted malformed startup opcode")
  IO.println "PASS: projected startup returned in 782 steps (44 caller, 5 lowered RETs), gas and opcode controls"
  unless b.size == template.size && validate b do
    throw <| IO.userError "staged image failed admission"
  let some bytes := ServiceCapstone.check b | throw (IO.userError "service capstone refused witness")
  unless Receipt.readPair bytes == some (some 42, some 255) do
    throw (IO.userError "wrong wire")
  for off in [0xa028, 0x14028, 0x12018, 0x8010, 0x8019] do
    if (ServiceCapstone.check (b.set! off (b[off]! ^^^ 1))).isSome then
      throw (IO.userError s!"capstone accepted mutated profile at {off}")
  -- A 257th word and upper bits must fail before code reconstruction.
  for off in [0x8009, 0x8011, 0x12009, 0x12011] do
    if (ServiceCapstone.check (b.set! off 1)).isSome then
      throw (IO.userError s!"out-of-bounds word at {off}")
  IO.println s!"PASS: {b.size} bytes, A=(41,[1]), B=(0,[2]), both gas=1"
  for i in [false,true] do
    unless ServiceStart.frameCheck b i do throw (IO.userError "invalid initial frame")
    for k in [0,17,18,19,21] do
      let off := BootInterrupt.frame i + 8*k - 0xff000
      if ServiceStart.frameCheck (b.set! off (b[off]! ^^^ 1)) i then
        throw (IO.userError s!"accepted corrupted initial frame at {off}")
  unless ServiceFinish.status b == some 33 &&
      ServiceFinish.status (b.set! 0x204a 17) == none do
    throw (IO.userError "terminal status mutation did not fail closed")
  IO.println "PASS: both IRET frames and terminal status mutation checks"
  for role in PairedProcedures.roles do
    reject b (PairedProcedures.offset role) "registered SERVICE procedure" PairedImage.accept
  IO.println s!"PASS: rejected mutations at all {PairedProcedures.roles.length} registered procedure offsets"
  reject b 0x1383 "receipt" Receipt.accept
  reject b 0x19034 "shared shim" Guest.Shim.check
  for t in [Tenant.a, .b] do
    let off := Placement.fileBase t
    reject b (off + 8192 + 2029 * 8) "saved R12" (fun x => Placement.layout x t)
    reject b (off + 16) "gas" ServiceCertificate.accept
    reject b (off + 25) "non-byte payload" ServiceCertificate.accept
    -- A different well-formed job is service-valid, but not this witness.
    let changed := b.set! off (b[off]! ^^^ 1)
    unless ServiceCertificate.accept changed && !validate changed do
      throw <| IO.userError s!"request pin failed at {off}"
  IO.println "PASS: linked code, receipt, shim, both layouts, gas, payloads and request pins"
