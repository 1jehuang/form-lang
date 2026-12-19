import FormLang.Machine.RankCheck
import FormLang.Machine.BareCPU
import FormLang.Machine.StackBound
import FormLang.Machine.SourceClock

/-! Executable regressions of the proved machines. Not a proof by testing. -/
namespace FormLang.Machine.TestWorld
open Proc Spine Supervisor

def world (arg : Proc.Word) : EndToEnd.World where
  ram := fun _ => 0
  arg := arg
  cpu := ⟨⟨fun _ => 0, 0, 0⟩, fun _ => 0, false, false⟩
  bank := ⟨fun _ => 0, 0, 0, fun _ => false, fun _ => 0, 0⟩
  cr0 := 0
  input := fun _ => {
    sample := ⟨⟨0, fun _ => false, 0, fun _ _ => none, 0, fun _ => 0⟩,
      fun _ => 0, false, false, false, fun _ => 0, 0⟩
    user := fun _ _ _ => none }

private def expectGuard (label : String) (actual expected : Bool) : IO Unit := do
  unless actual == expected do throw <| IO.userError s!"{label}: expected {expected}"

def guardTests (f : Proc.File) : IO Unit := do
  let mk (sp di si dx : Word) : Out :=
    ⟨0, ⟨fun _ => 0, 0x160000, sp⟩, [(.di,di),(.si,si),(.dx,dx)]⟩
  let port := CheckPort.check f 0x16d000
  let atDst := mk 0x150000
  let stmt (sp : Word) (s : Stmt) :=
    CheckStmt.check f 0x16d000 (mk sp 0 0 0) ⟨"test",0,1,s⟩
  let stop := UInt64.ofNat (text f).limit
  for (p,ok) in [(0xfffff,true),(0x100000,false),(stop-1,false),(stop,true),
      (0x121fff,true),(0x122000,false),(0x12203f,false),(0x122040,true),
      (0x122fff,true),(0x123000,false),(0x12327f,false),(0x123280,true)] do
    let i : Session.Input := { (world 0).input 0 with user := fun _ _ _ => some ⟨[(p,1)], .syscall 0 2 (fun _ => 0), fun _ => 0, 0⟩ }
    let some req := i.user ⟨fun _ => 0, 0, 0x23, 2, 0, 0x1b⟩ (fun _ => 0) (world 0).bank
      | throw <| IO.userError "missing arrival"
    expectGuard s!"user {p}" (Preflight.apart f req.writes) ok
    expectGuard s!"store {p}" (stmt 0x150000 (.store .b (.lit p) (.lit 0) 0)) ok
    expectGuard s!"zero {p}" (port (atDst p 1 0) (.memory .kZero)) ok
    expectGuard s!"empty {p}" (port (atDst p 0 0) (.memory .kCopy)) true
  for (p,n,ok) in ([(0x200000,1,true),(0x100000,0,true),(0xffff8,1,true),
      (0xffff9,1,false),(0x200000,2^61,false),(0x200000,2^61+1,false),
      (0x200000,0xffffffffffffffff,false)] : List (Word × Word × Bool)) do
    expectGuard s!"words {p}/{n}" (port (atDst p 0 n) (.memory .kSetWords)) ok
  for (n,ok) in ([(8,true),(0x100008,true),(0x100009,false)] : List (Word × Bool)) do
    expectGuard s!"wrap {n}" (port (atDst 0xfffffffffffffff8 0 n) (.memory .kFill)) ok
  for (sp,ok) in ([(0x12d0bf,false),(0x12d0c0,true),(0x16cff8,true),
      (0x16cff9,false)] : List (Word × Bool)) do
    expectGuard s!"idle {sp}" (port (mk sp 0 0 0) (.control .idle)) ok
  for (sp,n,ok) in ([(0x122040,0,true),(0x122040,1,false),(0x122048,1,true),
      (0x150000,8,true)] : List (Word × Word × Bool)) do
    expectGuard s!"entropy {sp}/{n}" (port (mk sp 0x200000 n 0) .entropy) ok
  expectGuard "entropy destination" (port (atDst 0x150000 1 0) .entropy) false
  expectGuard "save" (port (atDst 0xffe00 0 0) (.control .save)) true
  expectGuard "misplaced save" (port (atDst 0xffe01 0 0) (.control .save)) false
  expectGuard "entry" (port (atDst 0x200000 0 0) .enter) true
  expectGuard "entry overlap" (port (atDst 0x122fff 0 0) .enter) false
  for (p,ok) in ([(0x15fff8,true),(0x15fff9,false),(0x16cfff,false),
      (0x16d000,true)] : List (Word × Bool)) do
    expectGuard s!"stack {p}" (stmt 0x150000 (.store .q (.lit (p-1)) (.lit 0) 1)) ok
  expectGuard "wrapped displacement" (stmt 0x150000
    (.store .b (.lit 0xffffffffffffffff) (.lit 0) 0x100001)) false
  for (delta,ok) in ([(0,true),(1,false)] : List (Word × Bool)) do
    expectGuard "call" (stmt (0x12d008-delta) (.call 0 [])) ok
    expectGuard "enter" (stmt (0x12d018-delta) (.enter 0 1)) ok

open DepthGraph in
private def rankTests (f : File) (k : Kernel.Image) : IO Unit := do
  let seed := EndToEnd.spec f k (world 0) 0
  let g : Frame := ⟨fun _ => 0, 0x160000, 0x150000⟩
  let parent : Frame := { g with bp := 0x161000 }
  let check (label : String) (x : Out) (want : Option RankCheck.Obstacle) : IO Unit := do
    let s := { seed with top := 0x16d000, out := { seed.out with next := .inside x } }
    let got := RankCheck.check f k s
    unless got == want do
      throw <| IO.userError s!"{label} at {x.pc}: expected {repr want}, got {repr got}"
  let target := classify k
  let edge (a b : Kind) : IO Site := do
    let some d := k.sites.find? (fun d => kind d.owner == a && match d.stmt with
      | .call q _ => target q == b
      | _ => false) | throw <| IO.userError s!"missing {repr a} to {repr b}"
    return d
  let scan ← edge .scan .fd
  for (a,b,v) in ([(.walk,.walk,4),(.elf,.elf,0),(.event,.scan,8)] : List (Kind × Kind × Word)) do
    let d ← edge a b
    let test (m : RAM) (ok : Bool) := check d.owner ⟨d.pc,{ g with mem := m },[]⟩
      (if ok then none else some (.rank d.pc))
    let m := writeLE (writeLE (writeLE g.mem g.bp parent.bp 8) (g.slot 2) v 8) (g.slot 12) 3 8
    test m true
    test (writeLE m (g.slot 2) (v+1) 8) false
    -- The scan tag lives one frame farther back, across fdReady.
    let tagged := if a == .event then writeLE m (parent.bp+8) (UInt64.ofNat scan.fall) 8
      else writeLE m (g.bp+8) (UInt64.ofNat d.fall) 8
    test tagged false
    if a == .walk then
      test (writeLE tagged (parent.slot 12) v 8) true
      test (writeLE m (g.slot 12) 4 8) false
      test (writeLE (writeLE m (g.slot 2) 5 8) (g.slot 12) 4 8) false
  let some d := k.sites.find? (fun d => d.stmt matches .store .q (.slot _) _ _)
    | throw <| IO.userError "missing indirect store"
  if let .store _ (.slot i) _ disp := d.stmt then
    for (p,j) in ([(0xffff8,none),(0xffff9,some 7),(0x15fffd,some 3),
        (0xfffffffffffffffc,none)] : List (Word × Option Nat)) do
      let m := writeLE g.mem (g.slot i) (p-disp) 8
      check "store" ⟨d.pc,{ g with mem := m },[]⟩ (j.map (.write d.pc))
  let port (op : Primitives.Op) (p n : Word) (j : Option Nat) :=
    let pc := GateOrigins.Route.pc k.raw (.port op)
    check "requested extent" ⟨pc,g,[(.di,p),(.si,n),(.dx,n)]⟩ (j.map (.write pc))
  port (.memory .kFill) 0xfffffffffffffff8 0x100008 none
  port (.memory .kFill) 0xfffffffffffffff8 0x100009 (some 0x100008)
  port (.memory .kSetWords) 0x200000 (2^61) (some (2^64 - 0x100000))
  port .entropy 0xffff8 8 none
  port .entropy 0xffff8 9 (some 8)

private def bytes (es : List Ports.Event) : IO (List RawConsole.Event) := do
  let mut r := []
  for e in es do
    let .out values := e | throw <| IO.userError "unexpected non-console event"
    r := r ++ values
  return r

private def expected : List RawConsole.Event :=
  let body := "Form Kernel: x86_64\nForm Kernel: invalid boot data\n".toUTF8.data.toList
  (body.flatMap fun c => [3,1,0,c].map RawConsole.serial) ++
    [RawConsole.serial 4,RawConsole.serial 1,RawConsole.serial 0,RawConsole.serial 126,
      .dword 0xf4 127]

/-- Run the reset and refusal path to HLT. Do not ask the source machine
    for the expected output. Compare the two at each matched cutpoint. -/
def refuse (f : File) (k : Kernel.Image) (arg : Word) : IO Unit := do
  let w := world arg
  let some init := EndToEnd.machine f k w 0 | throw <| IO.userError "failed cold load"
  let mut s := EndToEnd.spec f k w 0
  let mut t := init
  let mut log := []
  for j in [:600] do
    let a ← bytes s.out.events
    let b ← bytes t.out.events
    unless a == b do throw <| IO.userError s!"event mismatch at {j}"
    if j != 0 then log := log ++ b
    match s.out.next, t.out.next with
    | .inside x, .inside (pc,c) =>
      unless x.pc == pc && x.frame.sp == c.f.sp && x.frame.bp == c.f.bp do
        throw <| IO.userError s!"control mismatch at {j}"
      let e := w.input j
      if let some err := RankCheck.check f k s then
        throw <| IO.userError s!"local guard: {repr err}"
      unless Preflight.check f k s e do throw <| IO.userError s!"guard at {j}, pc {pc}"
      let some u := Session.perform f k e t | throw <| IO.userError s!"step {j}"
      t := u
      s := Session.advance k e s
    | .outside .halt _, .outside .halt _ =>
      unless log == expected do throw <| IO.userError s!"unexpected console ({log.length})"
      let z := Preflight.first f k w (j+1)
      unless z.index == j+1 do throw <| IO.userError s!"early boundary at {z.index}"
      IO.println s!"PASS: MBI {arg}, matched reset through HLT after {j} steps, {log.length} OUTs"
      return
    | _, _ => throw <| IO.userError s!"unexpected exit after {j} steps"
  throw <| IO.userError "no refusal"

def deliveries (f : File) (k : Kernel.Image) : IO Unit := do
  let w := world 0
  let m := BootRAM.pushed f w.ram
  let regs : TrapStart.GPR := fun r => if r == .rcx then 0x1111111 else 0x1234
  for n in [:34] do
    let a := if h : n < 33 then UserEntry.Arrival.vector ⟨n,h⟩ 0xfeed 0x2222222 0x202 0x731000 regs
      else .syscall 0x731000 0x202 regs
    let r : Session.Request := ⟨[(0x731000,0x77)],a,w.bank.fp,0xabc⟩
    let s := Session.resume k r m w.bank
    let some t := Session.deliver f r m w.bank | throw <| IO.userError s!"delivery {n}"
    let .inside (pc,c) := t.out.next | throw <| IO.userError "no trap"
    let .inside x := s.out.next | throw <| IO.userError "no source trap"
    unless pc == k.trap && pc == x.pc && c.f.sp == 0x16cf48 &&
        readLE c.f.mem c.f.sp 8 == 0x1004bd && c.f.mem 0x731000 == 0x77 do
      throw <| IO.userError s!"invalid trap ABI {n}"
    unless (← bytes t.out.events) == (if n == 32 then [.byte 32 32] else []) do
      throw <| IO.userError s!"bad EOI {n}"
    for j in [:22] do
      let actual := PackedTrap.view c.f.mem 0x16cf50 (8*j)
      unless actual == PackedTrap.view x.frame.mem 0x16cf50 (8*j) &&
          actual == TrapStart.view (UserEntry.words a) (8*j) do
        throw <| IO.userError s!"vector {n}, word {j}"
    let out : Session.State Out := ⟨⟨.outside (.user ⟨regs,0,35,0x202,0,27⟩) m,w.bank,[]⟩,s.top,s.saved⟩
    let e : Session.Input := { w.input 0 with user := fun _ _ _ => some r }
    let damaged := { e with user := fun _ _ _ => some { r with writes := [(0x123080,0)] } }
    let clean := Preflight.scan f k (fun _ => e) out 4 1
    let bad := Preflight.scan f k (fun _ => damaged) out 4 1
    unless clean.index == 5 && bad.index == 4 do throw <| IO.userError "late or spurious guard"
  IO.println "PASS: all 33 installed gates, SYSCALL, 748 saved words, EOI and first unsafe user write"

/-- Follow live RIP until halt. The loop limit only guards against hangs. -/
def bareRefuse (f : File) (arg : Word) : IO Unit := do
  let start ← IO.monoMsNow
  let w := world arg
  let some init := BareCPU.boot f w | throw <| IO.userError "bare boot"
  let mut t := init
  let mut log := []
  let mut malformed := false
  let mut fixed := false
  for j in [:1000000] do
    -- ColdStart reports reset programming separately from the refusal trace.
    if j == 0 then
      unless (← bytes t.out.events) == (BootLong.ports.map fun w => RawConsole.Event.byte w.1.toUInt8 w.2.toUInt8) do
        throw <| IO.userError "unexpected reset programming"
    else log := log ++ (← bytes t.out.events)
    match t.out.next with
    | .inside (pc,c) =>
      let e := w.input j
      let some u := BareCPU.step f e t | throw <| IO.userError s!"decode or service failure at {pc}"
      let ordinary := decide ((NativeLayout.raw f).base ≤ pc)
      if !(if ordinary then malformed else fixed) then
        -- Unsupported opcode at RIP, or unrelated damage in the fixed prefix.
        let a := if ordinary then UInt64.ofNat pc else 0x100000
        let v := if ordinary then 0xcc else c.f.mem a + 1
        let m : RAM := fun x => if x == a then v else c.f.mem x
        let bad := { c with f := { c.f with mem := m } }
        let changed := { t with out := { t.out with next := .inside (pc,bad) } }
        unless (BareCPU.step f e changed).isNone do
          throw <| IO.userError s!"RAM corruption accepted at {pc}"
        if ordinary then malformed := true else fixed := true
      t := u
    | .outside .halt _ =>
      unless malformed && fixed && log == expected && log.length == 209 do
        throw <| IO.userError s!"bare refusal mismatch ({log.length} OUTs)"
      IO.println s!"PASS: bare MBI {arg}, HLT after {j} model steps, 209 OUTs, both RAM corruptions rejected ({(← IO.monoMsNow) - start} ms)"
      return
    | _ => throw <| IO.userError s!"unexpected bare exit at {j}"
  throw <| IO.userError "bare refusal timeout"

/-- Two concrete continuations from a user delivery, not a claim that this
    fixture is reachable from every boot. At each source boundary compare
    live RIP, BP, SP and all port records, including silence between cuts. -/
private def handler (f : File) (k : Kernel.Image) (timer : Bool) : IO Unit := do
  let w := world 0
  let tag := if timer then "IRQ32 tick limit, HLT 124" else "gettid 42 to user"
  -- Seed one running task in the linked taskMap. Leave the budget at zero.
  let some base := k.program.layout.globals.lookup "taskMap" | throw <| IO.userError "taskMap"
  let tab := UInt64.ofNat base
  let mut m := BootRAM.pushed f w.ram
  for (p,v) in ([(tab,0x300000),(tab+8,0x300000),(0x300000,1),
      (0x300008,42),(0x300010,0x300000)] : List (Word × Word)) do
    m := writeLE m p v 8
  let regs : TrapStart.GPR := fun r => if r == .rax then 186 else if r == .rcx then 0x2222222 else 7
  let arrival := if timer then UserEntry.Arrival.vector ⟨32,by decide⟩ 0 0x2222222 0x202 0x731000 regs
    else .syscall 0x731000 0x202 regs
  let r : Session.Request := ⟨[],arrival,w.bank.fp,0⟩
  let valid (u : TrapReturn.User) := u.regs .rax == 42 && u.regs .rbx == 7 &&
    u.ip == 0x2222222 && u.regs .rcx == u.ip && u.regs .r11 == 0x202 &&
    u.sp == 0x731000 && u.flags == 0x202 && u.cs == 35 && u.ss == 27
  let body := "Form Kernel: tick limit\n".toUTF8.data.toList
  let want : List RawConsole.Event := [.byte 32 32] ++
    (body.flatMap fun c => [3,1,0,c].map RawConsole.serial) ++
    [RawConsole.serial 4,RawConsole.serial 1,RawConsole.serial 0,RawConsole.serial 124,
      .dword 0xf4 125]
  let mut s := Session.resume k r m w.bank
  let some init := Session.deliver f r m w.bank | throw <| IO.userError s!"{tag} delivery"
  let mut t := init
  let mut ticks := 0
  let mut log := []
  for j in [:600] do
    let events ← bytes t.out.events
    unless events == (← bytes s.out.events) do throw <| IO.userError s!"{tag} events {j}"
    log := log ++ events
    match s.out.next, t.out.next with
    | .inside x, .inside (pc,c) =>
      unless pc == x.pc && c.f.sp == x.frame.sp && c.f.bp == x.frame.bp do
        throw <| IO.userError s!"{tag} control {j}"
      let e := w.input ticks
      if let some err := RankCheck.check f k s then
        throw <| IO.userError s!"local guard: {repr err}"
      unless Preflight.check f k s e do throw <| IO.userError s!"{tag} guard at {pc}"
      let width := SourceClock.width k s
      for i in [:width] do
        let some u := BareCPU.step f (w.input ticks) t | throw <| IO.userError s!"{tag} step {ticks}"
        if i+1 < width && !u.out.events.isEmpty then throw <| IO.userError s!"{tag} interior output"
        t := u
        ticks := ticks + 1
      s := Session.advance k e s
      continue
    | .outside (.user a) _, .outside (.user b) _ =>
      unless !timer && log.isEmpty && valid a && valid b do throw <| IO.userError s!"{tag} register return"
    | .outside .halt _, .outside .halt _ =>
      unless timer && log == want do throw <| IO.userError s!"{tag} halt trace"
    | _, _ => throw <| IO.userError s!"{tag} exit mismatch"
    IO.println s!"PASS: {tag} ({j} guarded statements, {ticks} bare steps)"
    return
  throw <| IO.userError s!"{tag} timeout"

end FormLang.Machine.TestWorld

open FormLang.Machine TestWorld

def main (args : List String) : IO Unit := do
  let [src,dst] := args | throw <| IO.userError "expected SOURCE_DIR ELF"
  let i ← Proc.readInputs src
  let f := (← IO.FS.readBinFile dst).data
  let .ok k := Kernel.admit i f | throw <| IO.userError "kernel admission"
  -- The gate must reject a positive-cost cycle that is not a ranked cut.
  let self : Proc.Site := ⟨"kernelStart",k.start,k.start,.call k.start []⟩
  if StackRank.accept { k with sites := self :: k.sites } then
    throw <| IO.userError "unpriced recursion"
  let b := StackRank.price k
  IO.println s!"PASS: stack start {b.entry k.start}, trap {b.entry k.trap}, charge 336"
  rankTests f k
  guardTests f
  deliveries f k
  handler f k false
  handler f k true
  refuse f k 0
  refuse f k 0xffffffff
  bareRefuse f 0
  bareRefuse f 0xffffffff
