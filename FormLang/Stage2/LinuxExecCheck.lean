import FormLang.Stage2.LinuxExecVerified

/-! Standalone regression on `./form`, not an execution axiom or a CPU test.
Run `lake env lean --run FormLang/Stage2/LinuxExecCheck.lean`. The test
walks every no-port record, then compares actual decoded `tick` sequences
with `run` on dirty, noncontiguous byte RAM, including both guard outcomes. -/
open FormLang Stage2 LinuxExec LinuxSeed
open Hardware.MemoryAccess (Env Ram)

private def sp := 0x21000fd0
private def phys (a : Nat) := 2*a + 1
private def env : Env := ⟨2^47,2^48,fun a => some ⟨phys a,true,true,.ram⟩⟩
private def ps (a : Nat) := (List.range' a 8).map phys
private def word (x : State) (a : Nat) := Hardware.MemoryAccess.decode x.mem (ps a)
private def put (m : Ram) (a v : Nat) := Hardware.MemoryAccess.encode m v (ps a)

private def initial (regs data : List (Nat × Nat)) : State :=
  let m := put (fun _ => 0xa5) sp (imageBase + returnIP)
  let m := regs.foldl (fun m (i,v) => put m (bank sp i) v) m
  { mem := data.foldl (fun m (a,v) => put m (arena a) v) m
    reg := fun r => UInt64.ofNat (match r with
      | .rsp => sp | .rbp => sp+104 | .r14 => guestWords | .r15 => guestBase | _ => 42)
    df := false, cf := true, zf := true }

-- Index the image by byte offset to avoid repeatedly traversing a long list.
private def drive (rom : Array UInt8) (e : Env) : Nat → Nat → State → Option (Nat × State)
  | 0, pc, x => some (pc,x)
  | n+1, pc, x => do
    let op ← fetch (rom.extract pc (pc+10)).toList 0
    let (j,y) ← tick e pc x op
    drive rom e n j y

private def probe (rom : Array UInt8) (start : Nat) (code : List Isa.Instr)
    (pc fuel : Nat) (x : State) (want : Stop) (cells : List (Nat × Nat)) : IO State := do
  let read (z : State) : Isa.MSt := ⟨fun r => word z (bank sp r), fun a => word z (arena a)⟩
  let r := LinuxExec.run code fuel pc (read x)
  let some (dst,y) := drive rom env r.count (place start pc) x
    | throw (IO.userError s!"guest stalled at start {start} row {pc}")
  unless decide (r.stop = want) && dst == r.dst start && word y sp == imageBase+returnIP &&
      (y.reg .rsp).toNat == (if want = .returned then sp+8 else sp) && !y.df &&
      (List.range 27).all (fun i => (read y).regs i == r.state.regs i) &&
      cells.all (fun (a,v) => (read y).mem a == v && r.state.mem a == v) do
    throw (IO.userError s!"wrong guest result {start}:{pc}, {repr r.stop}, RIP {dst}, count {r.count}")
  if want = .exit125 then
    unless y.reg .rax == 60 && y.reg .rdi == 125 &&
        decide (fetch (rom.extract dst (dst+2)).toList 0 = some .syscall) do
      throw (IO.userError "bad exit request")
  return y

private def guards (rom : Array UInt8) (start : Nat) (code : List Isa.Instr) : IO Unit := do
  -- release.form rows 3 and 4: ST [r1],r2 and LD r1,[r0].
  let test := probe rom start code
  for a in [0,9999,guestWords-1,guestWords,2^61,2^64-1] do
    let valid := a < guestWords
    let x := initial [(0,a),(1,a),(2,1234)] [(0,89),(9999,89),(guestWords-1,89)]
    let _ ← test 3 1 x (if valid then .paused 4 else .exit125)
      (if valid then [(a,1234)] else [(0,89),(9999,89),(guestWords-1,89)])
    let y ← test 4 1 x (if valid then .paused 5 else .exit125) [(0,89),(9999,89),(guestWords-1,89)]
    unless word y (bank sp 1) == (if valid then 89 else a) do throw (IO.userError "bad LD")
    -- Outside the proof's mapping contract, deny the entire arena. The
    -- rejected paths must still reach SYSCALL, without issuing the MOV.
    let denied := {env with translate := fun v => if v < sp then none else env.translate v}
    for (pc,n) in [(3,9),(4,12)] do
      let result := drive rom denied n (place start pc) x
      unless (if valid then result.isNone else result.any (fun (j,_) => j == 0x177)) do
        throw (IO.userError "unexpected guarded or denied memory access")
  let y ← test 8 1 (initial [(3,2^64-1),(4,1)] []) (.paused 9) []
  let z ← test 6 1 (initial [(1,0),(2,2^64-1)] []) (.paused 7) []
  unless word y (bank sp 3) == 0 && word z (bank sp 3) == 0 do throw (IO.userError "ADD/SUB")

private def calls (rom : Array UInt8) (m : LinuxSeed.Module) (start : Nat) : IO Unit := do
  let test := probe rom start m.code 0
  let staged (ws : List Nat) := ws.zipIdx.map fun (v,i) => (524288+i,v)
  match m.slot with
  | 7 =>
    let _ ← test 512 (initial [] (staged [88,0])) .returned [(LENW,0),(NativeElf.base-1,0)]
  | 13 =>
    for ws in [[0,524290,0,0,0],[2,524299,0,0,0,2,1,0,0,0,0,1,524296,524296]] do
      let _ ← test 512 (initial [] (staged ws)) .returned ((524287,(LogicCheck.check ws).toNat)::staged ws)
  | 15 =>
    -- Enter the first iteration and cross the backwards JMP to the test.
    let _ ← test 16 (initial [] []) (.paused 7) [(126,0),(226,0)]
  | 19 =>
    guards rom start m.code
    let _ ← test 0 (initial [] []) (.paused 0) []
    for (ws,v) in [([2,1,0],1),([2,1,256],0),([1,1,0],0)] do
      let _ ← test 32 (initial [] (staged ws)) .returned ((524287,v)::staged ws)
  | _ => pure ()

def main : IO Unit := do
  let rom := (← IO.FS.readBinFile "form").data
  let bs := rom.toList
  unless verify bs do throw (IO.userError "source verification failed")
  let some b := decode bs | throw (IO.userError "Linux seed rejected")
  let table := readTable (unpack bs)
  let mut records := 0
  let mut insns := 0
  for m in b.modules do
    if m.slot ≥ 20 then continue
    let some ptr := table[m.slot]? | throw (IO.userError "bad table index")
    let start := ptr - imageBase
    let mut ip := start
    let mut rest := bs.drop ip
    for i in m.code do
      let mut pos := 0
      for op in ops ip i do
        unless decide (fetch rest pos = some op) do throw (IO.userError s!"decode at {ip+pos}")
        pos := pos + op.len
        insns := insns + 1
      unless 0 < pos && pos ≤ 40 do throw (IO.userError "bad slot length")
      records := records + 1
      rest := rest.drop 40
      ip := ip + 40
    unless decide (fetch bs ip = some .ret) do throw (IO.userError "missing RET")
    calls rom m start
  let changed := bs.set (2560+3) 0
  if verify changed || (decode changed).isSome then throw (IO.userError "changed opcode accepted")
  IO.println s!"PASS live Linux guests: {records} records, {insns} ops, guarded memory, arithmetic, prefixes, calls, mutation"
