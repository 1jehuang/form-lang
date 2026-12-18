import FormLang.Stage2.LinuxPack

/-! Standalone regression, not part of the proof or a native CPU test.
Run `lake env lean --run FormLang/Stage2/LinuxPackCheck.lean`. Decode
`./form`, drive `tick` to each boundary, and observe physical RAM with
dirty scratch words and noncontiguous translated pages. -/
open FormLang Stage2 LinuxPack
open Backend.X64 (XSt)
open LinuxPort (addr)
open LinuxSeed (hostWords hostBase)

private def dirty : Nat := 0xdeadbeefcafebabe
private def data : Nat := 100351 -- last qword of a page
private def scratch : Nat := 10000000
private def frame (page : Nat) := 0x1000000 + 8192*page
private def phys (word : Nat) := frame (X86.vpn (addr word)) + addr word % 4096

private def initial (q : Request) (src : List Nat) (zero : Option Nat) (mapped : Bool) : XSt :=
  let slots : List (Nat × Nat) := [(9995,q.dst),(9996,q.src),(9997,q.count),(9998,q.width)]
  let payload := (List.range src.length).map fun i => (q.src+i,src[i]!)
  let cells : List (Nat × Nat) := slots ++ payload ++ zero.toList.map (·,0)
  let words := cells.map fun (i,v) => (phys i,v)
  { m := {
      reg := fun r => if r = 2 then q.dir.id else if r = 14 then hostWords
        else if r = 15 then hostBase else dirty
      mem := fun a => (words.lookup a).getD dirty
      cr3 := 0, btb := fun _ => none, specCtrl := 0, cpl := 3
      tlb := fun _ page => some (frame page +
        if mapped || page == X86.vpn (addr 9980) then 70 else 64) } }

private def drive (program : Option Code) : Nat → Nat → XSt → Option (Nat × XSt)
  | 0, _, _ => none
  | fuel+1, pc, x => do
    let (op,len) ← fetch program pc
    match op with
    | .ret | .syscall => return (pc,x)
    | _ =>
      let (next,y) ← tick op pc len x
      drive program fuel next y

private def check (program : Option Code) (q : Request) (src expected : List Nat) (stop : Nat)
    (zero : Option Nat := none) (mapped : Bool := true) : IO XSt := do
  let x := initial q src zero mapped
  let some (pc,y) := drive program 256 0x180 x | throw (IO.userError s!"stalled: {repr q}")
  unless pc == stop && y.r 2 == q.dir.id && y.r 14 == hostWords && y.r 15 == hostBase &&
      y.r 4 == dirty && !y.df do throw (IO.userError s!"bad boundary {pc}: {repr q}")
  if stop == 0x177 then
    unless y.r 0 == 60 && y.r 7 == 125 do throw (IO.userError "expected exit(125)")
  else
    let input := if q.dir == .pack then 8 else q.width
    let output := if q.dir == .pack then q.width else 8
    unless y.r 1 == 0 && y.r 6 == addr q.src + input*q.count &&
        y.r 7 == addr q.dst + output*q.count do throw (IO.userError s!"bad cursors: {repr q}")
  let observe (i : Nat) := y.m.mem (phys i)
  let actual := (List.range expected.length).map fun i => observe (q.dst+i)
  unless actual == expected && observe (q.dst-1) == dirty && observe (q.dst+expected.length) == dirty &&
      (List.range src.length).all (fun i => observe (q.src+i) == src[i]!) do
    throw (IO.userError s!"wrong patch {actual} vs {expected}: {repr q}")
  return y

private def roundtrip (program : Option Code) (k : Nat) (ws : List Nat) (packPC unpackPC : Nat) :
    IO Unit := do
  let some bs := HostPacking.pack k ws | throw (IO.userError "bad fixture")
  let some s := HostPacking.measure data bs.length k | throw (IO.userError "bad span")
  let padded := (List.range (s.last+1)).map (HostPacking.paddedWord bs)
  let _ ← check program (packRequest data k s) ws padded packPC (some (scratch+s.last))
  -- Reads have no padding guarantee. Poison every byte beyond `size`.
  let raw := bs ++ List.replicate (8 - bs.length%8) 0xf3
  let input := HostPacking.unpack 8 raw (s.last+1)
  let _ ← check program (unpackRequest data k s) input ws unpackPC

private def faults (program : Option Code) : IO Unit := do
  let a ← check program ⟨.pack,scratch,data,3,1⟩ [7,257,42] [0xdeadbeefcafeba07] 0x177
  let b ← check program ⟨.pack,scratch,data,3,4⟩ [0x89abcdef,0x100000042,17]
    [0x0000004289abcdef] 0x177
  let c ← check program ⟨.pack,scratch,data,2,4⟩ [0x1000000ee,1] [0xdeadbeef000000ee] 0x177
  unless a.r 1 == 2 && b.r 1 == 2 && c.r 1 == 2 && a.r 6 == addr (data+2) &&
      b.r 6 == addr (data+2) && c.r 6 == addr (data+1) do
    throw (IO.userError "advanced past a rejected element")
  -- Only the command page is accessible on these guard and empty paths.
  for q in [Request.mk .pack scratch data 1 2, ⟨.unpack,data,scratch,1,0⟩,
      ⟨.pack,scratch,hostWords,0,4⟩, ⟨.unpack,hostWords,scratch,0,0⟩,
      ⟨.pack,hostWords-1,data,2,1⟩, ⟨.unpack,data,hostWords-1,2,1⟩,
      ⟨.pack,scratch,data,2^64-1,1⟩] do
    let _ ← check program q [] [] 0x177 none false
  for dir in [Direction.pack,.unpack] do
    let _ ← check program ⟨dir,scratch,data,0,2^64-1⟩ [] [] 0x251 none false
  let denied := initial ⟨.pack,scratch,data,1,8⟩ [] none false
  unless (drive program 256 0x180 denied).isNone do
    throw (IO.userError "a denied payload access reached a terminal boundary")

def main : IO Unit := do
  let seed := (← IO.FS.readBinFile "form").data.toList
  let program := image seed
  unless LinuxSeed.Live.verify seed && program == some code do
    throw (IO.userError "live seed failed verification or transfer decode")
  let changed := seed.set 0x238 0
  if LinuxSeed.Live.verify changed || image changed == program then
    throw (IO.userError "changed LODSQ was accepted")
  roundtrip program 1 [0,255,128,17,0,254,3,5,35] 0x227 0x232
  roundtrip program 1 [7,6,5,4,3,2,1,0] 0x227 0x232
  roundtrip program 4 [0x12345678,0xffffffff,0x80000000] 0x247 0x24d
  roundtrip program 4 [0,0x08070605] 0x247 0x24d
  roundtrip program 8 [0,2^64-1,0xff00ff00ff00ff00] 0x251 0x251
  roundtrip program 4 [] 0x251 0x251
  faults program
  IO.println "PASS live Linux seed: commands 5/6, widths 1/4/8, padding, partial stores, guards, denied access"
