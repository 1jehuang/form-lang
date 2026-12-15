import FormLang.Hardware.Avx2Leaf

/-! Probe raw encodings, not the production encoder. The Python driver checks
each admitted instruction and its exact byte boundaries against GNU objdump. -/
open FormLang.Hardware FormLang.Hardware.Avx2Logic FormLang.Hardware.RegisterFile
open FormLang.Hardware.LogicBlock

private def check (ok : Bool) (message : String) : IO Unit := do
  unless ok do throw (IO.userError message)

private def ret : Bytes := [0xc3]

private def checkLeaves : IO Unit := do
  let andn : Bytes := [0xc4,0x01,0x85,0xdf,0xfc]
  let xor15 : Bytes := [0xc5,0x05,0xef,0xff]
  let innerC3 : Bytes := [0xc5,0xfd,0xdf,0xc3]
  let store : Bytes := [0xc5,0x7e,0x7f,0x3f]
  let state : Vectors := fun r _ => if r == 15 then 0x0f else if r == 12 then 0x33 else 1
  for i in [:64] do
    let f : Features := ⟨i.testBit 5, i.testBit 4, i.testBit 3, i.testBit 2, i.testBit 1, i.testBit 0⟩
    let ready := i &&& 31 == 31 -- SSE2 (bit 5) is not required.
    check (enabled f == ready && (execute f state andn).isSome == ready) s!"feature mask {i}"

  let some code := Avx2Leaf.decode (andn ++ store ++ xor15 ++ innerC3 ++ ret)
    | throw (IO.userError "rejected mixed VEX3/VEX2 leaf")
  check (code == ⟨[⟨.andNot,15,15,12⟩],15,[⟨.bxor,15,15,7⟩,⟨.andNot,0,0,3⟩]⟩) "mixed leaf"
  let mid := code.pre.foldl effect state
  let last := code.post.foldl effect mid
  check (mid code.src 0 == 0x30 && mid 12 0 == 0x33 && last 15 0 == 0x31) "ANDN or aliasing"
  check (Avx2Leaf.decode (innerC3 ++ store ++ ret) == some ⟨[⟨.andNot,0,0,3⟩],15,[]⟩)
    "RET byte inside ModR/M"

  for bad in [[], ret, andn, andn ++ ret, store, store ++ innerC3, store ++ store ++ ret,
      store ++ ret ++ ret, ret ++ store ++ ret, store ++ [0xc2,0,0], store ++ [0xcb],
      store ++ ret ++ [0x90], store ++ [0xc4,0x01,0x85,0xdf] ++ ret,
      -- Reserved vvvv, load, wrong pointer, noncanonical VEX3 store.
      [0xc5,0xf6,0x7f,7] ++ ret, [0xc5,0xfe,0x6f,7] ++ ret, [0xc5,0xfe,0x7f,6] ++ ret,
      [0xc4,0xe1,0x7e,0x7f,7] ++ ret,
      -- Memory operand, XMM width, address-size prefix.
      [0xc5,0xfd,0xdf,3] ++ store ++ ret, [0xc5,0xf9,0xdf,0xc3] ++ store ++ ret,
      [0x67] ++ innerC3 ++ store ++ ret] do
    check (Avx2Leaf.decode bad).isNone s!"accepted malformed leaf {bad}"

private def mnemonic : Gate → String
  | .band => "vpand"
  | .andNot => "vpandn"
  | .bor => "vpor"
  | .bxor => "vpxor"

private def row (out : IO.FS.Handle) (bs : Bytes) (instruction : String) : IO Unit :=
  out.putStrLn s!"{String.intercalate "," (bs.map toString)}\t{instruction}"

private def probeLogic (out : IO.FS.Handle) (bs : Bytes) (admit : Bool) : IO Unit := do
  let decoded := Avx2Logic.decode bs
  if decoded.isSome != admit then throw (IO.userError s!"unexpected logic admission {bs}")
  if let some op := decoded then
    row out bs s!"{mnemonic op.gate} ymm{op.dst.val},ymm{op.a.val},ymm{op.b.val}"

private def enumerateForms (out : IO.FS.Handle) : IO Unit := do
  let opcodes : Bytes := [0xdb,0xdf,0xeb,0xef]
  -- VEX2 and all VEX3 R/X/B combinations for the 0F map, including ignored X and W.
  let prefixes : List Bytes := [0xc5] :: (List.range 8).map fun e => [0xc4,(32*e+1).toUInt8]
  for i in [:256] do
    let v := i.toUInt8
    check ((Avx2Logic.decode [0xc4,v,0x85,0xdf,0xfc]).isSome == (i &&& 31 == 1)) s!"VEX map {v}"
    check ((Avx2Logic.decode [0xc5,0x05,v,0xff]).isSome == opcodes.contains v) s!"opcode {v}"
    for p in ([0xfe,0x7e] : Bytes) do
      let bs := [0xc5,p,0x7f,v]
      let src := Avx2Leaf.storeReg bs
      check (src.isSome == (i &&& 0xc7 == 7)) s!"store ModR/M {bs}"
      if let some r := src then
        check (Avx2Leaf.decode (bs ++ ret) == some ⟨[],r,[]⟩) s!"store-only leaf {bs}"
        row out bs s!"vmovdqu YMMWORD PTR [rdi],ymm{r.val}"
    for op in opcodes do
      for vex in prefixes do
        let header := vex ++ [v,op]
        if i &&& 7 == 5 then -- L=1, pp=01: only register ModR/M is allowed.
          for m in [:256] do probeLogic out (header ++ [m.toUInt8]) (m >= 192)
        else
          probeLogic out (header ++ [0xff]) false
  row out ret "ret"

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "usage: VerticalDecode.lean ROWS.tsv")
  checkLeaves
  IO.FS.withFile path .write enumerateForms
