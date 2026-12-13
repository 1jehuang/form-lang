import FormLang.Sys.KPacket
import FormLang.Backend.X64
open FormLang Isa Sys.KPacket Backend.X64

private def forward : Channel :=
  ⟨⟨1, 4096-1501, 1501, by decide⟩, ⟨3, 4096-1503, 1503, by decide⟩, by decide⟩
private def reverse : Channel :=
  ⟨⟨3, 4096-257, 257, by decide⟩, ⟨1, 4096-257, 257, by decide⟩, by decide⟩

private def writeObj (dir sym : String) (gp : Nat) (c : List Instr) : IO Unit := do
  match object sym c gp with
  | .ok bytes => IO.FS.writeBinFile (dir ++ "/" ++ sym ++ ".o") bytes
  | .error e => throw (IO.userError e)

def main (args : List String) : IO Unit := do
  let [dir,raw] := args | throw (IO.userError "expected directory and arena GP")
  let some gp := raw.toNat? | throw (IO.userError "invalid GP")
  let emit := fun sym => writeObj dir sym gp
  let c := code forward
  emit "forward_packet" c
  emit "reverse_packet" (code reverse)
  emit "small_src" (code ⟨⟨1,2595,13,by decide⟩,forward.dst,by decide⟩)
  emit "small_dst" (code ⟨forward.src,⟨3,2593,19,by decide⟩,by decide⟩)
  -- Mutate real instructions before native lowering, preserving branch offsets.
  emit "ignore_send" <| c.map fun
    | .basic (.sub 18 17 2) => .basic (.li 18 0)
    | i => i
  emit "ignore_receive" <| c.map fun
    | .basic (.sub 18 17 3) => .basic (.li 18 0)
    | i => i
  emit "ignore_truncation" <| c.map fun
    | .basic (.sub 18 0 1) => .basic (.li 18 0)
    | i => i
  emit "wrong_owner" <| c.map fun
    | .basic (.li 21 _) => .basic (.li 21 4096)
    | i => i
  emit "short_copy" <| c.map fun
    | .basic (.sub 0 0 17) => .basic (.li 0 0)
    | i => i
  emit "stray_read" <| c.map fun
    | .basic (.sub 19 1 0) => .basic (.ldw .b1 19 2)
    | i => i
