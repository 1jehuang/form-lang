import FormLang.Sys.KOwnedMap
import FormLang.Sys.KProcess
import FormLang.Sys.KStore
import FormLang.Sys.KPacket
import FormLang.Backend.X64
open FormLang Isa Sys Backend.X64

-- Supervisor identity-map words and bytes. All page assignments are also
-- linker assertions. The two fixture roles are parent and child of one job.
private def channel : KPacket.Channel :=
  ⟨⟨273, 256, 8, by decide⟩, ⟨263, 264, 8, by decide⟩, by decide⟩

private def emitOne (dir name : String) (code : List Instr) (gp : Nat := 0) : IO Unit := do
  match object name code gp with
  | .ok obj => IO.FS.writeBinFile (dir ++ "/" ++ name ++ ".o") obj
  | .error e => throw (IO.userError e)

def main (args : List String) : IO Unit := do
  let dir := args.head!
  emitOne dir "clone_arena" (KClone.code (0x200000 / 8))
  emitOne dir "store_parent" (KStore.code ⟨0,64,true⟩) 0x180000
  emitOne dir "store_child" (KStore.code ⟨1,64,true⟩) 0x180000
  emitOne dir "send_child" (KPacket.code channel)
  for (name, op) in [("stage", KProcess.Op.stage), ("finish", .finish), ("exit", .exit), ("reap", .reap)] do
    emitOne dir ("proc_" ++ name) (KProcess.code 1 op) 0x1b0000
  emitOne dir "proc_ready" (compile (gen (KProcess.eligible 1))) 0x1b0000
  emitOne dir "frame_parent" (KOwnedMap.code 0 true) 0x1c0000
  emitOne dir "frame_child" (KOwnedMap.code 1 true) 0x1c0000
  emitOne dir "frame_drop" (KOwnedMap.code 1 false) 0x1c0000
