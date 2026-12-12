import FormLang.Sys.TsoReclaim

open FormLang.Sys.TsoReclaim

private def snapshot (ack : Nat) (holds : Bool) : State :=
  { mem := fun _ => 0, buf := fun _ => [], req := 0, ack, holds,
    sampled := fun _ => False, flushed := fun _ => False, checked := False,
    published := fun _ => False,
    cpu := ⟨fun _ => none, fun _ => 0, fun _ => False, none⟩ }

def main : IO Unit := do
  let values : List Nat := [0,1,2,2^64-2,2^64-1]
  for a in values do
    for b in values do
      for i in [0,1] do
        for flag in [false,true] do
          let block := blocks 0 i (some b) (snapshot a flag)
          let leaf : Leaf := ⟨4096,0,1,a⟩
          let receipt : Receipt := ⟨4096 + i*4096,b,flag⟩
          let release := @decide (mayRetire leaf receipt) (by unfold mayRetire; infer_instance)
          IO.println s!"{block} {release}"
