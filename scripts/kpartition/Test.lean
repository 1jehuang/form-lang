import FormLang.Sys.KPartition
open FormLang FormLang.Sys Isa ByteMem KPacket KPartition

#print axioms parallel
#print axioms separation
#print axioms total
#print axioms checked
#print axioms disjoint
#print axioms guarded
#print axioms wrong_tenant
#print axioms outcome

private def layout : KPartition.Layout :=
  ⟨fun i => if i then 1 else 0, by intro i j; cases i <;> cases j <;> decide⟩

private def a : Call layout :=
  ⟨false, ⟨⟨0,6,4,by decide⟩,true⟩,
    ⟨⟨2,0,8,by decide⟩,⟨0,7,8,by decide⟩,by decide⟩,
    by intro i; cases i <;> decide, 3,3,4,4⟩

private def b : Call layout :=
  ⟨true, ⟨⟨1,4093,3,by decide⟩,true⟩,
    ⟨⟨2,4,4,by decide⟩,⟨1,4093,3,by decide⟩,by decide⟩,
    by intro i; cases i <;> decide, 3,3,3,3⟩

private def initial : Bytes := fun x => if x < 8192 then 99 else (x - 8192) % 256

private def execute (p : List Instr) : Nat → Int → MSt → IO MSt
  | 0, _, _ => throw (IO.userError "fuel exhausted")
  | fuel+1, pc, s => do
    match fetch p pc with
    | some ins =>
      let (next,t,_) := stepI ins pc s
      execute p fuel next t
    | none =>
      unless pc == p.length do throw (IO.userError "bad exit")
      return s

private def check (jobs : List (Call layout)) (receipt : Nat) (expected : Bytes) : IO Unit := do
  let mut mem := wordView initial
  for j in jobs do
    let t ← execute (code j.channel) 100 0 { start j initial with mem := mem }
    unless t.regs 16 == receipt do throw (IO.userError "wrong receipt")
    mem := t.mem
  for x in [:12288] do
    unless getB (mem (x/8)) (x%8) 1 == expected x do
      throw (IO.userError s!"wrong byte {x}")

def main : IO Unit := do
  let expected := fun x => if 7 ≤ x ∧ x < 10 then x-7 else
    if 8189 ≤ x ∧ x < 8192 then x-8189+4 else initial x
  check [a,b] 3 expected
  check [b,a] 3 expected
  check [b,a,b] 3 expected
  let bad : List (Call layout) := [
    { a with lane := true }, { a with dma := b.dma },
    { a with channel := b.channel, ingress := b.ingress },
    { a with dma := { a.dma with enabled := false } },
    { a with declared := 4, actual := 4 },
    { a with dma := ⟨⟨0,8,4,by decide⟩,true⟩ },
    { a with writeCredit := 2 }, { a with readCredit := 2 },
    { a with actual := 2 }]
  for j in bad do check [j] 0 initial
  IO.println s!"PASS: 3 schedules, {bad.length} denials, 12288 bytes checked per case"
