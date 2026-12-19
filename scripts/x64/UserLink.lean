import Lean
import FormLang.Backend.X64UserCopySafety

/-! Read the linked harness images, not the assembly or the original ELF
objects. Exercise the theorem's actual byte-PC executor up to RET. -/
open FormLang FormLang.Backend.X64 FormLang.Backend.X64.UserLink

private def parseImage (s : String) : Option Image := do
  let base :: table :: bytes ← (s.splitOn " ").mapM String.toNat? | none
  guard (bytes.all (· < 256))
  let raw := bytes.map UInt8.ofNat
  return ⟨base,raw.take 55,table,raw.drop 55⟩

private def start (n : Nat) : XSt :=
  { m := { reg := fun r => if r = 7 then X86.KBASE+8192 else if r = 6 then 4096
                        else if r = 2 then n else 1234
           mem := fun _ => 0
           cr3 := 0, tlb := fun _ _ => none, btb := fun _ => none, specCtrl := 0 } }

/- One actual link layout for nonvacuity. The run-time check below reads
and validates the current link independently, without fixing its layout. -/
private def sample : Image :=
  ⟨0x1810,[0x49,0xb8,8,0,0,0,0,0,0,0,0x49,0xb9,1,0,0,0,0,0,0,0,
    0x48,0x85,0xd2,0x0f,0x84,0x16,0,0,0,0x48,0x8b,6,0x48,0x89,7,0x4a,0x8d,0x34,6,
    0x4a,0x8d,0x3c,7,0x4c,0x29,0xca,0xe9,0xe1,0xff,0xff,0xff,0x48,0x89,0xd0,0xc3],
   0x2120,[0x0d,0xf7,0xff,0xff,0x1f,0xf7,0xff,0xff,0,0,0,0]⟩

private theorem sampleOK : sample.check = true := by decide
private def dst := X86.KBASE+8192
private def viewAt (j : Nat) : View := fun p => if p = 4096+8*j then none else some (p+1)
private theorem owns3 (v : View) : Owns (tight v 4096 dst 3) v 4096 dst 3 :=
  tight_owns _ (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem success : ∃ u, u.r 0 = 0 ∧
    Trace sample (viewAt 3) sample.base (start 3) u 29
      ([4096,4104,4112],[dst,dst+8,dst+16]) ∧
    (∀ pc v c, Run sample (viewAt 3) sample.base (start 3) pc v c →
      Safe (tight (viewAt 3) 4096 dst 3) (viewAt 3) sample 4096 3 3 pc v) ∧
    ∀ r : Rival 4096 3, 3 ≤ (r.reads (viewAt 3)).length :=
  installed (t := start 3) sampleOK (owns3 (viewAt 3)) rfl rfl rfl (by decide)

/-- The second read really is reached. Its missing word is not validated
as initialized, the third is never probed, and only the first is written. -/
private theorem fault : ∃ u v, u.r 0 = 2 ∧
    Trace sample (viewAt 1) sample.base (start 3) u 13 ([4096,4104],[dst]) ∧
    Run sample (viewAt 1) sample.base (start 3) (sample.loc 4) v 12 ∧ v.r 6 = 4104 ∧
    ¬Runtime.Memory.Valid W64 ((tight (viewAt 1) 4096 dst 3).read (v.r 6)) ∧
    tick sample (viewAt 1) (sample.loc 4) v = some (sample.loc 10,v,0) ∧
    tick sample (viewAt 1) (sample.loc 10) v = some (sample.loc 11,u,1) ∧
    ∀ r : Rival 4096 3, 2 ≤ (r.reads (viewAt 1)).length := by
  have grant := owns3 (viewAt 1)
  obtain ⟨u,ax,tr,_,least⟩ := installed (t := start 3) sampleOK grant rfl rfl rfl (by decide)
  have early : First (viewAt 1) 4096 3 1 := counted (viewAt 1) 4096 3
  obtain ⟨v,run,_,addr,_,bad,fix,ret⟩ := first_fault sampleOK grant early (by decide) tr
  exact ⟨u,v,ax,tr,run,addr,bad,fix,ret,least⟩

open Lean in
run_meta do
  for name in #[``sampleOK, ``success, ``fault] do
    for ax in ← collectAxioms name do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError m!"unexpected axiom {ax} in {name}"

/-- There is exactly one inaccessible word if j < n. Later words stay
available: the trace must contain no further architectural reads. -/
private def checkRun (m : Image) (n j : Nat) : IO Unit := do
  let view := viewAt j
  let mut pc : Int := m.base
  let mut state := start n
  let mut retired := 0
  let mut reads := #[]
  let mut writes := #[]
  let mut faults := 0
  for _ in [:8*n+7] do
    let some (ins,w) := m.fetch pc | throw <| IO.userError "failed user fetch"
    let (rs,ws) := observe ins state ([],[])
    reads := reads ++ rs.toArray
    writes := writes ++ ws.toArray
    if ins == .ret then
      let expected := j + (if j < n then 1 else 0)
      unless w == 1 && pc == m.base+54 && (tick m view pc state).isNone &&
          retired == 8*j+5 && faults == expected-j && state.r 0 == n-j &&
          reads.toList == List.range' 4096 expected 8 &&
          writes.toList == List.range' (X86.KBASE+8192) j 8 do
        throw <| IO.userError s!"unexpected copy trace {n}/{j}"
      for i in [:n+1] do
        unless state.m.mem (8192+8*i) == (if i < j then 4097+8*i else 0) do
          throw <| IO.userError s!"wrong destination word {i} of {n}/{j}"
      return
    let some (nextPC,out,cost) := tick m view pc state | throw <| IO.userError "stuck before RET"
    if cost == 0 then
      unless pc == m.base+29 && nextPC == m.base+51 do throw <| IO.userError "wrong recovery"
      faults := faults+1
    retired := retired+cost
    pc := nextPC
    state := out
  throw <| IO.userError "linked run did not finish"

private def flipByte (bytes : List UInt8) (i : Nat) := bytes.modify i (· ^^^ 1)

def main (args : List String) : IO Unit := do
  let some [m,noTable,land] := args.mapM parseImage | throw <| IO.userError "expected three images"
  unless m.check && m.text.length == 55 && m.record.length == 12 do
    throw <| IO.userError "linked leaf does not meet the image check"
  unless noTable.text == m.text && noTable.record.isEmpty && !noTable.check &&
      land.text == m.text && land.fields == some ((land.base : Int)+29,(land.base : Int)+54) && !land.check do
    throw <| IO.userError "incorrect linked fault controls"
  -- A present table with the wrong target is not equivalent to no table.
  -- At the first missing word it skips the result move, leaving stale RAX.
  let v := start 3
  unless noTable.fetch (noTable.loc 4) == some (.ld 0 6,3) &&
      (tick noTable (viewAt 0) (noTable.loc 4) v).isNone do
    throw <| IO.userError "missing table did not block the faulting load"
  let some (q,t,c) := tick land (viewAt 0) (land.loc 4) v
    | throw <| IO.userError "wrong-landing control did not reach its bad target"
  unless q == land.loc 11 && c == 0 && land.fetch q == some (.ret,1) &&
      t.r 0 == 1234 && t.r 0 != t.r 2 do
    throw <| IO.userError "wrong-landing control did not leave a stale count"
  for i in [:m.text.length] do
    if ({m with text := flipByte m.text i} : Image).check then
      throw <| IO.userError s!"accepted text edit at {i}"
  for i in [:m.record.length] do
    if ({m with record := flipByte m.record i} : Image).check then
      throw <| IO.userError s!"accepted table edit at {i}"
  let high := W64 - (max m.base m.table + 128)
  for off in [4096,high-high%4] do
    unless ({m with base := m.base+off, table := m.table+off} : Image).check do
      throw <| IO.userError "failed common relocation"
  for bad in [{m with base := m.base+4}, {m with table := m.table+4},
      {m with base := m.base+W64, table := m.table+W64}, {m with record := m.record ++ [0]}] do
    if bad.check then throw <| IO.userError "accepted invalid layout"
  let mut runs := 0
  for n in [0,1,2,3,8,17,64] do
    for j in [:n+1] do
      checkRun m n j
      runs := runs+1
  IO.println s!"User copy: 55 linked bytes, 12 fixup bytes, {runs} exact traces, 67 byte edits, 4 bad layouts and both linked mutants rejected"
