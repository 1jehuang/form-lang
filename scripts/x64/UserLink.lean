import Lean
import FormLang.Backend.X64UserCopyPaged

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

/-- The page starting at 4096 has a U/W/P entry at each level and
maps to 0x5000. Its neighbor is absent. AC permits the supervisor read.
The direct-map destination at 0x2000 must not be used as a page table. -/
private def walking (ac : Bool) (src n : Nat) : XSt :=
  let st := start n
  {st with m := {st.m with
    ac := ac, cr3 := 0x9000
    reg := X86.upd st.m.reg 6 src
    mem := fun p => match p with
      | 0x9000 => 0xa007
      | 0xa000 => 0xb007
      | 0xb000 => 0xc007
      | 0xc001 => 0x5007
      | _ => 0}}

private def patternRAM : Hardware.MemoryAccess.Ram := fun p => UInt8.ofNat (p % 256)

private theorem firstPage : First (snapshot (walking true 8184 2).m 0x10000 patternRAM) 8184 2 1 := by
  refine ⟨by decide,?_,fun _ => rfl⟩
  intro i hi
  obtain rfl : i = 0 := by omega
  change snapshot (walking true 8184 2).m 0x10000 patternRAM 8184 ≠ none
  rw [show snapshot (walking true 8184 2).m 0x10000 patternRAM 8184 = some 0xfffefdfcfbfaf9f8 from rfl]
  decide

/-- Copy the last eight bytes of one page, then take the first fault on
the next page. Prove that the failed word did not alter the output. -/
private theorem pageFault :
    let t := walking true 8184 2
    ∃ u, u.r 0 = 1 ∧ u.m.mem 8200 = 0 ∧ CopiedWord t.m 0x10000 patternRAM 8184 (u.m.mem 8192) ∧
      Trace sample (snapshot t.m 0x10000 patternRAM) sample.base t u 13 ([8184,8192],[dst]) ∧
      Denied sample 0x10000 patternRAM t u 8184 2 1 := by
  let t := walking true 8184 2
  have grant := tight_owns (s := 8184) (d := dst) (n := 2) (snapshot t.m 0x10000 patternRAM)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨u,j,first,ax,tr,values,frame,denied,_⟩ := paged (t := t) sampleOK grant rfl rfl rfl (by decide)
  have eq := first.unique firstPage
  subst j
  have untouched := frame 8200 (by intro i hi; unfold dst; omega)
  exact ⟨u,ax,untouched,values 0 (by decide),tr,denied (by decide)⟩

open Lean in
run_meta do
  for name in #[``sampleOK, ``success, ``fault, ``pageFault] do
    for ax in ← collectAxioms name do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError m!"unexpected axiom {ax} in {name}"

/-- Compare byte-PC execution to an independently supplied word prefix.
All fixtures use the same initially empty destination at direct-map offset 8192. -/
private def checkRun (m : Image) (entry : XSt) (view : View) (j : Nat)
    (word : Nat → Nat) : IO Unit := do
  let n := entry.r 2
  let mut pc : Int := m.base
  let mut state := entry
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
          reads.toList == List.range' (entry.r 6) expected 8 &&
          writes.toList == List.range' (X86.KBASE+8192) j 8 do
        throw <| IO.userError s!"unexpected copy trace {n}/{j}"
      for i in [:n+1] do
        unless state.m.mem (8192+8*i) == (if i < j then word i else 0) do
          throw <| IO.userError s!"wrong destination word {i} of {n}/{j}"
      return
    let some (nextPC,out,cost) := tick m view pc state | throw <| IO.userError "stuck before RET"
    if cost == 0 then
      unless retired == 8*j+4 && pc == m.base+29 && nextPC == m.base+51 &&
          state.r 6 == entry.r 6+8*j && state.r 2 == n-j do
        throw <| IO.userError "wrong recovery"
      faults := faults+1
    retired := retired+cost
    pc := nextPC
    state := out
  throw <| IO.userError "linked run did not finish"

private def checkWalks (m : Image) : IO Unit := do
  let atEnd := walking true 8184 2
  let atStart := walking true 4096 1
  let smap := walking false 4096 1
  let pkru := {atStart with m := {atStart.m with pkru := 1}}
  let cold := snapshot atStart.m 0x10000 patternRAM
  unless cold 4096 == some 0x0706050403020100 &&
      snapshot atEnd.m 0x10000 patternRAM 8184 == some 0xfffefdfcfbfaf9f8 do
    throw <| IO.userError "wrong mapped source bytes"
  checkRun m atStart cold 1 (fun _ => 0x0706050403020100)
  checkRun m atEnd (snapshot atEnd.m 0x10000 patternRAM) 1 (fun _ => 0xfffefdfcfbfaf9f8)
  -- Whole-word rejection even when only the last byte fails the RAM bound.
  for (t,cap,bad) in [(smap,0x10000,Hardware.MemoryAccess.Error.fault .permission 4096),
      (pkru,0x10000,.fault .permission 4096), (atStart,0x5007,.fault .physicalBounds 4103)] do
    let .error reason := Hardware.MemoryAccess.load (Hardware.PagedRam.env t.m cap) patternRAM 4096 8
      | throw <| IO.userError "rejected span appeared readable"
    unless reason == bad do throw <| IO.userError "wrong reason for missing word"
    checkRun m t (snapshot t.m cap patternRAM) 0 (fun _ => 0)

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
      -- Only the first missing word is absent. Every later word is readable.
      checkRun m (start n) (viewAt j) j (fun i => 4097+8*i)
      runs := runs+1
  checkWalks m
  IO.println s!"User copy: 55 linked bytes, 12 fixup bytes, {runs} partial-view and 5 paged traces, 67 byte edits, 4 bad layouts and both linked mutants rejected"
