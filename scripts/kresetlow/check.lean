import Lean
import FormLang.Backend.X64ResetLow

open FormLang Backend.X64 Sys.KBootPages Scrub.Low

-- Deliberately dirty both jobs, with a nonconstant peer pattern. Cache only
-- the two target frames and the supervisor save page in this PCID.
private def dirty (j : Tenant) : XSt := { m := {
  reg := fun q => if q = 7 then first j else if q = 6 then 1024 else
    if q = RSP then stack j else 123+q
  mem := fun a => if a = root j*4096 then (root j+1)*4096+39 else
    if a = (root j+1)*4096 then (root j+2)*4096+39 else
    if a = (root j+2)*4096 then 227 else 0xabcdef1234567890 + a
  cr3 := root j*4096
  tlb := fun q v => if q = 0 ∧ (v = root j+4 ∨ v = root j+5 ∨ v = root j+9)
    then some (X86.enc (leaf j (v*4096)) true) else none
  btb := fun _ => none
  specCtrl := 0 } }

private theorem active (j : Tenant) : Active j (dirty j) := by
  refine ⟨?_,rfl,?_⟩
  · cases j <;> exact ⟨rfl,rfl,rfl,rfl⟩
  intro a ha
  have pg : a/4096 = root j+4 ∨ a/4096 = root j+5 ∨ a/4096 = root j+9 := by
    unfold used privateByte stack at ha; omega
  simp [dirty,X86.look,X86.pcid,X86.vpn,pg,leaf]

private theorem witness (j : Tenant) : ∃ y, XSteps Scrub.reset 0 (dirty j) 28 y 11283 ∧
    (∀ a, privateByte j a → byte y a = 0) ∧
    ∀ a, privateByte (peer j) a → byte y a = byte (dirty j) a := by
  obtain ⟨y,r,_,_,_,_,z,p,_⟩ := Scrub.Low.execute (active j) rfl rfl rfl
  exact ⟨y,r,z,p⟩

open Lean in
run_meta do
  let proofs := #[``Scrub.native_lowers, ``Scrub.reset_encoded, ``Scrub.reset_decoded,
    ``Scrub.reset_branches, ``Scrub.linked_decode, ``Scrub.Low.wrapped, ``Scrub.Low.walk,
    ``Scrub.Low.tables_preserved, ``Scrub.Low.execute, ``Scrub.Low.paired, ``witness]
  for n in proofs do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError m!"unexpected dependency in {n}: {ax}"
  logInfo m!"{proofs.size} proofs passed transitive dependency checks"

private def simulate (j : Tenant) : IO Unit := do
  let x := dirty j
  let mut y := x
  let mut pc : Int := 0
  for _ in [:11283] do
    let some i := fetchX Scrub.reset pc | throw (IO.userError "bad PC")
    let some q := next i pc y | throw (IO.userError "early return")
    pc := q
    y := exec1 i y
  unless pc == 28 && y.r RSP == stack j && y.m.cr3 == x.m.cr3 &&
      y.m.mem (stack j) == x.m.mem (stack j) && saved.all (fun q => y.r q == x.r q) do
    throw (IO.userError "return state")
  for i in [:8192] do
    let a := 8*first j+i
    let p := 8*first (peer j)+i
    unless byte y a == 0 && byte y p == byte x p do
      throw (IO.userError s!"physical byte mismatch at offset {i}")
  IO.println s!"CR3 {x.m.cr3}: 11283 instructions, 8192 cleared bytes, 8192 unchanged peer bytes"

def main : IO Unit := do
  let b ← IO.FS.readBinFile ".lake/serverless/paired.elf"
  unless Architecture.PairedImage.accept b && Placement.layout b .a && Placement.layout b .b do
    throw (IO.userError "paired image rejected")
  for j in [Tenant.a,.b] do
    simulate j
