import FormLang.Backend.X64Guest

/- Run after `lake build FormLang.Backend.X64Guest`:
   lake env lean --run scripts/kguest/X64Guest.lean -/
open FormLang FormLang.Sys FormLang.Backend.X64

#print axioms guest_safe
#print axioms guest_loaded
#print axioms guest_refines

-- Drive the same fetch, control and data semantics as XSteps, not Sys.run.
private def check (a : Nat) (words : List Nat) (gas : Nat) : IO Unit := do
  let p := 37
  let mem := fun j => if j < p then 99 else words[j-p]?.getD 77
  let m : X86.MSt := {
    reg := fun | 7 => a | 6 => p | 2 => words.length | 1 => gas | 15 => X86.KBASE | _ => 0xdead
    mem := fun pa => mem (pa / 8)
    cr3 := 0, tlb := fun _ _ => none, btb := fun _ => none, specCtrl := 0 }
  let expected := KGuest.interpret mem a p words.length gas
  let mut x : XSt := { m, cf := true, zf := true }
  let mut pc : Int := 0
  for _ in [:95 * min words.length gas + 61] do
    let some i := fetchX guestProgram pc | throw <| IO.userError s!"bad pc {pc}"
    if i == .ret then
      unless pc == (start KInvoke.guestCode KInvoke.guestCode.length : Nat) &&
          x.r 8 == (if expected.isSome then 1 else 0) && x.r 9 == expected.getD 0 do
        throw <| IO.userError s!"a={a} words={words} gas={gas}: pc={pc}, r8={x.r 8}, r9={x.r 9}"
      return
    let some dst := next i pc x | throw <| IO.userError "unexpected exit"
    x := exec1 i x
    pc := dst
  throw <| IO.userError "exceeded retired bound"

def main : IO Unit := do
  for a in [:256] do
    check a [] 0
    check a [0] 1
    check a [1] 1
    check a [2] 1
    check a [1,0,2] 3
    check a [1,0,2] 2
    check a [2,255] 2
  check 42 [2^64-1] 1
  check 255 (List.replicate 256 1) 256
  IO.println "x64 guest: 1794 model executions matched KGuest.interpret"
