import FormLang.Machine.VirtualDelivery
import FormLang.Machine.UserWalk
import FormLang.Machine.UserWindow

namespace FormLang.Machine.UserVectors
open Proc UserWalk

private def IO.fail (msg : String) : IO Unit := throw (IO.userError msg)

/-- Even with arbitrary table contents, a successful direct data access
preserves the offset and stays in the admitted high window. -/
theorem window {m : RAM} {root va pa : Word} (h : walk m root va = some pa) :
    0xffff800000400000 ≤ (UserWindow.alias pa).toNat ∧
    (UserWindow.alias pa).toNat < 0xffff8000c0000000 ∧
    (UserWindow.alias pa).toNat % 4096 = va.toNat % 4096 := by
  obtain ⟨lo, hi, off⟩ := bounds h
  rw [UserWindow.nonwrap hi]
  omega

-- Supply indices independently of the walk. Populate even out-of-range
-- parents so an omitted guard cannot hide behind an empty table.
private def check (va : Word) (indices : List Word) (expected : Option Word)
    (flags : Word := 0) (bad : Nat := 5) (flip : Word := 0)
    (leaf : Word := 0x400000) : IO Unit := do
  let pages : List Word := [0x1000, 0x2000, 0x3000, 0x4000, leaf]
  let words := pages.zipIdx.map fun (p,i) =>
    (if i == 0 then p else p ||| flags ||| 7) ^^^ (if i == bad then flip else 0)
  let mut ram : RAM := fun _ => 0
  for parent in words, child in words.tail, idx in indices do
    let base := parent &&& 0x000ffffffffff000
    ram := writeLE ram (0xffff800000000000 + base + idx * 8) child 8
  let got := walk ram (words.headD 0) va
  unless got == expected do
    IO.fail s!"va={va} level={bad} flip={flip} words={words}: {got} expected {expected}"
  if let some pa := expected then
    let addr := 0xffff800000000000 + pa
    let data := writeLE ram addr 0xa5 1
    unless data (UserWindow.alias pa) == 0xa5 && data (direct pa) == 0xa5 && data pa == 0 do
      IO.fail s!"direct alias mismatch at {pa}"

open Session VirtualDelivery

private def deliveryCases : IO Unit := do
  let h : Word := 0xffff800000000000
  let mut m : RAM := fun _ => 0
  -- VA 0x400000 maps the leaf table itself, VA 0x401000 maps data.
  for (a,x) in ([(0x1000,0x2007),(0x2000,0x3007),(0x3010,0x400007),
      (0x400000,0x400007),(0x400008,0x500007)] : List (Word × Word)) do
    m := writeLE m (h+a) x 8
  let b : Ports.Bank := ⟨fun _ => 0, 99, 0x1000, fun _ => false, fun _ => 0, 0⟩
  let xs : Bytes := [(0x401ffe,1),(0x401fff,2),(0x401ffe,3)]
  let log : Bytes := [(0x500ffe,1),(0x500fff,2),(0x500ffe,3)]
  let p : Packet := {
    virtual := xs, arrival := .syscall 100 101 (fun i => if i == .rax then 42 else 17),
    fp := fun i => UInt8.ofNat i.val, fault := 77, error := 6, ip := 11, flags := 12, sp := 13 }
  for miss in [false,true] do
    let q := { p with virtual := xs ++ (if miss then [(0x402000,4),(0x401fff,5),(0x403000,6)] else []) }
    let t := deliver b.cr3 m q.virtual
    let r := request q m b
    let after := update r.writes m
    unless t.log == log && t.denied == (if miss then some (3,0x402000) else none) &&
        r.writes == log.map (fun (a,x) => (h+a,x)) && after (h+0x500ffe) == 3 &&
        after (h+0x500fff) == 2 && r.fault == (if miss then 0x402000 else 77) do
      IO.fail "virtual prefix or CR2 mismatch"
    match r.arrival with
    | .vector j e ip fl sp _ =>
      unless miss && j == 14 && e == 6 && ip == 11 && fl == 12 && sp == 13 do IO.fail "fault frame"
    | .syscall sp fl _ => unless !miss && sp == 100 && fl == 101 do IO.fail "syscall frame"
    for i in [.rax,.r11,.r15] do
      unless regs r.arrival i == regs p.arrival i do IO.fail "register mismatch"
    for i in ([⟨24,by decide⟩,⟨415,by decide⟩] : List RawControl.Field) do
      unless r.fp i == p.fp i do IO.fail "FP mismatch"
  -- No ownership assumption: change byte 2 of PTE 1 before the next walk.
  let t := deliver b.cr3 m [(0x40000a,0x60),(0x401123,9)]
  unless walk m b.cr3 0x401123 == some 0x500123 && t.denied == none &&
      t.log == [(0x40000a,0x60),(0x600123,9)] do IO.fail "stale virtual route"

def run : IO Unit := do
  deliveryCases
  let va := 0x8080604abc
  let idx := [1,2,3,4]
  check va idx (some 0x400abc)
  for bit in [52,53,54,55,56,57,58,63] do
    check va idx (some 0x400abc) (UInt64.ofNat (2^bit))
  check va idx (some 0x400abc) 0x87f0000000000000 4 128
  for i in [1,2,3,4] do
    for mask in [1,2,4] do check va idx none 0 i mask
    if i < 4 then check va idx none 0 i 128
  for i in [0,1,2,3] do
    let p := UInt64.ofNat ((i+1)*4096)
    check va idx none 0 i (p ^^^ 0xc0000000)
    check va idx (some 0x400abc) 0 i (p ^^^ 0xbffff000)
  for i in [0,1,2,3,4] do
    for bit in [32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51] do
      check va idx none 0 i (UInt64.ofNat (2^bit))
    for high in [1:128] do
      check va idx none 0 i (UInt64.ofNat (high * 2^45))
  check va idx none (leaf := 0x3ff000)
  check va idx none (leaf := 0xc0000000)
  check 0x3fffff [0,0,1,511] none
  check 0x400000 [0,0,2,0] (some 0x400000)
  check 0x7fffffffffff [255,511,511,511] (some 0xbfffffff) (leaf := 0xbffff000)
  check 0x800000000000 [256,0,0,0] none
  check 0xffff800000000000 [256,0,0,0] none
  IO.println "UserWalk and direct alias vectors passed"

end FormLang.Machine.UserVectors

def main (_ : List String) : IO Unit := FormLang.Machine.UserVectors.run
