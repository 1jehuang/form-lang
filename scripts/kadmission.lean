import FormLang.Sys.KAdmission

open FormLang FormLang.Isa FormLang.Sys FormLang.Sys.Kernel FormLang.Sys.KAdmission

#print axioms transition_spec
#print axioms machine_safe
#print axioms reject

private def a : Tenant := 0
private def z : Tenant := 65535

private def attempt (m : Mem) (caller target : Tenant) (b : Bool) (op : Op)
    (epoch amount : Nat) (accept : Bool) : IO Mem := do
  let s : MSt := ⟨fun i => if i = 0 then epoch else if i = 1 then amount else 99,
    upd m CUR (rec caller.val)⟩
  let some (u,c) := Isa.exec 128 (transition target b op) s
    | throw <| IO.userError "interpreter failed"
  let label := s!"caller={caller.val} target={target.val} slot={b} phase={op.before} epoch={epoch} amount={amount}"
  unless u.regs 16 == (if accept then 1 else 0) && c.get .store == (if accept then 3 else 0) do
    throw <| IO.userError s!"unexpected admission/store count: {label}"
  let expected := if accept then commit target b op s else s.mem
  for j in [CUR, rec a.val, rec z.val, row a - 1, row z + 7] ++
      (List.range 7).flatMap (fun i => [row a + i, row z + i]) do
    unless u.mem j == expected j do
      throw <| IO.userError s!"unexpected word {j}: {label}"
  return u.mem

def main : IO Unit := do
  let m := upd (upd (fun _ => 0) (row a) 10) (row z) maxWord
  let call := fun m => attempt m a a false
  let _ ← call m .dispatch 0 6 false
  let _ ← call m .reserve 0 0 false
  let _ ← call m .reserve 1 6 false
  let m ← call m .reserve 0 6 true
  let _ ← call m .reserve 0 6 false
  let _ ← call m .finish 0 6 false
  let _ ← attempt m z a false .dispatch 0 6 false
  let _ ← call m .dispatch 0 5 false
  let _ ← call m .dispatch 0 7 false
  let _ ← attempt m a a true .reserve 0 5 false
  let m ← attempt m a a true .reserve 0 4 true
  let m ← call m .dispatch 0 6 true
  let _ ← call m .dispatch 0 6 false
  let _ ← attempt m z a false .finish 0 6 false
  let _ ← call m .finish 0 1 false
  let m ← call m .finish 0 6 true
  let _ ← call m .reserve 0 6 false
  let _ ← call m .reserve 1 7 false
  let m ← call m .reserve 1 6 true
  let _ ← call m .dispatch 0 6 false
  let m ← call m .dispatch 1 6 true
  let _ ← call m .finish 0 6 false
  -- Other tenant can spend its entire reservation despite a full first row.
  let last := fun m => attempt m z z true
  let m := upd m (slot z true + 1) (maxWord - 1)
  let _ ← last m .reserve (maxWord - 1) (maxWord + 1) false
  let m ← last m .reserve (maxWord - 1) maxWord true
  let _ ← attempt m z z false .reserve 0 1 false
  let _ ← attempt m z z false .reserve 0 maxWord false
  let _ ← attempt m a z true .dispatch (maxWord - 1) maxWord false
  let m ← last m .dispatch (maxWord - 1) maxWord true
  let m ← last m .finish (maxWord - 1) maxWord true
  let _ ← last m .reserve maxWord 1 false
  let _ ← last m .reserve 0 1 false
  let _ ← attempt (upd m (row z) (maxWord + 1)) z z false .reserve 0 1 false
  IO.println "KAdmission lifecycle, isolation, replay and overflow controls passed"
