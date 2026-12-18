import KBootQuota

open FormLang Isa Sys Architecture KAdmission KBootQuota

#print axioms paired
#print axioms ingress
#print axioms Call.exact
#print axioms stale

private def ensure (ok : Bool) (name : String) : IO Unit := do
  unless ok do throw (IO.userError name)

private def resetAt (m : Mem) (p count : Nat) : IO Mem := do
  let some (u,c) := Isa.exec 100000 KScrub.scrub (args id m p count)
    | throw (IO.userError "reset fuel")
  ensure (c.get .store == count && u.mem (p-1) == m (p-1) && u.mem (p+count) == m (p+count)) "reset frame"
  for j in [p,p+2,p+count/2,p+count-1] do ensure (u.mem j == 0) "reset range"
  return u.mem

private def invoke (m : Mem) (i : Bool) (op : Op) (ok : Bool) (epoch := 0) : IO Mem := do
  let s := args id (arena m) epoch (m (saved i))
  let some (u,c) := Isa.exec 128 (transition (idOf i) false op) s
    | throw (IO.userError "admission fuel")
  ensure (u.regs 16 == ok.toNat && c.get .store == (if ok then 3 else 0)) "decision/stores"
  let n := fun j => if j < base then m j else u.mem (j-base)
  for j in [addr false - 1 : addr true + 8] do
    if !ok || j ≤ addr i || addr i + 3 < j then ensure (n j == m j) "frame"
  ensure (n (base + Kernel.CUR) == m (base + Kernel.CUR)) "CUR"
  return n

private def checkRow (m : Mem) (i : Bool) (p e q : Nat) : IO Unit := do
  ensure ((List.range 7).map (fun j => m (addr i + j)) == [257,p,e,q,0,0,0]) "row"

private def dispatch (m : Mem) (i keep : Bool) : IO Mem := do
  let s := BootExecution.setup ⟨id,m⟩ i keep
  let some (u,_) := Isa.exec 5 BootDispatch.dispatch s | throw (IO.userError "dispatch fuel")
  ensure (u.mem (BootPair.slot i) == BootPair.resume i keep) "token"
  for j in [false,true] do
    ensure (u.mem (saved j) == m (saved j)) "saved charge frame"
    for k in [:7] do ensure (u.mem (addr j+k) == m (addr j+k)) "dispatcher quota frame"
  return u.mem

private def exercise (a b : Nat) (first : Bool) : IO Unit := do
  let len := fun i : Bool => if i then b else a
  let mut m ← resetAt (upd (upd (fun _ => 99) (data false+2) a) (data true+2) b) 0xc0040 14
  for i in [false,true] do
    let q := len i + 1
    m := setup m i
    ensure (m (saved i) == q) "reservation"
    let _ ← invoke m i .dispatch false
    let _ ← invoke (KBootQuota.select m (!i)) i .reserve false
    let _ ← invoke (upd m (saved i) 0) i .reserve false
    let _ ← invoke (upd m (saved i) 258) i .reserve false
    m ← invoke m i .reserve true
    checkRow m i 1 0 q
    let _ ← invoke m i .reserve false
    let _ ← invoke (upd m (saved i) (if q == 1 then 2 else 1)) i .dispatch false
    m ← invoke m i .dispatch true
    checkRow m i 2 0 q
  for i in [false,true] do m ← dispatch m i true
  for i in [first,!first] do
    -- The guest gas is no longer authoritative. Scrub destroys it.
    m ← resetAt (upd m (data i+2) 999) (data i) 1024
    m := KBootQuota.select m i
    checkRow m i 2 0 (len i + 1)
    let _ ← invoke (upd m (saved i) (if len i == 0 then 2 else 1)) i .finish false
    m ← invoke m i .finish true
    checkRow m i 0 1 0
    m ← invoke m i .reserve false
    let _ ← invoke m i .finish false
    let _ ← invoke m i .reserve true 1
    m ← dispatch m i false
    ensure (m BootPair.result == m (BootPair.slot (!i))) "handoff"
  for i in [false,true] do checkRow m i 0 1 0

def main (argv : List String) : IO Unit := do
  let [path] := argv | throw (IO.userError "expected paired ELF")
  let b ← IO.FS.readBinFile path
  ensure (PairedImage.accept b) "paired bytes"
  IO.println s!"BASE {base*8} {(base+Kernel.CUR)*8}"
  for i in [false,true] do
    let t := idOf i
    IO.println s!"JOB {t.val} {BootPair.token i} {data i * 8} {saved i * 8} {addr i * 8} {Kernel.rec t.val} {KBootQuota.gas b i}"
    for op in [Op.reserve,.dispatch,.finish] do
      IO.println s!"FN {t.val} {op.before} {offset i op}"
  for first in [false,true] do
    for (a,c) in [(0,256),(256,0),(3,17)] do exercise a c first
  IO.println "PASS: six dirty-memory Sys lifecycles and negative calls"
