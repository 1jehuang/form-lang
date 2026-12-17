import FormLang.Stage2.HostPortGuestBytes

/-!
# Small steps for the `invoke` instruction forms

The sequential LinuxExec machine and RX/data split, with the forms of
HostPortGuestBytes. All stack accesses go through MemoryAccess, including
both CALL and the REP STOSQ iterations (one step per store). A failed
access has no normal transition. No CET, signals, page changes, concurrency
or MMIO. Counts are model steps, not cycle or wall-time estimates.
-/
namespace FormLang.Stage2.HostPort.Invoke
open Artifact (Bytes)
open Hardware MemoryAccess
open LinuxSeed (verify imageBase)
open LinuxExec (State jump)

def push (env : Env) (x : State) (v : UInt64) : Option State := do
  let sp := x.reg .rsp - 8
  let m ← (store env x.mem sp.toNat 8 v.toNat).toOption
  return {x.set .rsp sp with mem := m}

def alloc (x : State) (n : Nat) :=
  let sp := x.reg .rsp
  let v := sp - UInt64.ofNat n
  (x.set .rsp v).setFlags (sp.toNat < n) (v == 0)

def free (x : State) (n : Nat) :=
  let (v,f) := IntegerControl.add64 (x.reg .rsp) (UInt64.ofNat n)
  (x.set .rsp v).setFlags f.cf f.zf

def fill (env : Env) (pc fall : Nat) (x : State) : Option (Nat × State) := do
  if x.reg .rcx = 0 then return (fall,x)
  let di := x.reg .rdi
  let m ← (store env x.mem di.toNat 8 (x.reg .rax).toNat).toOption
  let count := x.reg .rcx - 1
  let next := if x.df then di - 8 else di + 8
  return (if count = 0 then fall else pc,{(x.set .rcx count).set .rdi next with mem := m})

/-- The indirect CALL pushes its actual fall-through RIP, then uses RBX,
not a command-to-target oracle. The guest's own RET uses LinuxExec.tick. -/
def tick (bs : Bytes) (env : Env) (pc len : Nat) (x : State) (op : Op) : Option (Nat × State) :=
  let fall := pc+len
  match op with
  | .cmp bits i => Dispatch.tick fall x (.cmp bits 2 i)
  | .ja d => if !x.cf && !x.zf then jump fall d x else some (fall,x)
  | .lookup disp => (rx bs ((disp + 8*(x.reg .rdx).toNat)%2^64)).map fun p =>
      (fall,x.set .rbx (UInt64.ofNat p))
  | .testB => some (fall,x.setFlags false ((x.reg .rbx &&& x.reg .rbx) == 0))
  | .je d => Dispatch.tick fall x (.je d)
  | .push r => (push env x (x.reg r)).map fun y => (fall,y)
  | .jae d => Dispatch.tick fall x (.jae d)
  | .mov r v => some (fall,x.set r (UInt64.ofNat v))
  | .alloc n => some (fall,alloc x n)
  | .leaBP off => some (fall,x.set .rbp (x.reg .rsp + UInt64.ofNat off))
  | .copySP => some (fall,x.set .rdi (x.reg .rsp))
  | .zeroA => some (fall,(x.set .rax 0).setFlags false true)
  | .fill => fill env pc fall x
  | .callB => do
    let y ← push env x (UInt64.ofNat (imageBase+fall))
    guard (imageBase ≤ (x.reg .rbx).toNat)
    return ((x.reg .rbx).toNat - imageBase,y)
  | .free n => some (fall,free x n)
  | .pop r => do
    let v ← (load env x.mem (x.reg .rsp).toNat 8).toOption
    return (fall,(x.set .rsp (x.reg .rsp + 8)).set r (UInt64.ofNat v))

inductive Steps (bs : Bytes) (env : Env) : Nat → State → Nat → State → Nat → Prop where
  | refl {pc x} : Steps bs env pc x pc x 0
  | step {pc x op len next y dst z n} : fetch bs pc = some (op,len) →
      tick bs env pc len x op = some (next,y) → Steps bs env next y dst z n →
      Steps bs env pc x dst z (n+1)

variable {bs : Bytes} {env : Env} {x y z : State} {pc len next dst n m : Nat} {op : Op}

theorem one (ok : verify bs = true) (atPC : code.lookup pc = some (op,len))
    (t : tick bs env pc len x op = some (next,y)) : Steps bs env pc x next y 1 :=
  .step (fetched ok atPC) t .refl

theorem Steps.trans (a : Steps bs env pc x next y n) (b : Steps bs env next y dst z m) :
    Steps bs env pc x dst z (n+m) := by
  induction a with
  | refl => simpa using b
  | step f t _ ih => rw [Nat.add_right_comm]; exact .step f t (ih b)

theorem Steps.unique (a : Steps bs env pc x next y n) (b : Steps bs env pc x dst z n) :
    next = dst ∧ y = z := by
  induction a generalizing dst z with
  | refl => cases b; exact ⟨rfl,rfl⟩
  | step f t _ ih =>
    cases b with
    | step f' t' rest =>
      cases Option.some.inj (f.symm.trans f')
      cases Option.some.inj (t.symm.trans t')
      exact ih rest

/-- An actual nonzero RX table load, with both bad-command edges untaken. -/
theorem select {id start : Nat} (ok : verify bs = true) (cmd : (x.reg .rdx).toNat = id)
    (hi : id < 20) (slot : LinuxSeed.address bs id = some (imageBase+start))
    (fits : imageBase+start < 2^64) : Steps bs env 0x2f0 x 0x30b
      ((x.set .rbx (UInt64.ofNat (imageBase+start))).setFlags false false) 5 := by
  let a := x.setFlags true false
  let b := a.set .rbx (UInt64.ofNat (imageBase+start))
  refine .step (op := .cmp 64 63) (len := 4) (next := 0x2f4) (y := a) (fetched ok rfl) ?_ ?_
  · have lt : id < 63 := by omega
    rw [tick,Dispatch.tick,Nat.mod_eq_of_lt (x.reg .rdx).toNat_lt,cmd,decide_eq_true lt,
      decide_eq_false (Nat.ne_of_lt lt)]
  refine .step (op := .ja (-397)) (len := 6) (next := 0x2fa) (y := a) (fetched ok rfl) rfl ?_
  refine .step (op := .lookup 0x400800) (len := 8) (next := 0x302) (y := b) (fetched ok rfl) ?_ ?_
  · rw [tick,show (a.reg .rdx).toNat = id from cmd,table bs (by omega : id < 64),slot]; rfl
  refine .step (op := .testB) (len := 3) (next := 0x305) (y := b.setFlags false false)
    (fetched ok rfl) ?_ (.step (op := .je (-414)) (len := 6) (fetched ok rfl) rfl .refl)
  have nz : b.reg .rbx ≠ 0 := by
    have eq : (b.reg .rbx).toNat = imageBase+start := Nat.mod_eq_of_lt fits
    intro bad
    rw [bad] at eq
    have : 0 = imageBase+start := eq
    unfold imageBase at this; omega
  rw [tick,UInt64.and_self,beq_eq_false_iff_ne.mpr nz]

end FormLang.Stage2.HostPort.Invoke
