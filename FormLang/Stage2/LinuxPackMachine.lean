import FormLang.Stage2.LinuxPackBytes
import FormLang.Stage2.LinuxPort

/-! Sequential x86-64 execution of the decoded subset (Intel SDM Vol. 2).
Only CF, ZF and DF are observed. Like `Backend.X64`, natural-number GPRs
and memory cells stand for unsigned 64-bit values. `read` and `write` use
its aligned physical qwords, explicit X86 translation and cache updates.
A failed translation or a crossing access does not retire. We stop at RET
or SYSCALL, without modeling a stack pop, kernel behavior, asynchronous
changes, or timing. REP MOVSQ takes one model step per copied qword. -/
namespace FormLang.Stage2.LinuxPack
open Backend.X64
open Isa (getB putB)

/-- A successful access touches the same translation and data caches as
`subLd` and `subSt`. -/
def touch (x : XSt) (a p : Nat) : XSt :=
  { x with m := { x.m with psc := X86.fillPsc x.m a, dc := X86.dcAcc x.m a p } }

def read (x : XSt) (a k : Nat) : Option (Nat × XSt) :=
  match X86.xlate x.m a false with
  | (some p, tl, _, m) =>
    if p%8 + k ≤ 8 then
      let t := touch x a p
      some (getB (m (cell p)) (p%8) k, { t with m := { t.m with tlb := tl, mem := m } })
    else none
  | _ => none

def write (x : XSt) (a k v : Nat) : Option XSt :=
  match X86.xlate x.m a true with
  | (some p, tl, _, m) =>
    if p%8 + k ≤ 8 then
      let t := touch x a p
      let mem := X86.upd m (cell p) (putB (m (cell p)) (p%8) k v)
      some { t with m := { t.m with tlb := tl, mem } }
    else none
  | _ => none

theorem read_backend {x : XSt} {r k v t} (ok : read x (x.r r) k = some (v,t)) (d) :
    subLd k d r x = t.set d v := by
  unfold read at ok
  unfold subLd
  split at ok <;> try contradiction
  rename_i eq
  split at ok <;> try contradiction
  cases ok
  rw [eq]; rfl

theorem write_backend {x : XSt} {r k s t} (ok : write x (x.r r) k (x.r s) = some t) :
    subSt k r s x = t := by
  unfold write at ok
  unfold subSt
  split at ok <;> try contradiction
  rename_i eq
  split at ok <;> try contradiction
  cases ok
  rw [eq]; rfl

/-- User mapping of a byte address to an arbitrary physical byte address.
A store needs an already dirty, writable TLB entry. No page walk, identity
mapping or contiguous physical buffer is required. -/
def Hit (a p : Nat) (wr : Bool) (m : X86.MSt) : Prop :=
  a < X86.KBASE ∧ m.cpl = 3 ∧ ∃ e,
    X86.look m.tlb (X86.pcid m) (X86.vpn a) = some e ∧
    (!wr || X86.dBit e) = true ∧
    X86.allowed m wr (X86.wBit e) (X86.uBit e) (X86.pkOf e) = true ∧
    X86.fr e + a%4096 = p

theorem Hit.translate {a p wr m} (hit : Hit a p wr m) :
    X86.xlate m a wr = (some p,m.tlb,0,m.mem) := by
  obtain ⟨low,_,e,look,dirty,allowed,rfl⟩ := hit
  simp only [X86.xlate, Nat.not_le.mpr low, ite_false, X86.hitOk, look, dirty, ite_true,
    Option.getD_some, allowed]

theorem read_hit {x : XSt} {a p k} (hit : Hit a p false x.m) (fits : p%8+k ≤ 8) :
    read x a k = some (getB (x.m.mem (cell p)) (p%8) k, touch x a p) := by
  simp only [read, hit.translate, fits, ite_true]
  rfl

theorem write_hit {x : XSt} {a p k v} (hit : Hit a p true x.m) (fits : p%8+k ≤ 8) :
    write x a k v = some ((touch x a p).setM (cell p) (putB (x.m.mem (cell p)) (p%8) k v)) := by
  simp only [write, hit.translate, fits, ite_true]
  rfl

/-- Outside the scratch registers the handler preserves every GPR. In
particular RSP, RBP, R14, R15 and the command in RDX survive. -/
structure Stable (x y : XSt) : Prop where
  df : y.df = x.df
  regs : ∀ r, r ≠ 0 → r ≠ 1 → r ≠ 3 → r ≠ 6 → r ≠ 7 → r ≠ 8 → y.r r = x.r r
  hit : ∀ {a p wr}, Hit a p wr x.m → Hit a p wr y.m
  port : ∀ {f wr}, LinuxPort.Hit f wr x.m → LinuxPort.Hit f wr y.m

theorem Stable.refl (x) : Stable x x := ⟨rfl, fun _ _ _ _ _ _ _ => rfl, id, id⟩

theorem Stable.trans {x y z} (h : Stable x y) (g : Stable y z) : Stable x z :=
  ⟨g.df.trans h.df, fun r a b c d e f => (g.regs r a b c d e f).trans (h.regs r a b c d e f),
    fun u => g.hit (h.hit u), fun u => g.port (h.port u)⟩

def flags (x : XSt) (a b : Nat) : XSt :=
  { x with cf := decide (a < b), zf := decide (a = b) }

def taken (x : XSt) : Cond → Bool
  | .below => x.cf
  | .aboveEq => !x.cf
  | .eq => x.zf
  | .ne => !x.zf
  | .belowEq => x.cf || x.zf
  | .above => !x.cf && !x.zf

def target (fall : Nat) (rel : Int) := ((fall : Int) + rel).toNat

def advance (x : XSt) (r k : Nat) : Nat :=
  if x.df then (x.r r + 2^64 - k) % 2^64 else (x.r r + k) % 2^64

def decRCX (x : XSt) : Nat := if x.r 1 = 0 then 2^64-1 else x.r 1-1

/-- Relative displacements apply to the next RIP. LODSD and MOVZX EAX
zero-extend, STOSB/D replace only their low bytes. LOOP does not touch
flags. SHR sets ZF from the high dword *after* STOSD. -/
def tick (op : Op) (pc len : Nat) (x : XSt) : Option (Nat × XSt) :=
  let fall := pc+len
  match op with
  | .cmpI bits r i => some (fall, flags x (x.r r % 2^bits) i)
  | .cmpR l r => some (fall, flags x (x.r l) (x.r r))
  | .test r => some (fall, flags x (x.r r) 0)
  | .jcc c rel => some (if taken x c then target fall rel else fall, x)
  | .mov d i => some (fall, x.set d i)
  | .load d b disp => do
    let (v,y) ← read x (x.r b + disp) 8
    return (fall,y.set d v)
  | .lea d b i scale => some (fall,x.set d ((x.r b + scale*x.r i) % 2^64))
  | .movzxByte => do
    let (v,y) ← read x (x.r 6) 1
    return (fall,y.set 0 v)
  | .incRSI =>
    let s := (x.r 6 + 1) % 2^64
    some (fall,{ x.set 6 s with zf := decide (s = 0) })
  | .lods k => do
    let (v,y) ← read x (x.r 6) k
    return (fall,(y.set 0 v).set 6 (advance x 6 k))
  | .stos k => do
    let y ← write x (x.r 7) k (x.r 0)
    return (fall,y.set 7 (advance x 7 k))
  | .shrRAX32 =>
    let hi := x.r 0 / 2^32
    some (fall,{ x.set 0 hi with cf := decide (x.r 0 / 2^31 % 2 = 1), zf := decide (hi = 0) })
  | .loop rel => some (if decRCX x = 0 then fall else target fall rel, x.set 1 (decRCX x))
  | .repMovsq => do
    if x.r 1 = 0 then return (fall,x)
    let (v,y) ← read x (x.r 6) 8
    let z ← write y (x.r 7) 8 v
    let t := ((z.set 6 (advance x 6 8)).set 7 (advance x 7 8)).set 1 (decRCX x)
    return (if decRCX x = 0 then fall else pc,t)
  | .ret | .syscall => none

def fetch (P : Option Code) (pc : Nat) := P.bind (List.lookup pc)

inductive Run (P : Option Code) : Nat → XSt → Nat → XSt → Prop where
  | refl {pc x} : Run P pc x pc x
  | step {pc x op len next y stop z} : fetch P pc = some (op,len) →
      tick op pc len x = some (next,y) → Run P next y stop z → Run P pc x stop z

abbrev Steps := Run (some code)

theorem Run.trans {P a b c x y z} (h : Run P a x b y) (g : Run P b y c z) : Run P a x c z := by
  induction h with
  | refl => exact g
  | step f t _ ih => exact .step f t (ih g)

theorem one {pc x op len next y} (f : code.lookup pc = some (op,len))
    (t : tick op pc len x = some (next,y)) : Steps pc x next y := .step f t .refl

/-- A trace reaching RET or SYSCALL determines the unique terminal state
for the same initial registers, memory, mappings and file bytes. -/
theorem Run.unique {P pc x a y b z op len op' len'} (h : Run P pc x a y) (g : Run P pc x b z)
    (endA : fetch P a = some (op,len)) (endB : fetch P b = some (op',len'))
    (stopA : tick op a len y = none) (stopB : tick op' b len' z = none) : a = b ∧ y = z := by
  induction h with
  | refl =>
    cases g with
    | refl => exact ⟨rfl,rfl⟩
    | step f t _ => cases Option.some.inj (endA.symm.trans f); rw [stopA] at t; contradiction
  | step f t _ ih =>
    cases g with
    | refl => cases Option.some.inj (endB.symm.trans f); rw [stopB] at t; contradiction
    | step f' t' g =>
      cases Option.some.inj (f.symm.trans f')
      cases Option.some.inj (t.symm.trans t')
      exact ih g endA stopA

def Returns (P : Option Code) (x y : XSt) : Prop :=
  ∃ pc, Run P 0x180 x pc y ∧ fetch P pc = some (.ret,1)

def Rejects (P : Option Code) (x y : XSt) : Prop :=
  Run P 0x180 x 0x177 y ∧ fetch P 0x177 = some (.syscall,2) ∧ y.r 0 = 60 ∧ y.r 7 = 125

theorem Rejects.no_return {P x y} (rej : Rejects P x y) : ¬ ∃ z, Returns P x z := by
  rintro ⟨z,pc,run,ret⟩
  have e := (run.unique rej.1 ret rej.2.1 rfl rfl).1
  rw [e,rej.2.1] at ret; contradiction

theorem exit125 {x y} (bad : Steps 0x180 x 0x16d y) :
    ∃ z, Rejects (some code) x z ∧ Stable y z ∧ z.m.mem = y.m.mem := by
  let z := (y.set 7 125).set 0 60
  have h : Steps 0x16d y 0x177 z :=
    .step (op := .mov 7 125) (len := 5) (next := 0x172) (y := y.set 7 125) rfl rfl
      (.step (op := .mov 0 60) (len := 5) rfl rfl .refl)
  refine ⟨z, ⟨bad.trans h,rfl,rfl,rfl⟩, ⟨rfl,?_,fun h => h,fun h => h⟩, rfl⟩
  intro r a _ _ _ b _; simp [z,a,b]

end FormLang.Stage2.LinuxPack
