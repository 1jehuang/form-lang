import FormLang.Stage2.LinuxPackMemory
import FormLang.Stage2.LinuxPackGuard

/-! One string transfer before the counter branch. The first three
ordinary paths use LODS, the byte-unpack path uses MOVZX followed by INC.
The pre-store narrowing test applies only to the byte-pack path. -/
namespace FormLang.Stage2.LinuxPack
open Backend.X64 (XSt set_r)
open Backend.Rv64 (le)

structure Cursor (x : XSt) (s d n : Nat) : Prop where
  df : x.df = false
  src : x.r 6 = s
  dst : x.r 7 = d
  rcx : x.r 1 = n

/-- Per-element access premises, independent of the effect to be proved.
No restrictions are put on other bytes of either physical qword. -/
structure Access (p : Layout) (l : Loop) (x : XSt) (s d n v : Nat) : Prop where
  cursor : Cursor x s d (n+1)
  src : Hit s (p.ptr s) false x.m
  dst : Hit d (p.ptr d) true x.m
  srcLane : s%8 + l.input ≤ 8
  dstLane : d%8 + l.output ≤ 8
  srcRoom : s + l.input < 2^64
  dstRoom : d + l.output < 2^64
  fit : v < 256^l.input
  holds : Holds p x s (le v l.input)

variable {p : Layout} {x y : XSt} {s d n v k : Nat} {l : Loop}

theorem Cursor.copy (c : Cursor x s d n) (st : Stable x y) (regs : y.m.reg = x.m.reg) :
    Cursor y s d n := by
  refine ⟨st.df.trans c.df,?_,?_,?_⟩
  all_goals unfold XSt.r; rw [regs]; first | exact c.src | exact c.dst | exact c.rcx

theorem Cursor.advance_src (c : Cursor x s d n) (room : s+k < 2^64) : advance x 6 k = s+k := by
  rw [advance,c.df,ite_eq_right (by decide),c.src,Nat.mod_eq_of_lt room]

theorem Cursor.advance_dst (c : Cursor x s d n) (room : d+k < 2^64) : advance x 7 k = d+k := by
  rw [advance,c.df,ite_eq_right (by decide),c.dst,Nat.mod_eq_of_lt room]

theorem Cursor.decrement (c : Cursor x s d (n+1)) : decRCX x = n := by simp [decRCX,c.rcx]

def Loop.loaded : Loop → Nat
  | .pack1 => 0x218
  | .unpack1 => 0x22e
  | .pack4 => 0x23a
  | .unpack4 => 0x249
  | .words => 0x24e

def Loop.store : Loop → Nat
  | .pack1 => 0x224
  | l => l.loaded

def Loop.stored : Loop → Nat
  | .pack1 => 0x225
  | .unpack1 => 0x230
  | .pack4 => 0x23b
  | .unpack4 => 0x24b
  | .words => 0x24e

def Loop.branch : Loop → Nat
  | .pack4 => 0x245
  | l => l.stored

private theorem lods (pc len : Nat) (cur : Cursor x s d n) (room : s+k < 2^64)
    (op : code.lookup pc = some (.lods k,len)) (rd : read x s k = some (v,y)) (dry : Dry x y)
    (regs : y.m.reg = x.m.reg) :
    ∃ z, Steps pc x (pc+len) z ∧ Dry x z ∧ Cursor z (s+k) d n ∧ z.r 0 = v := by
  let z := (y.set 0 v).set 6 (s+k)
  have c := cur.copy dry.toStable regs
  have u : Dry x z := (dry.trans (.set _ 0 _ (by decide))).trans (.set _ 6 _ (by decide))
  refine ⟨z,one op ?_,u,⟨c.df,rfl,c.dst,c.rcx⟩,rfl⟩
  rw [tick,cur.src,rd,cur.advance_src room]; rfl

private theorem movzx (cur : Cursor x s d n) (room : s+1 < 2^64)
    (rd : read x s 1 = some (v,y)) (dry : Dry x y) (regs : y.m.reg = x.m.reg) :
    ∃ z, Steps 0x228 x 0x22e z ∧ Dry x z ∧ Cursor z (s+1) d n ∧ z.r 0 = v := by
  let a := y.set 0 v
  let z := { a.set 6 (s+1) with zf := decide (s+1 = 0) }
  have c := cur.copy dry.toStable regs
  have t : Steps 0x228 x 0x22b a := one (op := .movzxByte) (len := 3) rfl (by
    rw [tick,cur.src,rd]; rfl)
  have u : Steps 0x22b a 0x22e z := one (op := .incRSI) (len := 3) rfl (by
    rw [tick,show a.r 6 = s from c.src,Nat.mod_eq_of_lt room])
  have dz : Dry (a.set 6 (s+1)) z := ⟨⟨rfl,fun _ _ _ _ _ _ _ => rfl,fun h => h,fun h => h⟩,rfl⟩
  have da : Dry x a := dry.trans (.set _ 0 _ (by decide))
  exact ⟨z,t.trans u,(da.trans (.set _ 6 _ (by decide))).trans dz,⟨c.df,rfl,c.dst,c.rcx⟩,rfl⟩

theorem Access.load (a : Access p l x s d n v) (ordinary : l ≠ .words) :
    ∃ z, Steps l.first x l.loaded z ∧ Dry x z ∧ Cursor z (s+l.input) d (n+1) ∧ z.r 0 = v := by
  obtain ⟨y,rd,dry,regs⟩ := mapped_read a.src a.srcLane l.widths.1 a.fit a.holds
  cases l with
  | pack1 => exact lods 0x216 2 a.cursor a.srcRoom rfl rd dry regs
  | unpack1 => exact movzx a.cursor a.srcRoom rd dry regs
  | pack4 => exact lods 0x238 2 a.cursor a.srcRoom rfl rd dry regs
  | unpack4 => exact lods 0x248 1 a.cursor a.srcRoom rfl rd dry regs
  | words => contradiction

/-- CMP RAX,255 tests the full qword *before* STOSB. -/
theorem byte_test (value : x.r 0 = v) (small : v < 2^64) :
    Steps 0x218 x (if v < 256 then 0x224 else 0x16d) (flags x v 255) := by
  apply cmpI x 0x218 64 0 255 6 .above (-183) 6 v _ rfl rfl value small
  have test : taken (flags x v 255) .above = true ↔ ¬v < 256 := by simp [taken,flags]; omega
  by_cases ok : v < 256
  · rw [ite_eq_right (fun e => test.mp e ok),ite_eq_left ok]
  · rw [ite_eq_left (test.mpr ok),ite_eq_right ok]; rfl

private theorem Access.toStore (a : Access p l x s d n v) (ordinary : l ≠ .words)
    (guard : l = .pack1 → v < 256) :
    ∃ z, Steps l.first x l.store z ∧ Dry x z ∧ Cursor z (s+l.input) d (n+1) ∧ z.r 0 = v := by
  obtain ⟨y,run,dry,c,value⟩ := a.load ordinary
  by_cases byte : l = .pack1
  · subst l
    have test := byte_test value a.fit
    rw [ite_eq_left (guard rfl)] at test
    exact ⟨_,run.trans test,dry.trans (.flags ..),⟨c.df,c.src,c.dst,c.rcx⟩,value⟩
  · have same : l.store = l.loaded := by cases l <;> first | rfl | contradiction
    rw [same]; exact ⟨_,run,dry,c,value⟩

private theorem store_op {l : Loop} (ordinary : l ≠ .words) :
    ∃ len, code.lookup l.store = some (.stos l.output,len) ∧ l.store+len = l.stored := by
  cases l with
  | pack1 | pack4 => exact ⟨1,rfl,rfl⟩
  | unpack1 | unpack4 => exact ⟨2,rfl,rfl⟩
  | words => contradiction

/-- STOSD on the dword-pack branch is reached even for an oversized
source. The `Patch` records exactly the four low bytes in that case. -/
theorem Access.store (a : Access p l x s d n v) (ordinary : l ≠ .words)
    (guard : l = .pack1 → v < 256) :
    ∃ z, Steps l.first x l.stored z ∧ Stable x z ∧ Cursor z (s+l.input) (d+l.output) (n+1) ∧
      z.r 0 = v ∧ Patch p x z d (le v l.output) := by
  obtain ⟨y,run,dry,c,value⟩ := a.toStore ordinary guard
  obtain ⟨u,wr,st,regs,patch⟩ := mapped_write (x := y) (dry.hit a.dst) a.dstLane l.widths.2.pos v
  obtain ⟨len,op,pc⟩ := store_op ordinary
  let z := u.set 7 (d+l.output)
  have t : Steps l.store y l.stored z := by
    rw [← pc]
    apply one op
    rw [tick,c.dst,value,wr,c.advance_dst a.dstRoom]; rfl
  have cu := c.copy st regs
  have same : u.r 0 = v := (congrFun regs 0).trans value
  have sz : Dry u z := .set _ _ _ (by decide)
  exact ⟨z,run.trans t,(dry.toStable.trans st).trans sz.toStable,⟨cu.df,cu.src,rfl,cu.rcx⟩,same,
    (patch.before dry.mem).after sz.mem⟩

end FormLang.Stage2.LinuxPack
