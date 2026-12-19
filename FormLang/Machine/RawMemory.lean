import FormLang.Machine.Proc
import FormLang.Machine.ProcRAM

namespace FormLang.Machine.RawMemory
open Proc

/- Specialized forward string blocks. Assume DF clear, valid flat identity-mapped
   RAM ranges, stable instruction fetch and no interference or faults. All
   addresses are physical Word values, including possible aliases. -/
inductive Store where
  | copy | fill | words

def Store.width : Store → Nat
  | .words => 8
  | _ => 1

def addr (d : Word) (w i : Nat) := d + UInt64.ofNat (w*i)

def Store.value (op : Store) (m : RAM) (s : Word) (i : Nat) : Word :=
  match op with
  | .copy => (m (addr s 1 i)).toUInt64
  | .fill => s.toUInt8.toUInt64
  | .words => s

/-- i completed iterations, n remaining (RCX). MOVSB reads live RAM. -/
def rep (op : Store) (d s : Word) (m : RAM) (i : Nat) : Nat → RAM
  | 0 => m
  | n+1 => rep op d s (writeLE m (addr d op.width i) (op.value m s i) op.width) (i+1) n

def Outside (d : Word) (w i n : Nat) (b : Word) :=
  ∀ k, i ≤ k → k < i+n → ∀ u < w, addr d w k + UInt64.ofNat u ≠ b

theorem frame (op : Store) (d s : Word) (m : RAM) (i n : Nat) (b : Word)
    (h : Outside d op.width i n b) : rep op d s m i n b = m b := by
  induction n generalizing i m with
  | zero => rfl
  | succ n ih =>
    rw [rep, ih _ _ (fun k hk hl => h k (by omega) (by omega)),
      write_away _ _ _ _ _ (h i (by omega) (by omega))]

def Separated (op : Store) (d s : Word) (n : Nat) :=
  (∀ k < n, ∀ j < k, ∀ v < op.width, ∀ u < op.width,
    addr d op.width k + UInt64.ofNat u ≠ addr d op.width j + UInt64.ofNat v) ∧
  (op = .copy → ∀ j < n, Outside d op.width 0 n (addr s 1 j))

private theorem stored (op : Store) (d s : Word) (m : RAM) (i : Nat) :
    readLE (writeLE m d (op.value m s i) op.width) d op.width = op.value m s i := by
  have byte (b : UInt8) : readLE (writeLE m d b.toUInt64 1) d 1 = b.toUInt64 := by
    simpa [Width.bytes] using read_write m d b.toUInt64 .b
  cases op with
  | words => exact read_write_q _ _ _
  | copy => exact byte _
  | fill => exact byte _

private theorem read_frame (op : Store) (d s : Word) (m : RAM) (i n : Nat) (b : Word)
    (l : Nat) (h : ∀ v < l, Outside d op.width i n (b + UInt64.ofNat v)) :
    readLE (rep op d s m i n) b l = readLE m b l := by
  induction n generalizing i m with
  | zero => rfl
  | succ n ih =>
    rw [rep, ih _ _ (fun v hv k hk hl => h v hv k (by omega) (by omega))]
    exact read_write_away _ _ _ _ _ _ (fun u hu v hv => h v hv i (by omega) (by omega) u hu)

theorem effect (op : Store) (d s : Word) (m : RAM) (i n j : Nat)
    (sep : Separated op d s (i+n)) (lo : i ≤ j) (hi : j < i+n) :
    readLE (rep op d s m i n) (addr d op.width j) op.width = op.value m s j := by
  induction n generalizing i m with
  | zero => omega
  | succ n ih =>
    rw [rep]
    by_cases e : i = j
    · subst j
      rw [read_frame _ _ _ _ _ _ _ _ (fun v hv k hk hl => sep.1 k (by omega) i (by omega) v hv)]
      exact stored _ _ _ _ _
    rw [ih _ _ (by rw [show i+1+n = i+(n+1) by omega]; exact sep) (by omega) (by omega)]
    cases op with
    | copy =>
      unfold Store.value
      rw [write_away _ _ _ _ _ (sep.2 rfl j hi i (by omega) (by omega))]
    | _ => rfl

structure Scan where
  di : Word
  cx : Nat
  zf : Bool
  cf : Bool

def scas (m : RAM) (a x : Word) (zf cf : Bool) : Nat → Scan
  | 0 => ⟨a,0,zf,cf⟩
  | n+1 =>
    let y := readLE m a 8
    if x == y then scas m (a+8) x true false n
    else ⟨a+8,n,false,decide (x < y)⟩

def First (m : RAM) (a x : Word) (n k : Nat) :=
  k ≤ n ∧ (∀ i < k, readLE m (addr a 8 i) 8 = x) ∧
  (k < n → readLE m (addr a 8 k) 8 ≠ x)

private theorem next (a : Word) (i : Nat) : addr a 8 (i+1) = addr (a+8) 8 i := by
  unfold addr
  rw [Nat.mul_succ, Nat.add_comm, UInt64.ofNat_add, UInt64.add_assoc]
  rfl

private theorem start (a : Word) : addr a 8 0 = a := by simp [addr]

def Scan.adjust (r : Scan) := if r.zf then r.cx else r.cx+1

theorem scan_effect (m : RAM) (a x : Word) (zf cf : Bool) (n : Nat)
    (valid : 0 < n ∨ zf = true) :
    let r := scas m a x zf cf n
    ∃ k, First m a x n k ∧ r.adjust + k = n ∧ (r.zf = true ↔ k = n) ∧
      r.di = addr a 8 (if r.zf then k else k+1) ∧
      (k < n → r.cf = decide (x < readLE m (addr a 8 k) 8)) := by
  induction n generalizing a zf cf with
  | zero =>
    have h := valid.resolve_left (by omega)
    exact ⟨0, by simp [First,scas,Scan.adjust,h,start]⟩
  | succ n ih =>
    simp only [scas]
    split
    next h =>
      obtain ⟨k,⟨le,all,miss⟩,cnt,z,di,c⟩ := ih (a+8) true false (.inr rfl)
      refine ⟨k+1,⟨by omega,?_,?_⟩,by omega,by simpa using z,?_,?_⟩
      · intro i hi
        cases i with
        | zero => rw [start]; exact (beq_iff_eq.mp h).symm
        | succ i => rw [next]; exact all i (by omega)
      · rw [next]; exact fun l => miss (by omega)
      · rw [di]; split <;> simp only [next]
      · rw [next]; exact fun l => c (by omega)
    next h =>
      refine ⟨0,⟨by omega,by simp,?_⟩,by simp [Scan.adjust],by simp,?_,by simp [start]⟩
      · rw [start]; exact fun _ e => h (beq_iff_eq.mpr e.symm)
      · simp [next,start]

inductive Helper where
  | kCopy | kZero | kFill | kPrefix | kVacant | kSetWords
  deriving DecidableEq
open Helper

private def fillBytes : Array UInt8 := #[0x48,0x89,0xd1,0x89,0xf0,0xf3,0xaa,0xc3]

def Helper.bytes : Helper → Array UInt8
  | kCopy => #[0x48,0x89,0xd1,0xf3,0xa4,0xc3]
  | kZero => #[0x48,0x89,0xf2,0x31,0xf6] ++ fillBytes
  | kFill => fillBytes
  | kPrefix => #[0x48,0x89,0xf1,0x48,0x89,0xd0,0xf3,0x48,0xaf,0x74,3,0x48,0xff,0xc1,
                0x48,0x89,0xf0,0x48,0x29,0xc8,0xc3]
  | kVacant => #[0x48,0x89,0xf1,0x31,0xc0,0xf3,0x48,0xaf,0x0f,0x94,0xc0,0xc3]
  | kSetWords => #[0x48,0x89,0xd1,0x48,0x89,0xf0,0xf3,0x48,0xab,0xc3]

/-- File offsets. Compact removes five bytes before Fill and twelve before SetWords. -/
def offset (compact : Bool) : Helper → Nat
  | kCopy => 0x15a2
  | kZero => 0x15a8
  | kFill => if compact then 0x15a8 else 0x15ad
  | kPrefix => if compact then 0x1648 else 0x164d
  | kVacant => 0x1662
  | kSetWords => if compact then 0x165d else 0x166e

def entry (compact : Bool) (h : Helper) := 0xff000 + offset compact h

def helpers (compact : Bool) := [kCopy,kFill,kPrefix,kSetWords] ++
  (if compact then [] else [kZero,kVacant])

def check (f : Array UInt8) (compact : Bool) := (helpers compact).all fun h =>
  f.extract (offset compact h) (offset compact h + h.bytes.size) == h.bytes

def accept (f : Array UInt8) : Bool := check f false || check f true

theorem admitted (f : Array UInt8) (ok : accept f = true) :
    ∃ compact, ∀ h ∈ helpers compact,
      f.extract (offset compact h) (offset compact h + h.bytes.size) = h.bytes := by
  simp only [accept,Bool.or_eq_true,check,List.all_eq_true,beq_iff_eq] at ok
  exact ok.elim (fun h => ⟨false,h⟩) (fun h => ⟨true,h⟩)

/-- REP leaves CF/ZF unchanged. The post-loop addresses use the completed count. -/
def stores (t : CPU) (op : Store) : CPU :=
  let d := t.r .di
  let n := (t.r .dx).toNat
  let s := match op with | .copy => t.r .si | _ => t.r .ax
  let u := (t.set .cx 0).set .di (addr d op.width n)
  let v := match op with | .copy => u.set .si (addr s 1 n) | _ => u
  {v with f := {t.f with mem := rep op d s t.f.mem 0 n}}

def fill (t : CPU) := stores (t.set .ax (t.r .si).toUInt32.toUInt64) .fill

def scanCPU (t : CPU) (r : Scan) :=
  {((t.set .di r.di).set .cx (UInt64.ofNat r.cx)) with cf := r.cf, zf := r.zf}

def body (t : CPU) : Helper → CPU
  | kCopy => stores t .copy
  | kZero => fill {((t.set .dx (t.r .si)).set .si 0) with zf := true, cf := false}
  | kFill => fill t
  | kSetWords => stores (t.set .ax (t.r .si)) .words
  | kPrefix =>
    let r := scas t.f.mem (t.r .di) (t.r .dx) t.zf t.cf (t.r .si).toNat
    let u := scanCPU t r
    let c := if u.zf then u.r .cx else u.r .cx + 1
    (((u.set .cx c).set .ax (t.r .si - c)).flags (t.r .si) c)
  | kVacant =>
    let r := scas t.f.mem (t.r .di) 0 true false (t.r .si).toNat
    (scanCPU t r).set .ax (if r.zf then 1 else 0)

/-- Specialized decoder at the linked PC. RET uses *post*-store stack RAM. -/
def run (f : Array UInt8) (compact df : Bool) (pc : Nat) (t : CPU) (h : Helper) :=
  if !df && (helpers compact).contains h && pc == entry compact h &&
      f.extract (offset compact h) (offset compact h + h.bytes.size) == h.bytes then
    some (Ctrl.ret.exec 0 (body t h))
  else none

theorem linked (f : Array UInt8) (ok : accept f = true) :
    ∃ compact, ∀ h ∈ helpers compact, ∀ t,
      run f compact false (entry compact h) t h = some (Ctrl.ret.exec 0 (body t h)) := by
  obtain ⟨compact,code⟩ := admitted f ok
  refine ⟨compact,fun h mem t => ?_⟩
  simp [run,mem,code h mem]

theorem prefix_result (t : CPU) (pos : 0 < (t.r .si).toNat) :
    (body t kPrefix).f = t.f ∧
    First t.f.mem (t.r .di) (t.r .dx) (t.r .si).toNat ((body t kPrefix).r .ax).toNat := by
  refine ⟨rfl,?_⟩
  obtain ⟨k,first,cnt,_⟩ := scan_effect t.f.mem (t.r .di) (t.r .dx) t.zf t.cf _ (.inl pos)
  let r := scas t.f.mem (t.r .di) (t.r .dx) t.zf t.cf (t.r .si).toNat
  have adj : (if r.zf then UInt64.ofNat r.cx else UInt64.ofNat r.cx + 1) =
      UInt64.ofNat r.adjust := by unfold Scan.adjust; split <;> simp [UInt64.ofNat_add]
  change First _ _ _ _ (t.r .si - (if r.zf then UInt64.ofNat r.cx else UInt64.ofNat r.cx + 1)).toNat
  rw [adj]
  change r.adjust + k = _ at cnt
  have eq : t.r .si - UInt64.ofNat r.adjust = UInt64.ofNat k := by
    have e := congrArg UInt64.ofNat cnt
    rw [UInt64.ofNat_add,UInt64.ofNat_toNat] at e
    rw [← e,UInt64.add_comm,UInt64.add_sub_cancel]
  have bound := (t.r .si).toNat_lt
  have back : (UInt64.ofNat k).toNat = k := by simp; omega
  rw [eq,back]
  exact first

theorem vacant_result (t : CPU) :
    (body t kVacant).f = t.f ∧ (body t kVacant).r .ax =
      if ∀ i < (t.r .si).toNat, readLE t.f.mem (addr (t.r .di) 8 i) 8 = 0 then 1 else 0 := by
  classical
  refine ⟨rfl,?_⟩
  obtain ⟨k,⟨le,all,miss⟩,_,z,_⟩ := scan_effect t.f.mem (t.r .di) 0 true false (t.r .si).toNat (.inr rfl)
  change (if (scas t.f.mem (t.r .di) 0 true false (t.r .si).toNat).zf then (1 : Word) else 0) = _
  simp only [z]
  split
  next e => subst k; rw [ite_eq_left all]
  next e => rw [ite_eq_right (fun h => miss (by omega) (h k (by omega)))]

def Written (t u : CPU) (op : Store) (s : Word) (n : Nat) :=
  let d := t.r .di
  u.r .cx = 0 ∧ u.r .di = addr d op.width n ∧ u.f.sp = t.f.sp ∧ u.f.bp = t.f.bp ∧
  (∀ b, Outside d op.width 0 n b → u.f.mem b = t.f.mem b) ∧
  (Separated op d s n → ∀ j < n,
    readLE u.f.mem (addr d op.width j) op.width = op.value t.f.mem s j) ∧
  ((∀ v < 8, Outside d op.width 0 n (t.f.sp + UInt64.ofNat v)) →
    (Ctrl.ret.exec 0 u).1 = (readLE t.f.mem t.f.sp 8).toNat)

private theorem written (t u : CPU) (op : Store) (s : Word) (n : Nat)
    (cx : u.r .cx = 0) (di : u.r .di = addr (t.r .di) op.width n)
    (f : u.f = {t.f with mem := rep op (t.r .di) s t.f.mem 0 n}) : Written t u op s n := by
  unfold Written
  dsimp only
  refine ⟨cx,di,by rw [f],by rw [f],?_,?_,?_⟩
  · intro b away
    rw [f]
    exact frame _ _ _ _ _ _ _ away
  · intro sep j hj
    rw [f]
    apply effect _ _ _ _ _ _ _ _ (by omega) (by omega)
    simpa using sep
  · intro away
    change (readLE u.f.mem u.f.sp 8).toNat = _
    rw [f]
    exact congrArg UInt64.toNat (read_frame _ _ _ _ _ _ _ _ away)

theorem copy_result (t : CPU) :
    Written t (body t kCopy) .copy (t.r .si) (t.r .dx).toNat ∧
    (body t kCopy).r .si = addr (t.r .si) 1 (t.r .dx).toNat :=
  ⟨written _ _ _ _ _ rfl rfl rfl,rfl⟩

theorem zero_result (t : CPU) : Written t (body t kZero) .fill 0 (t.r .si).toNat :=
  written _ _ _ _ _ rfl rfl rfl

theorem words_result (t : CPU) : Written t (body t kSetWords) .words (t.r .si) (t.r .dx).toNat :=
  written _ _ _ _ _ rfl rfl rfl

theorem fill_result (t : CPU) : Written t (body t kFill) .fill (t.r .si) (t.r .dx).toNat := by
  apply written _ _ _ _ _ rfl rfl
  suffices eq : ∀ m i n, rep .fill (t.r .di) (t.r .si).toUInt32.toUInt64 m i n =
      rep .fill (t.r .di) (t.r .si) m i n by rw [← eq]; rfl
  intro m i n
  induction n generalizing m i with
  | zero => rfl
  | succ n ih =>
    have low : (t.r .si).toUInt32.toUInt64.toUInt8 = (t.r .si).toUInt8 := by apply UInt8.toNat_inj.mp; simp <;> omega
    rw [rep,rep,ih]
    simp only [Store.value,low]

end FormLang.Machine.RawMemory
