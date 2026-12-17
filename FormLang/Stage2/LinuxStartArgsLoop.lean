import FormLang.Stage2.LinuxStartArgsStack

/-! The byte-at-a-time loop at 0x13b. Each iteration includes the bounds
check, the translated MOVZX, both actual INCs, the widened qword store,
TEST and JNE. Only the zero byte falls through to the final JMP. -/
namespace FormLang.Stage2.LinuxStart.Args
open Artifact (Bytes)
open HostPort
open LinuxExec (State)
open LinuxSeed (verify hostWords)
open SimdGuest.Host (lower)

variable {bs s : Bytes} {w : Window} {initial x : State} {d c a : Nat} {b : UInt8}

private theorem guard (ok : verify bs = true) (pos : Pos w x d c) (room : c < 200000) :
    Steps bs w.env 0x13b x 0x143 (x.setFlags true false) 2 := by
  refine .step (fetched ok (op := .cmpC 200000) (len := 6) rfl) ?_
    (one ok (pc := 0x141) (op := .jae 42) (len := 2) rfl (x := x.setFlags true false) rfl)
  simp only [tick,pos.cursor,Nat.mod_eq_of_lt (by omega : c < 2^32),room,decide_true,
    Nat.ne_of_lt room,decide_false]

private theorem loadInc (ok : verify bs = true) (same : Frame w initial x)
    (si : (x.reg .rsi).toNat = a) (byte : ByteAt w initial a b) :
    Steps bs w.env 0x143 x 0x149 (incSI (x.set .rax (UInt64.ofNat b.toNat))) 2 := by
  refine .step (fetched ok (op := .movzx) (len := 3) rfl) ?_
    (one ok (pc := 0x146) (op := .incSI) (len := 3) rfl
      (x := x.set .rax (UInt64.ofNat b.toNat)) rfl)
  rw [tick,read,si,byte.load same]; rfl

private theorem test (ok : verify bs = true) (ax : (x.reg .rax).toNat = b.toNat) :
    Steps bs w.env 0x14f x (if b = 0 then 0x153 else 0x13b)
      (x.setFlags false (decide (b = 0))) 2 := by
  have bound : b.toNat < 2^32 := Nat.lt_trans b.toNat_lt (by decide)
  have eq : b.toNat = 0 ↔ b = 0 := by change b.toNat = (0 : UInt8).toNat ↔ _; exact UInt8.toNat_inj
  refine .step (fetched ok (op := .testA) (len := 2) rfl) (next := 0x151)
    (y := x.setFlags false (decide (b = 0))) ?_ (one ok (op := .jne (-24)) (len := 2) rfl ?_)
  · simp only [tick,ax,Nat.mod_eq_of_lt bound,eq]
  · by_cases z : b = 0 <;> simp only [z,ite_true,ite_false,decide_true,decide_false] <;> rfl

/-- The high bits which enter the qword store are zero, independently of
old RAX and even when the byte's top bit is set. -/
theorem oneByte (ok : verify bs = true) (pos : Pos w x d c) (same : Frame w initial x)
    (si : (x.reg .rsi).toNat = a) (byte : ByteAt w initial a b) (room : c < 200000) :
    ∃ y, Steps bs w.env 0x13b x (if b = 0 then 0x153 else 0x13b) y 8 ∧
      Pos w y d (c+1) ∧ (y.reg .rsi).toNat = a+1 ∧ (y.reg .rax).toNat = b.toNat ∧
      Wrote w x y c b.toNat := by
  have bound : b.toNat < 2^64 := Nat.lt_trans b.toNat_lt (by decide)
  have hi : c < hostWords := Nat.lt_trans room (by decide)
  let u := x.setFlags true false
  let v := incSI (u.set .rax (UInt64.ofNat b.toNat))
  let z := {v with mem := w.put v.mem (lower c) b.toNat}
  have ax : (v.reg .rax).toNat = b.toNat := Nat.mod_eq_of_lt bound
  have base : (v.reg .r15).toNat = LinuxSeed.hostBase := pos.base
  have idx : (v.reg .rcx).toNat = c := pos.cursor
  have put : Steps bs w.env 0x149 v 0x14f (inc32 z .rcx) 2 :=
    .step (fetched ok (op := .storeAt .rcx .rax) (len := 4) rfl)
      (storeAt (w := w) base idx ax hi)
      (one ok (pc := 0x14d) (op := .inc32 .rcx) (len := 2) rfl (x := z) rfl)
  have load := loadInc ok (x := u) same si byte
  have branch := test ok (w := w) (x := inc32 z .rcx) (b := b) ax
  refine ⟨_,((guard ok pos room).trans load).trans (put.trans branch),
    ⟨⟨pos.sp,pos.base,pos.limit,pos.r8,pos.df⟩,pos.index,inc32_eq (x := z) (r := .rcx) idx (by omega)⟩,
    ?_,ax,wrote rfl hi bound⟩
  change (x.reg .rsi + 1).toNat = _
  have small := byte.canonical
  rw [UInt64.toNat_add,si,show (1 : UInt64).toNat = 1 from rfl,Nat.mod_eq_of_lt (by omega)]

/-- Every word through the first NUL, and no word outside that interval. -/
structure Scan (w : Window) (x y : State) (d c : Nat) (s : Bytes) : Prop where
  pos : Pos w y d (next c s)
  frame : Frame w x y
  words : HostPath.Through (view w y).mem c s
  away : ∀ j, j < hostWords → (j < c ∨ next c s ≤ j) → (view w y).mem j = (view w x).mem j

theorem scan (ok : verify bs = true) (pos : Pos w x d c) (same : Frame w initial x)
    (si : (x.reg .rsi).toNat = a) (str : CString w initial a s) (fits : next c s ≤ 200000) :
    ∃ y, Steps bs w.env 0x13b x 0x12b y (8*(s.length+1)+1) ∧ Scan w x y d c s := by
  induction str generalizing x c with
  | nil byte =>
    have room : c < 200000 := fits
    obtain ⟨y,run,atEnd,_,_,wr⟩ := oneByte ok pos same si byte room
    have back : Steps bs w.env 0x153 y 0x12b y 1 := one ok (op := .jmp (-42)) (len := 2) rfl rfl
    exact ⟨y,run.trans back,atEnd,wr.frame,wr.hit,
      fun j hj away => wr.away j hj (by change j < c ∨ c+1 ≤ j at away; omega)⟩
  | @cons a b t byte nz _ ih =>
    have eq : next c (b :: t) = next (c+1) t := by simp [next]; omega
    rw [eq] at fits
    have room : c < 200000 := by unfold next at fits; omega
    obtain ⟨u,head,atNext,si',_,wr⟩ := oneByte ok pos same si byte room
    rw [ite_eq_right nz] at head
    obtain ⟨y,tail,done⟩ := ih atNext (same.trans wr.frame) si' fits
    rw [List.length_cons,show 8*(t.length+1+1)+1 = 8 + (8*(t.length+1)+1) by omega]
    have hi : c < hostWords := Nat.lt_trans room (by decide)
    refine ⟨y,head.trans tail,eq.symm ▸ done.pos,wr.frame.trans done.frame,?_,?_⟩
    · rw [HostPath.Through]
      exact ⟨(done.away c hi (.inl (by omega))).trans wr.hit,nz,done.words⟩
    · intro j hj away
      rw [eq] at away
      have lt : c < next (c+1) t := by unfold next; omega
      exact (done.away j hj (by omega)).trans (wr.away j hj (by omega))

end FormLang.Stage2.LinuxStart.Args
