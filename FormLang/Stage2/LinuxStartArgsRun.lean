import FormLang.Stage2.LinuxStartArgsLoop

/-! The header, outer argv loop and successful exit edge. RSP on all of
these instructions is the original process RSP, not an `invoke` frame. -/
namespace FormLang.Stage2.LinuxStart.Args
open Artifact (Bytes)
open Hardware MemoryAccess HostPort
open LinuxExec (State bank)
open LinuxSeed (verify hostBase hostWords)
open SimdGuest.Host (lower)

variable {bs s : Bytes} {w : Window} {initial x : State} {d c : Nat}

structure Header (w : Window) (x y : State) : Prop where
  pos : Pos w y 0 100000
  frame : Frame w x y
  status : (view w y).mem 64 = 1
  argc : (view w y).mem 0 = 3
  away : ∀ j, j < hostWords → j ≠ 64 → j ≠ 0 → (view w y).mem j = (view w x).mem j

/-- The first three instructions initialize the arena registers and store
failure status 1 before the first process-stack load. -/
private theorem init (ok : verify bs = true) (w : Window) (x : State) :
    ∃ y, Steps bs w.env 0x100 x 0x117 y 3 ∧ Wrote w x y 64 1 ∧
      (y.reg .r15).toNat = hostBase ∧ (y.reg .r14).toNat = hostWords ∧
      y.reg .rsp = x.reg .rsp ∧ y.df = x.df := by
  let u := x.set .r15 (UInt64.ofNat hostBase)
  let v := {u with mem := w.put u.mem (lower 64) 1}
  have start : Steps bs w.env 0x100 x 0x106 u 1 :=
    one ok (op := .mov32 .r15 0x10000000) (len := 6) rfl rfl
  have store : Steps bs w.env 0x106 u 0x111 v 1 := by
    refine one ok (op := .storeI 0x200 1) (len := 11) rfl ?_
    have addr : ((u.reg .r15).toNat + 0x200) % 2^64 = lower 64 := by
      change (hostBase + 0x200) % 2^64 = lower 64
      decide
    rw [tick,addr]
    exact write_word w u 0x111 1 (i := 64) (by decide)
  have limit : Steps bs w.env 0x111 v 0x117 (v.set .r14 (UInt64.ofNat hostWords)) 1 :=
    one ok (op := .mov32 .r14 0x2000000) (len := 6) rfl rfl
  exact ⟨_,(start.trans store).trans limit,wrote rfl (by decide) (by decide),rfl,rfl,rfl,rfl⟩

private theorem count (ok : verify bs = true) (sp : (x.reg .rsp).toNat = w.sp)
    (argc : w.word x.mem w.sp = 3) :
    Steps bs w.env 0x117 x 0x121 ((x.set .r8 3).setFlags true false) 3 := by
  have mov : Steps bs w.env 0x117 x 0x11b (x.set .r8 3) 1 := by
    refine one ok (op := .argc) (len := 4) rfl ?_
    rw [tick,read,sp,w.loaded (.inr rfl),argc]; rfl
  let u := (x.set .r8 3).setFlags true false
  have cmp : Steps bs w.env 0x11b (x.set .r8 3) 0x11f u 1 :=
    one ok (op := .cmpCount 32) (len := 4) rfl rfl
  have ja : Steps bs w.env 0x11f u 0x121 u 1 := one ok (op := .ja 76) (len := 2) rfl rfl
  exact (mov.trans cmp).trans ja

private theorem first (ok : verify bs = true) (h : Regs w x) :
    ∃ y, Steps bs w.env 0x121 x 0x12b y 3 ∧ Pos w y 0 100000 ∧ Wrote w x y 0 3 := by
  let u := {x with mem := w.put x.mem (lower 0) 3}
  let v := u.set .rcx 100000
  have put : Steps bs w.env 0x121 x 0x124 u 1 := by
    refine one ok (op := .storeCount) (len := 3) rfl ?_
    rw [tick,h.base,h.r8]
    exact write_word w x 0x124 3 (i := 0) (by decide)
  have mov : Steps bs w.env 0x124 u 0x129 v 1 :=
    one ok (op := .mov32 .rcx 100000) (len := 5) rfl rfl
  have xor : Steps bs w.env 0x129 v 0x12b ((v.set .rdx 0).setFlags false true) 1 :=
    one ok (op := .zeroD) (len := 2) rfl rfl
  exact ⟨_,(put.trans mov).trans xor,⟨⟨h.sp,h.base,h.limit,h.r8,h.df⟩,rfl,rfl⟩,
    wrote rfl (by decide) (by decide)⟩

/-- Actual load from the initial RSP after a disjoint translated store. -/
theorem header (ok : verify bs = true) (stack : Stack w) (sp : (x.reg .rsp).toNat = w.sp)
    (df : x.df = false) (argc : w.word x.mem w.sp = 3) :
    ∃ y, Steps bs w.env 0x100 x 0x12b y 9 ∧ Header w x y := by
  obtain ⟨u,entry,wr,base,limit,usp,udf⟩ := init ok w x
  have ptr := congrArg UInt64.toNat usp |>.trans sp
  have kept : w.word u.mem w.sp = w.word x.mem w.sp :=
    word_eq (w := w) fun p hp => wr.frame p (stack.caller hp).ram
  have check := count ok ptr (kept.trans argc)
  have regs : Regs w ((u.set .r8 3).setFlags true false) := ⟨ptr,base,limit,rfl,udf.trans df⟩
  obtain ⟨y,run,pos,wc⟩ := first ok regs
  exact ⟨y,(entry.trans check).trans run,pos,wr.frame.trans wc.frame,
    (wc.away 64 (by decide) (by decide)).trans wr.hit,wc.hit,
    fun j hj h64 h0 => (wc.away j hj h0).trans (wr.away j hj h64)⟩

private theorem more (ok : verify bs = true) (pos : Pos w x d c) (hd : d < 3) :
    Steps bs w.env 0x12b x 0x130 (x.setFlags true false) 2 := by
  refine .step (fetched ok (op := .cmpD) (len := 3) rfl) ?_
    (one ok (pc := 0x12e) (op := .je 37) (len := 2) rfl (x := x.setFlags true false) rfl)
  simp only [tick,pos.index,pos.r8,hd,decide_true,Nat.ne_of_lt hd,decide_false]

/-- All three argv slots are covered by `w` at SP+8+8*d. This proves the
SIB address does not wrap and uses the original pointer, not a guessed RSI. -/
private theorem pointer (ok : verify bs = true) (pos : Pos w x d c) (hd : d < 3)
    (same : Frame w initial x) :
    Steps bs w.env 0x130 x 0x135 (x.set .rsi (UInt64.ofNat (argv w initial d))) 1 := by
  have bound := w.canonical
  have addr : ((x.reg .rsp).toNat + 8*(x.reg .rdx).toNat + 8) % 2^64 = bank w.sp d := by
    rw [pos.sp,pos.index,Nat.mod_eq_of_lt (by omega),bank]; omega
  have loaded : load w.env x.mem (bank w.sp d) 8 = .ok (argv w initial d) := by
    rw [← same.pointer hd]; exact w.loaded (.inl (.reg (by omega))) x.mem
  refine one ok (op := .pointer 8) (len := 5) rfl ?_
  rw [tick,read,addr,loaded]; rfl

private theorem claim (ok : verify bs = true) (pos : Pos w x d c) (hd : d < 3)
    (same : Frame w initial x) :
    ∃ y, Steps bs w.env 0x12b x 0x13b y 5 ∧ Pos w y (d+1) c ∧
      (y.reg .rsi).toNat = argv w initial d ∧ Wrote w x y (d+1) c := by
  let u := x.setFlags true false
  let v := u.set .rsi (UInt64.ofNat (argv w initial d))
  let z := inc32 v .rdx
  have pu : Pos w u d c := ⟨⟨pos.sp,pos.base,pos.limit,pos.r8,pos.df⟩,pos.index,pos.cursor⟩
  have load := pointer ok pu hd (initial := initial) same
  have inc : Steps bs w.env 0x135 v 0x137 z 1 := one ok (op := .inc32 .rdx) (len := 2) rfl rfl
  have idx : (z.reg .rdx).toNat = d+1 := inc32_eq (x := v) (r := .rdx) pos.index (by omega)
  have base : (z.reg .r15).toNat = hostBase := pos.base
  have off : (z.reg .rcx).toNat = c := pos.cursor
  have hi : d+1 < hostWords := by unfold hostWords; omega
  have put : Steps bs w.env 0x137 z 0x13b {z with mem := w.put z.mem (lower (d+1)) c} 1 :=
    one ok (op := .storeAt .rdx .rcx) (len := 4) rfl (storeAt base idx off hi)
  have small : argv w initial d < 2^64 := w.word_lt (.reg (by omega : d ≤ 26)) _
  refine ⟨_,((more ok pos hd).trans load).trans (inc.trans put),
    ⟨⟨pos.sp,base,pos.limit,pos.r8,pos.df⟩,idx,off⟩,Nat.mod_eq_of_lt small,wrote rfl hi ?_⟩
  rw [← pos.cursor]; exact UInt64.toNat_lt _

structure Argument (w : Window) (x y : State) (d c : Nat) (s : Bytes) : Prop where
  pos : Pos w y (d+1) (next c s)
  frame : Frame w x y
  ptr : (view w y).mem (d+1) = c
  words : HostPath.Through (view w y).mem c s
  away : ∀ j, j < hostWords → j ≠ d+1 → (j < c ∨ next c s ≤ j) →
    (view w y).mem j = (view w x).mem j

def cost (s : Bytes) := 5 + (8*(s.length+1)+1)

theorem argument (ok : verify bs = true) (pos : Pos w x d c) (hd : d < 3) (lo : 100000 ≤ c)
    (same : Frame w initial x) (str : CString w initial (argv w initial d) s)
    (fits : next c s ≤ 200000) :
    ∃ y, Steps bs w.env 0x12b x 0x12b y (cost s) ∧ Argument w x y d c s := by
  obtain ⟨u,enter,atStart,si,wr⟩ := claim ok pos hd same
  obtain ⟨y,run,done⟩ := scan ok atStart (same.trans wr.frame) si str fits
  have hi : d+1 < hostWords := by unfold hostWords; omega
  exact ⟨y,enter.trans run,done.pos,wr.frame.trans done.frame,
    (done.away (d+1) hi (.inl (by omega))).trans wr.hit,done.words,
    fun j hj ne outside => (done.away j hj outside).trans (wr.away j hj ne)⟩

/-- The fourth comparison takes JE to the resource CALL. -/
theorem finish (ok : verify bs = true) (pos : Pos w x 3 c) :
    Steps bs w.env 0x12b x 0x155 (x.setFlags false true) 2 := by
  refine .step (fetched ok (op := .cmpD) (len := 3) rfl) ?_
    (one ok (pc := 0x12e) (op := .je 37) (len := 2) rfl (x := x.setFlags false true) rfl)
  rw [tick,pos.index,pos.r8]; rfl

end FormLang.Stage2.LinuxStart.Args
