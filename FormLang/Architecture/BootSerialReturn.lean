import FormLang.Architecture.BootExitSetup

/-! The serial report on the vector-129 exit path, executed from its linked
bytes. `BootExitToReset.reported` erases the computation between CALLs
(bodies `id`). Here the valid trace row (0x13cc..0x13ed), hex (0x2010) and
putc (0x2031) are decoded from the image spans pinned by `Receipt.accept`
(`code_eq`) and run by a small-step semantics `Run` for exactly the forms they
use, with IN/OUT as port events and LSR values from an arbitrary oracle.

Proved: the run returns by RET to 0x100295 within `rowBound B` instructions
(`trace`), touches only ports 0x3fd (read) and 0x3f8 (write) (`Uart`), stores
only the three CALL return words in `[word i 2, frame i)` and preserves RSP,
RBX, DF and the translation context (`Eff`). `reaches_reset_serial` composes
this with `BootExitSetup.reaches_reset_warm`: the real post-report state
reaches form_reset with `Ready` and `Scrub.Low.Call`.

Remaining premises and limits:
* `Within B lsr`: THRE is observed within `B` LSR reads from every point
  (device model; nonvacuous by `within_ready`, used in `reaches_reset_ready`).
* Guard prefix 0x1383..0x13cc of the trace routine is not executed. Its
  effect is covered for registers only by quantifying RSI (`start`); its
  flags are dead at 0x13cc. The route to the valid row is the sampled
  `Receipt.route` fact of `BootExitToReset.complete`.
* Field loads `mov rax,[rbx+32]/[rsi]/[rsi+8]` read memory untranslated and
  write only RAX. No fetch translation, no interrupts during the report. -/

namespace FormLang.Architecture.BootSerialReturn
open Backend.X64 Backend.X64.Dispatch BootPair BootWrapped BootInterrupt BootSerialAccess
open BootExitToReset
open BootTSS (tenant)

/-- The instruction forms used by the valid trace row, hex and putc. -/
inductive Op where
  | movRaxMem (base d : Nat)
  | movRdiRax
  | movEcx (n : Nat)
  | rolRdi (n : Nat)
  | movEaxEdi
  | andAl (n : Nat)
  | cmpAl (n : Nat)
  | jb (d : Int)
  | addAl (n : Nat)
  | call (d : Int)
  | loop (d : Int)
  | movAl (n : Nat)
  | movAhAl
  | movDx (n : Nat)
  | inAlDx
  | testAl (n : Nat)
  | jz (d : Int)
  | movAlAh
  | outDxAl
  | ret
  deriving DecidableEq

def rel8 (d : Nat) : Int := if d < 128 then d else (d : Int) - 256
def rel32 (a b c d : Nat) : Int :=
  let v := a + 256*(b + 256*(c + 256*d))
  if v < 2^31 then v else (v : Int) - 2^32

def decodeOp : List Nat → Option (Op × Nat)
  | 0x48 :: 0x8b :: 0x43 :: d :: _ => some (.movRaxMem 3 d, 4)
  | 0x48 :: 0x8b :: 0x06 :: _ => some (.movRaxMem 6 0, 3)
  | 0x48 :: 0x8b :: 0x46 :: d :: _ => some (.movRaxMem 6 d, 4)
  | 0x48 :: 0x89 :: 0xc7 :: _ => some (.movRdiRax, 3)
  | 0x48 :: 0xc1 :: 0xc7 :: n :: _ => some (.rolRdi n, 4)
  | 0xb9 :: a :: b :: c :: d :: _ => some (.movEcx (a + 256*(b + 256*(c + 256*d))), 5)
  | 0x89 :: 0xf8 :: _ => some (.movEaxEdi, 2)
  | 0x24 :: n :: _ => some (.andAl n, 2)
  | 0x3c :: n :: _ => some (.cmpAl n, 2)
  | 0x72 :: d :: _ => some (.jb (rel8 d), 2)
  | 0x04 :: n :: _ => some (.addAl n, 2)
  | 0xe8 :: a :: b :: c :: d :: _ => some (.call (rel32 a b c d), 5)
  | 0xe2 :: d :: _ => some (.loop (rel8 d), 2)
  | 0xb0 :: n :: _ => some (.movAl n, 2)
  | 0x88 :: 0xc4 :: _ => some (.movAhAl, 2)
  | 0x66 :: 0xba :: a :: b :: _ => some (.movDx (a + 256*b), 4)
  | 0xec :: _ => some (.inAlDx, 1)
  | 0xa8 :: n :: _ => some (.testAl n, 2)
  | 0x74 :: d :: _ => some (.jz (rel8 d), 2)
  | 0x88 :: 0xe0 :: _ => some (.movAlAh, 2)
  | 0xee :: _ => some (.outDxAl, 1)
  | 0xc3 :: _ => some (.ret, 1)
  | _ => none

def nats (bs : List UInt8) : List Nat := bs.map UInt8.toNat

/-- Instruction fetch at a supervisor VA from the linked image bytes: the
valid trace row (0x13cc..0x13ee), hex and putc. -/
def window (row hex putc : List Nat) (pc : Nat) : Option (Op × Nat) :=
  if 0x1003cc ≤ pc ∧ pc < 0x1003ee then decodeOp ((row.drop 0x49).drop (pc - 0x1003cc))
  else if 0x101010 ≤ pc ∧ pc < 0x101031 then decodeOp (hex.drop (pc - 0x101010))
  else if 0x101031 ≤ pc ∧ pc < 0x101044 then decodeOp (putc.drop (pc - 0x101031))
  else none

def code (b : ByteArray) := window (nats (span b 0x1383 138)) (nats (span b 0x2010 33))
  (nats (span b 0x2031 19))

def fixed := window (nats Receipt.traceBytes) (nats Receipt.hexBytes) (nats Receipt.putcBytes)

example : fixed 0x1003cc = some (.movRaxMem 3 32, 4) := by decide
example : fixed 0x1003d0 = some (.call (0x101010 - 0x1003d5), 5) := by decide
example : fixed 0x10103a = some (.jz (-5), 2) := by decide


private theorem read_span {b : ByteArray} (cert : Receipt.accept b) {off bs}
    (mem : (off,bs) ∈ Receipt.spans) : span b off bs.length = bs := by
  unfold span
  rw [Receipt.linked cert mem]

/-- The fetched instructions are those of the accepted image. -/
theorem code_eq {b : ByteArray} (cert : Receipt.accept b) : code b = fixed := by
  have t := read_span cert (off := 0x1383) (bs := Receipt.traceBytes) (by
    unfold Receipt.spans; iterate 5 apply List.Mem.tail
    exact .head _)
  have x := read_span cert (off := 0x2010) (bs := Receipt.hexBytes) (by
    unfold Receipt.spans; iterate 7 apply List.Mem.tail
    exact .head _)
  have p := read_span cert (off := 0x2031) (bs := Receipt.putcBytes) (by
    unfold Receipt.spans; iterate 8 apply List.Mem.tail
    exact .head _)
  change span b 0x1383 138 = _ at t
  change span b 0x2010 33 = _ at x
  change span b 0x2031 19 = _ at p
  unfold code fixed
  rw [t,x,p]

/-! Semantics. Port I/O is an event log; LSR reads come from an arbitrary
device oracle `lsr` indexed by the number of reads so far. -/

inductive Event where
  | rd (port : Nat)
  | wr (port v : Nat)
  deriving DecidableEq

structure S where
  x : XSt
  pc : Nat
  reads : Nat := 0
  log : List Event := []

def al (x : XSt) := x.r 0 % 256
def setAl (x : XSt) (v : Nat) := x.set 0 (x.r 0 / 256 * 256 + v % 256)

def jump (pc : Nat) (d : Int) : Nat := ((pc : Int) + d).toNat

/-- Field loads are untranslated reads that write only RAX. -/
def exec (lsr : Nat → Nat) (op : Op) (len : Nat) (s : S) : S :=
  let nx := s.pc + len
  let x := s.x
  match op with
  | .movRaxMem b d => {s with x := x.set 0 (x.m.mem (x.r b + d)), pc := nx}
  | .movRdiRax => {s with x := x.set 7 (x.r 0), pc := nx}
  | .movEcx n => {s with x := x.set 1 n, pc := nx}
  | .rolRdi n =>
    let v := x.r 7 % 2^64
    {s with x := x.set 7 ((v * 2^n + v / 2^(64-n)) % 2^64), pc := nx}
  | .movEaxEdi => {s with x := x.set 0 (x.r 7 % 2^32), pc := nx}
  | .andAl n =>
    let a := al x &&& n
    {s with x := {setAl x a with cf := false, zf := decide (a = 0)}, pc := nx}
  | .cmpAl n => {s with x := {x with cf := decide (al x < n), zf := decide (al x = n)}, pc := nx}
  | .jb d => {s with pc := if x.cf then jump nx d else nx}
  | .addAl n =>
    let a := (al x + n) % 256
    {s with x := {setAl x a with cf := decide (256 ≤ al x + n), zf := decide (a = 0)}, pc := nx}
  | .call d => {s with x := BootCallSite.call x nx, pc := jump nx d}
  | .loop d =>
    let c := (x.r 1 + 2^64 - 1) % 2^64
    {s with x := x.set 1 c, pc := if c = 0 then nx else jump nx d}
  | .movAl n => {s with x := setAl x n, pc := nx}
  | .movAhAl => {s with x := x.set 0 (x.r 0 / 65536 * 65536 + al x * 256 + al x), pc := nx}
  | .movDx n => {s with x := x.set 2 (x.r 2 / 65536 * 65536 + n), pc := nx}
  | .inAlDx => ⟨setAl x (lsr s.reads), nx, s.reads + 1, s.log ++ [.rd (x.r 2 % 65536)]⟩
  | .testAl n => {s with x := {x with cf := false, zf := decide (al x &&& n = 0)}, pc := nx}
  | .jz d => {s with pc := if x.zf then jump nx d else nx}
  | .movAlAh => {s with x := setAl x (x.r 0 / 256 % 256), pc := nx}
  | .outDxAl => {s with pc := nx, log := s.log ++ [.wr (x.r 2 % 65536) (al x)]}
  | .ret => {s with x := exec1 .ret x, pc := x.m.mem (x.r RSP)}

inductive Run (lsr : Nat → Nat) (c : Nat → Option (Op × Nat)) : S → S → Nat → Prop where
  | refl (s) : Run lsr c s s 0
  | step {s t op len n} : c s.pc = some (op,len) → Run lsr c (exec lsr op len s) t n →
      Run lsr c s t (n+1)

theorem Run.trans {lsr c} {s t u : S} {n m : Nat} (a : Run lsr c s t n) (b : Run lsr c t u m) :
    Run lsr c s u (n+m) := by
  induction a with
  | refl => simpa using b
  | step f _ ih => rw [Nat.add_right_comm]; exact .step f (ih b)

/-- LSR bit 5 (transmit holding register empty) in the byte read by IN AL,DX. -/
def thre (v : Nat) : Prop := v % 256 &&& 32 ≠ 0

instance : DecidablePred thre := fun _ => inferInstanceAs (Decidable (_ ≠ _))

/-- UART ready model: from every read index, THRE is seen within `B` reads. -/
def Within (B : Nat) (lsr : Nat → Nat) : Prop := ∀ n, ∃ k, k < B ∧ thre (lsr (n+k))

/-- Only LSR reads at 0x3fd and THR writes at 0x3f8. -/
def Uart (s : S) : Prop := ∀ e ∈ s.log, e = .rd 0x3fd ∨ ∃ v, e = .wr 0x3f8 v

/-- Nonvacuity of the device premise: an always-ready UART. -/
theorem within_ready : Within 1 (fun _ => 0x20) := fun _ => ⟨0,by decide,by show thre 32; unfold thre; decide⟩


/-! Register-only steps. -/

structure Keep (x y : XSt) : Prop where
  mem : y.m.mem = x.m.mem
  stable : Low.Stable x y
  df : y.df = x.df
  job : y.r 3 = x.r 3
  sp : y.r RSP = x.r RSP
  rcx : y.r 1 = x.r 1

theorem Keep.refl (x : XSt) : Keep x x := ⟨rfl,⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl⟩

theorem Keep.trans {x y z : XSt} (a : Keep x y) (b : Keep y z) : Keep x z :=
  ⟨b.mem.trans a.mem,a.stable.trans b.stable,b.df.trans a.df,b.job.trans a.job,
    b.sp.trans a.sp,b.rcx.trans a.rcx⟩

theorem keep_set (x : XSt) {q : Nat} (v : Nat) (h1 : q ≠ 1) (h3 : q ≠ 3) (h4 : q ≠ RSP) :
    Keep x (x.set q v) :=
  ⟨rfl,⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,by simp [Ne.symm h3],by simp [Ne.symm h4],by simp [Ne.symm h1]⟩

theorem keep_flags (x : XSt) (c z : Bool) : Keep x {x with cf := c, zf := z} :=
  ⟨rfl,⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl⟩

theorem keep_al (x : XSt) (v : Nat) (c z : Bool) : Keep x {setAl x v with cf := c, zf := z} :=
  (keep_set x _ (by decide) (by decide) (by decide)).trans (keep_flags _ c z)

theorem al_setAl (x : XSt) (v : Nat) : al (setAl x v) = v % 256 := by
  unfold al setAl; simp

def Op.simple : Op → Bool
  | .movRaxMem .. | .movRdiRax | .rolRdi _ | .movEaxEdi | .andAl _ | .cmpAl _ | .addAl _
  | .movAl _ | .movAhAl | .movDx _ | .testAl _ | .movAlAh => true
  | _ => false

theorem simple_exec {op : Op} (h : op.simple = true) (lsr : Nat → Nat) (len : Nat) (s : S) :
    let t := exec lsr op len s
    Keep s.x t.x ∧ t.pc = s.pc + len ∧ t.reads = s.reads ∧ t.log = s.log := by
  cases op
  all_goals first | (simp [Op.simple] at h; done) | refine ⟨?_,rfl,rfl,rfl⟩
  all_goals first
    | exact keep_set _ _ (by decide) (by decide) (by decide)
    | exact keep_flags _ _ _
    | exact keep_al _ _ _ _

variable {lsr : Nat → Nat}

theorem simple_step {s : S} {P op len} (hpc : s.pc = P) (hf : fixed P = some (op,len))
    (hs : op.simple = true) :
    ∃ t, Run lsr fixed s t 1 ∧ Keep s.x t.x ∧ t.pc = P + len ∧ t.reads = s.reads ∧ t.log = s.log := by
  obtain ⟨k,p,r,l⟩ := simple_exec hs lsr len s
  exact ⟨_,.step (by rw [hpc]; exact hf) (.refl _),k,by rw [p,hpc],r,l⟩

theorem uart_keep {s t : S} (u : Uart s) (l : t.log = s.log) : Uart t := by
  intro e he; rw [l] at he; exact u e he

theorem thre_iff (x : XSt) (v : Nat) : (al (setAl x v) &&& 32 = 0) ↔ ¬thre v := by
  rw [al_setAl]; unfold thre; simp

theorem poll_once (s : S) (hpc : s.pc = 0x101037) (dx : s.x.r 2 % 65536 = 0x3fd) (u : Uart s) :
    ∃ t, Run lsr fixed s t 3 ∧ t.pc = (if thre (lsr s.reads) then 0x10103c else 0x101037) ∧
      Keep s.x t.x ∧ t.x.r 2 = s.x.r 2 ∧ Uart t ∧ t.reads = s.reads + 1 := by
  refine ⟨_,.step (op := .inAlDx) (len := 1) (by rw [hpc]; decide)
    (.step (op := .testAl 32) (len := 2) ?_ (.step (op := .jz (-5)) (len := 2) ?_ (.refl _))),
    ?_,?_,?_,?_,rfl⟩
  · show fixed (s.pc+1) = _; rw [hpc]; decide
  · show fixed (s.pc+1+2) = _; rw [hpc]; decide
  · show (if _ then _ else _) = _
    simp only [exec,hpc]
    by_cases h : thre (lsr s.reads)
    · have : ¬(al (setAl s.x (lsr s.reads)) &&& 32 = 0) := fun e => (thre_iff _ _).mp e h
      simp [this,h]
    · have : al (setAl s.x (lsr s.reads)) &&& 32 = 0 := (thre_iff _ _).mpr h
      simp [this,h,jump]
  · exact (keep_set _ _ (by decide) (by decide) (by decide)).trans (keep_flags _ _ _)
  · show (setAl s.x _).r 2 = _; simp [setAl]
  · intro e he
    simp only [exec,List.mem_append,List.mem_singleton] at he
    rcases he with he | he
    · exact u e he
    · left; rw [he,dx]

theorem poll : ∀ k (s : S), s.pc = 0x101037 → s.x.r 2 % 65536 = 0x3fd → Uart s →
    (∀ j, j < k → ¬thre (lsr (s.reads+j))) → thre (lsr (s.reads+k)) →
    ∃ t, Run lsr fixed s t (3*(k+1)) ∧ t.pc = 0x10103c ∧ Keep s.x t.x ∧ t.x.r 2 = s.x.r 2 ∧
      Uart t ∧ t.reads = s.reads + k + 1 := by
  intro k
  induction k with
  | zero =>
    intro s hpc dx u _ ok
    obtain ⟨t,r,pc,kp,d,ut,rd⟩ := poll_once (lsr := lsr) s hpc dx u
    rw [Nat.add_zero] at ok
    exact ⟨t,r,by rw [pc]; simp [ok],kp,d,ut,rd⟩
  | succ k ih =>
    intro s hpc dx u no ok
    obtain ⟨t,r,pc,kp,d,ut,rd⟩ := poll_once (lsr := lsr) s hpc dx u
    have miss := no 0 (by omega)
    rw [Nat.add_zero] at miss
    simp only [miss,ite_false] at pc
    obtain ⟨v,r',pc',kp',d',uv,rd'⟩ := ih t pc (by rw [d]; exact dx) ut
      (fun j hj => by rw [rd,Nat.add_assoc,Nat.add_comm 1]; exact no (j+1) (by omega))
      (by rw [rd,Nat.add_assoc,Nat.add_comm 1]; exact ok)
    refine ⟨v,?_,pc',kp.trans kp',d'.trans d,uv,by rw [rd',rd]; omega⟩
    have := r.trans r'
    rwa [show 3 + 3*(k+1) = 3*(k+1+1) by omega] at this


theorem least {P : Nat → Prop} : ∀ k, (∃ j, j ≤ k ∧ P j) → ∃ m, m ≤ k ∧ P m ∧ ∀ j, j < m → ¬P j
  | 0, ⟨j,hj,p⟩ => ⟨0,Nat.le_refl _,by rwa [show j = 0 by omega] at p,fun _ h => absurd h (by omega)⟩
  | k+1, ⟨j,hj,p⟩ => by
    by_cases h : ∃ j, j ≤ k ∧ P j
    · obtain ⟨m,hm,pm,lt⟩ := least k h
      exact ⟨m,by omega,pm,lt⟩
    · have : j = k+1 := by
        apply Classical.byContradiction; intro ne; exact h ⟨j,by omega,p⟩
      subst this
      exact ⟨k+1,Nat.le_refl _,p,fun i hi pi => h ⟨i,by omega,pi⟩⟩

/-- A return to the popped operand: only RSP, RAX, RDX, RDI and flags may change. -/
structure Ret (x y : XSt) : Prop where
  mem : y.m.mem = x.m.mem
  stable : Low.Stable x y
  df : y.df = x.df
  job : y.r 3 = x.r 3
  rcx : y.r 1 = x.r 1
  sp : y.r RSP = x.r RSP + 8

def putcBound (B : Nat) := 3*B + 6

/-- putc polls LSR at 0x3fd until THRE, writes THR at 0x3f8 and returns. -/
theorem putc {B : Nat} (w : Within B lsr) (s : S) (hpc : s.pc = 0x101031) (u : Uart s) :
    ∃ t n, Run lsr fixed s t n ∧ n ≤ putcBound B ∧ t.pc = s.x.m.mem (s.x.r RSP) ∧
      Ret s.x t.x ∧ Uart t := by
  obtain ⟨s1,r1,k1,p1,_,l1⟩ := simple_step (lsr := lsr) hpc
    (show fixed 0x101031 = some (.movAhAl,2) by decide) rfl
  let s2 := exec lsr (.movDx 0x3fd) 4 s1
  have r2 : Run lsr fixed s1 s2 1 := .step (by rw [p1]; decide) (.refl _)
  have k2 : Keep s1.x s2.x := keep_set _ _ (by decide) (by decide) (by decide)
  have dx : s2.x.r 2 % 65536 = 0x3fd := by simp [s2,exec]
  have p2 : s2.pc = 0x101037 := by simp [s2,exec,p1]
  have u2 : Uart s2 := uart_keep (uart_keep u l1) rfl
  obtain ⟨k,kB,ok⟩ := w s2.reads
  obtain ⟨m,mk,pm,lt⟩ := least (P := fun n => thre (lsr (s2.reads+n))) k ⟨k,Nat.le_refl _,ok⟩
  obtain ⟨s3,r3,p3,k3,_,u3,_⟩ := poll m s2 p2 dx u2 lt pm
  obtain ⟨s4,r4,k4,p4,_,l4⟩ := simple_step (lsr := lsr) p3
    (show fixed 0x10103c = some (.movAlAh,2) by decide) rfl
  let s5 := exec lsr (.movDx 0x3f8) 4 s4
  have r5 : Run lsr fixed s4 s5 1 := .step (by rw [p4]; decide) (.refl _)
  have k5 : Keep s4.x s5.x := keep_set _ _ (by decide) (by decide) (by decide)
  have dx5 : s5.x.r 2 % 65536 = 0x3f8 := by simp [s5,exec]
  have p5 : s5.pc = 0x101042 := by simp [s5,exec,p4]
  let s6 := exec lsr .outDxAl 1 s5
  have r6 : Run lsr fixed s5 s6 1 := .step (by rw [p5]; decide) (.refl _)
  have u6 : Uart s6 := by
    intro e he
    simp only [s6,exec,List.mem_append,List.mem_singleton] at he
    rcases he with he | he
    · exact uart_keep (uart_keep u3 l4) rfl e he
    · right; exact ⟨_,by rw [he,dx5]⟩
  have p6 : s6.pc = 0x101043 := by simp [s6,exec,p5]
  let s7 := exec lsr .ret 1 s6
  have r7 : Run lsr fixed s6 s7 1 := .step (by rw [p6]; decide) (.refl _)
  have kk : Keep s.x s6.x := k1.trans (k2.trans (k3.trans (k4.trans k5)))
  refine ⟨s7,_,r1.trans (r2.trans (r3.trans (r4.trans (r5.trans (r6.trans r7))))),?_,?_,?_,u6⟩
  · unfold putcBound; omega
  · show s6.x.m.mem (s6.x.r RSP) = _; rw [kk.mem,kk.sp]
  · have e : s7.x = s6.x.set RSP (s6.x.r RSP + 8) := rfl
    rw [e]
    exact ⟨kk.mem,kk.stable.trans ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,kk.df,by simp [RSP,kk.job],by simp [RSP,kk.rcx],by simp [kk.sp]⟩


/-! Stack discipline: the only stores are the CALL return words. -/

/-- Same frame level: only words in `[word i 2, x.r RSP)` may change. -/
structure Eff (i : Bool) (x y : XSt) : Prop where
  sp : y.r RSP = x.r RSP
  job : y.r 3 = x.r 3
  df : y.df = x.df
  stable : Low.Stable x y
  rest : ∀ a, a < word i 2 ∨ x.r RSP ≤ a → y.m.mem a = x.m.mem a

/-- Returned to the caller: like `Eff`, with the return word popped. -/
structure BRet (i : Bool) (x y : XSt) : Prop where
  sp : y.r RSP = x.r RSP + 8
  job : y.r 3 = x.r 3
  df : y.df = x.df
  stable : Low.Stable x y
  rest : ∀ a, a < word i 2 ∨ x.r RSP ≤ a → y.m.mem a = x.m.mem a

variable {i : Bool} {x y z : XSt}

theorem Keep.eff (k : Keep x y) : Eff i x y :=
  ⟨k.sp,k.job,k.df,k.stable,fun a _ => by rw [k.mem]⟩

theorem Eff.trans (a : Eff i x y) (b : Eff i y z) : Eff i x z :=
  ⟨b.sp.trans a.sp,b.job.trans a.job,b.df.trans a.df,a.stable.trans b.stable,
    fun p hp => (b.rest p (by rw [a.sp]; exact hp)).trans (a.rest p hp)⟩

theorem Eff.keep (a : Eff i x y) (b : Keep y z) : Eff i x z := a.trans b.eff

theorem Eff.ret (a : Eff i x y) (b : BRet i y z) : BRet i x z :=
  ⟨by rw [b.sp,a.sp],b.job.trans a.job,b.df.trans a.df,a.stable.trans b.stable,
    fun p hp => (b.rest p (by rw [a.sp]; exact hp)).trans (a.rest p hp)⟩

theorem Ret.bret (r : Ret x y) : BRet i x y :=
  ⟨r.sp,r.job,r.df,r.stable,fun _ _ => by rw [r.mem]⟩

theorem Eff.level {k} (l : Level x i k) (e : Eff i x y) : Level y i k :=
  ⟨by rw [e.sp]; exact l.sp,fun w => e.stable.hit (l.hits w)⟩

theorem Eff.effect (e : Eff i x y) : Effect i x y := ⟨e.sp,e.job,e.df,e.stable,e.rest⟩

/-- A callee entered at level `k` returns to its return word within `N`
steps. With `c` it also preserves RCX. -/
def Body (lsr : Nat → Nat) (P k N : Nat) (c : Bool) : Prop :=
  ∀ (i : Bool) (s : S), Level s.x i k → s.pc = P → Uart s →
    ∃ t n, Run lsr fixed s t n ∧ n ≤ N ∧ t.pc = s.x.m.mem (s.x.r RSP) ∧ BRet i s.x t.x ∧
      (c → t.x.r 1 = s.x.r 1) ∧ Uart t

theorem putc_body {B : Nat} (w : Within B lsr) (k : Nat) :
    Body lsr 0x101031 k (putcBound B) true := by
  intro i s _ hpc u
  obtain ⟨t,n,r,b,pc,ret,ut⟩ := putc w s hpc u
  exact ⟨t,n,r,b,pc,ret.bret,fun _ => ret.rcx,ut⟩

private theorem registers {k} (l : Level x i k) (hk : k < 3) (ra : Nat) :
    let t := BootCallSite.call x ra
    (∀ q, q ≠ RSP → t.r q = x.r q) ∧ t.df = x.df := by
  have addr : x.r RSP - 8 = word i k := by have := (bounds i hk).2.1; have := l.sp; omega
  have hit : Low.Hit (x.set 0 ra).m ((x.set 0 ra).r RSP - 8) true := by
    change Low.Hit x.m (x.r RSP - 8) true
    rw [addr]; exact byte_hit hk (l.hits true) 0 (by decide)
  have reg := Low.pushSlot (r := 0) (by decide) hit
  have df := exec1_df (.push 0) (x.set 0 ra)
  unfold BootCallSite.call
  generalize exec1 (.push 0) (x.set 0 ra) = u at reg df ⊢
  refine ⟨?_,df⟩
  intro q hq
  by_cases zero : q = 0 <;> simp [reg.2.1 q hq,zero]

/-- A CALL to a returning body is a same-level step. -/
theorem call_step {k P N Q : Nat} {d : Int} {c : Bool} {s : S} (hk : k < 3)
    (body : Body lsr P (k+1) N c)
    (l : Level s.x i k) (hpc : s.pc = Q) (hf : fixed Q = some (.call d,5)) (tg : jump (Q+5) d = P)
    (u : Uart s) :
    ∃ t n, Run lsr fixed s t n ∧ n ≤ N+1 ∧ t.pc = Q+5 ∧ Eff i s.x t.x ∧
      (c → t.x.r 1 = s.x.r 1) ∧ Uart t := by
  let s1 := exec lsr (.call d) 5 s
  have ex : s1.x = BootCallSite.call s.x (Q+5) := by simp [s1,exec,hpc]
  have pc1 : s1.pc = P := by simp [s1,exec,hpc,tg]
  have p := push l hk ⟨0,0,Q+5⟩
  have rg := registers l hk (Q+5)
  rw [← ex] at p rg
  obtain ⟨t,n,r,b,pc,br,cx,ut⟩ := body i s1 p.next pc1 u
  refine ⟨t,n+1,.step (by rw [hpc]; exact hf) r,by omega,?_,⟨?_,?_,?_,?_,?_⟩,?_,ut⟩
  · rw [pc]; exact p.readback
  · rw [br.sp]; exact p.pop
  · rw [br.job]; exact rg.1 3 (by decide)
  · rw [br.df]; exact rg.2
  · exact p.stable.trans br.stable
  · intro a ha
    have lt : s1.x.r RSP + 8 = s.x.r RSP := p.pop
    have lo : word i 2 ≤ s1.x.r RSP := by rw [p.sp]; unfold BootSerialAccess.word; omega
    rw [br.rest a (by omega),p.store,← p.sp,X86.upd,ite_eq_right (by omega)]
  · intro hc; rw [cx hc]; exact rg.1 1 (by decide)


theorem eff_set (x : XSt) {q : Nat} (v : Nat) (h3 : q ≠ 3) (h4 : q ≠ RSP) : Eff i x (x.set q v) :=
  ⟨by simp [Ne.symm h4],by simp [Ne.symm h3],rfl,⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,fun _ _ => rfl⟩

theorem sstep {x0 : XSt} {s : S} {P op len} (e : Eff i x0 s.x) (hpc : s.pc = P)
    (hf : fixed P = some (op,len)) (hs : op.simple = true) (u : Uart s) :
    ∃ t, Run lsr fixed s t 1 ∧ Eff i x0 t.x ∧ t.x.r 1 = s.x.r 1 ∧ t.pc = P + len ∧ Uart t := by
  obtain ⟨t,r,k,pc,_,l⟩ := simple_step (lsr := lsr) hpc hf hs
  exact ⟨t,r,e.keep k,k.rcx,pc,uart_keep u l⟩

theorem digit_select {x0 : XSt} {s : S} (e : Eff i x0 s.x) (hpc : s.pc = 0x101022) (u : Uart s) :
    ∃ t n, Run lsr fixed s t n ∧ n ≤ 2 ∧ t.pc = 0x101026 ∧ Eff i x0 t.x ∧
      t.x.r 1 = s.x.r 1 ∧ Uart t := by
  let s1 := exec lsr (.jb 2) 2 s
  have r1 : Run lsr fixed s s1 1 := .step (by rw [hpc]; decide) (.refl _)
  have x1 : s1.x = s.x := rfl
  have u1 : Uart s1 := uart_keep u rfl
  by_cases cf : s.x.cf = true
  · have pc : s1.pc = 0x101026 := by simp [s1,exec,hpc,cf,jump]
    exact ⟨s1,1,r1,by omega,pc,by rw [x1]; exact e,by rw [x1],u1⟩
  · have pc : s1.pc = 0x101024 := by simp [s1,exec,hpc,cf]
    obtain ⟨t,r,e',c,pt,ut⟩ := sstep (lsr := lsr) (by rw [x1]; exact e) pc
      (show fixed 0x101024 = some (.addAl 39,2) by decide) rfl u1
    exact ⟨t,2,r1.trans r,by omega,pt,e',by rw [c,x1],ut⟩

def digitBound (B : Nat) := putcBound B + 9

/-- One iteration: ROL/MOV/AND/CMP/Jcc/ADD, CALL putc, LOOP. -/
theorem digit_once {B : Nat} (w : Within B lsr) {x0 : XSt} (l0 : Level x0 i 2) {c : Nat} (s : S)
    (hpc : s.pc = 0x101018) (e : Eff i x0 s.x) (rc : s.x.r 1 = c) (lo : 1 ≤ c) (hi : c < 2^64)
    (u : Uart s) :
    ∃ t n, Run lsr fixed s t n ∧ n ≤ digitBound B ∧
      t.pc = (if c = 1 then 0x10102f else 0x101018) ∧ t.x.r 1 = c - 1 ∧ Eff i x0 t.x ∧ Uart t := by
  obtain ⟨s1,r1,e1,c1,p1,u1⟩ := sstep (lsr := lsr) e hpc
    (show fixed 0x101018 = some (.rolRdi 4,4) by decide) rfl u
  obtain ⟨s2,r2,e2,c2,p2,u2⟩ := sstep (lsr := lsr) e1 p1
    (show fixed (0x101018+4) = some (.movEaxEdi,2) by decide) rfl u1
  obtain ⟨s3,r3,e3,c3,p3,u3⟩ := sstep (lsr := lsr) e2 p2
    (show fixed (0x101018+4+2) = some (.andAl 15,2) by decide) rfl u2
  obtain ⟨s4,r4,e4,c4,p4,u4⟩ := sstep (lsr := lsr) e3 p3
    (show fixed (0x101018+4+2+2) = some (.cmpAl 10,2) by decide) rfl u3
  obtain ⟨s5,n5,r5,b5,p5,e5,c5,u5⟩ := digit_select (lsr := lsr) e4 p4 u4
  obtain ⟨s6,r6,e6,c6,p6,u6⟩ := sstep (lsr := lsr) e5 p5
    (show fixed 0x101026 = some (.addAl 48,2) by decide) rfl u5
  obtain ⟨s7,n7,r7,b7,p7,e7,c7,u7⟩ := call_step (lsr := lsr) (k := 2) (by decide) (putc_body w 3)
    (e6.level l0) p6 (show fixed (0x101026+2) = some (.call 4,5) by decide) (by decide) u6
  let s8 := exec lsr (.loop (-23)) 2 s7
  have r8 : Run lsr fixed s7 s8 1 := .step (by rw [p7]; decide) (.refl _)
  have rc7 : s7.x.r 1 = c := by rw [c7 rfl,c6,c5,c4,c3,c2,c1,rc]
  have dec : (c + 2^64 - 1) % 2^64 = c - 1 := by
    rw [show c + 2^64 - 1 = (c-1) + 2^64 by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
  have e8 : Eff i x0 s8.x := (e6.trans e7).trans (eff_set _ _ (by decide) (by decide))
  refine ⟨s8,_,r1.trans (r2.trans (r3.trans (r4.trans (r5.trans (r6.trans (r7.trans r8)))))),
    ?_,?_,?_,e8,uart_keep u7 rfl⟩
  · unfold digitBound; omega
  · have pc8 : s8.pc = if (s7.x.r 1 + 2^64 - 1) % 2^64 = 0 then 0x10102f else jump 0x10102f (-23) := by
      simp only [s8,exec,p7]
    rw [pc8,rc7,dec]
    by_cases h : c = 1
    · simp [h]
    · have h' : c - 1 ≠ 0 := by omega
      simp [h',h,jump]
  · have x8 : s8.x.r 1 = (s7.x.r 1 + 2^64 - 1) % 2^64 := by simp only [s8,exec,set_r,ite_true]
    rw [x8,rc7,dec]


theorem Eff.refl (x : XSt) : Eff i x x := (Keep.refl x).eff

theorem hex_loop {B : Nat} (w : Within B lsr) {x0 : XSt} (l0 : Level x0 i 2) :
    ∀ c, 1 ≤ c → c ≤ 16 → ∀ s : S, s.pc = 0x101018 → s.x.r 1 = c → Eff i x0 s.x → Uart s →
      ∃ t n, Run lsr fixed s t n ∧ n ≤ c * digitBound B ∧ t.pc = 0x10102f ∧ Eff i x0 t.x ∧ Uart t
  | 0, lo, _ => absurd lo (by decide)
  | c+1, _, hi => by
    intro s hpc rc e u
    obtain ⟨t,n,r,b,pc,rt,et,ut⟩ := digit_once w l0 s hpc e rc (by omega) (by omega) u
    by_cases h : c = 0
    · subst h
      exact ⟨t,n,r,by omega,by simpa using pc,et,ut⟩
    · simp only [show c + 1 ≠ 1 by omega,ite_false] at pc
      obtain ⟨v,m,r',b',pv,ev,uv⟩ := hex_loop w l0 c (by omega) (by omega) t pc
        (by rw [rt]; omega) et ut
      refine ⟨v,n+m,r.trans r',?_,pv,ev,uv⟩
      rw [Nat.add_mul,Nat.one_mul]; omega

def hexBound (B : Nat) := 2 + 16 * digitBound B + 1 + putcBound B

/-- hex: sixteen digit putc calls, then the space by fallthrough into putc. -/
theorem hex_body {B : Nat} (w : Within B lsr) : Body lsr 0x101010 2 (hexBound B) false := by
  intro i s l hpc u
  obtain ⟨s1,r1,e1,_,p1,u1⟩ := sstep (lsr := lsr) (Eff.refl s.x) hpc
    (show fixed 0x101010 = some (.movRdiRax,3) by decide) rfl u
  let s2 := exec lsr (.movEcx 16) 5 s1
  have r2 : Run lsr fixed s1 s2 1 := .step (by rw [p1]; decide) (.refl _)
  have e2 : Eff i s.x s2.x := e1.trans (eff_set _ _ (by decide) (by decide))
  have p2 : s2.pc = 0x101018 := by simp [s2,exec,p1]
  have c2 : s2.x.r 1 = 16 := by simp [s2,exec]
  obtain ⟨s3,n3,r3,b3,p3,e3,u3⟩ := hex_loop w l 16 (by decide) (by decide) s2 p2 c2 e2
    (uart_keep u1 rfl)
  obtain ⟨s4,r4,e4,_,p4,u4⟩ := sstep (lsr := lsr) e3 p3
    (show fixed 0x10102f = some (.movAl 32,2) by decide) rfl u3
  obtain ⟨t,n,r,b,pc,br,_,ut⟩ := putc_body w 2 i s4 (e4.level l) p4 u4
  refine ⟨t,_,r1.trans (r2.trans (r3.trans (r4.trans r))),?_,?_,e4.ret br,⟨fun h => absurd h (by decide),ut⟩⟩
  · unfold hexBound; omega
  · rw [pc,e4.sp]; exact e4.rest _ (.inr (Nat.le_refl _))

/-- The final RET of a body at the same level as its entry. -/
theorem ret_step {x0 : XSt} {s : S} {P : Nat} (e : Eff i x0 s.x) (hpc : s.pc = P)
    (hf : fixed P = some (.ret,1)) (u : Uart s) :
    ∃ t, Run lsr fixed s t 1 ∧ t.pc = x0.m.mem (x0.r RSP) ∧ BRet i x0 t.x ∧ Uart t := by
  refine ⟨exec lsr .ret 1 s,.step (by rw [hpc]; exact hf) (.refl _),?_,?_,uart_keep u rfl⟩
  · show s.x.m.mem (s.x.r RSP) = _
    rw [e.sp]; exact e.rest _ (.inr (Nat.le_refl _))
  · have x : (exec lsr .ret 1 s).x = s.x.set RSP (s.x.r RSP + 8) := rfl
    rw [x]
    exact e.ret ⟨by simp,by simp [RSP],rfl,⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,fun _ _ => rfl⟩

def rowBound (B : Nat) := 3 * (hexBound B + 2) + 1 + putcBound B + 1 + 1

/-- Valid trace row: three hex fields, newline putc, RET. -/
theorem row_body {B : Nat} (w : Within B lsr) : Body lsr 0x1003cc 1 (rowBound B) false := by
  intro i s l hpc u
  obtain ⟨s1,r1,e1,_,p1,u1⟩ := sstep (lsr := lsr) (Eff.refl s.x) hpc
    (show fixed 0x1003cc = some (.movRaxMem 3 32,4) by decide) rfl u
  obtain ⟨s2,n2,r2,b2,p2,e2,_,u2⟩ := call_step (lsr := lsr) (k := 1) (by decide) (hex_body w)
    (e1.level l) p1 (show fixed (0x1003cc+4) = some (.call 0xc3b,5) by decide) (by decide) u1
  obtain ⟨s3,r3,e3,_,p3,u3⟩ := sstep (lsr := lsr) (Eff.refl s2.x) p2
    (show fixed (0x1003cc+4+5) = some (.movRaxMem 6 0,3) by decide) rfl u2
  obtain ⟨s4,n4,r4,b4,p4,e4,_,u4⟩ := call_step (lsr := lsr) (k := 1) (by decide) (hex_body w)
    (e3.level (e2.level (e1.level l))) p3
    (show fixed (0x1003cc+4+5+3) = some (.call 0xc33,5) by decide) (by decide) u3
  obtain ⟨s5,r5,e5,_,p5,u5⟩ := sstep (lsr := lsr) (Eff.refl s4.x) p4
    (show fixed (0x1003cc+4+5+3+5) = some (.movRaxMem 6 8,4) by decide) rfl u4
  have l5 : Level s5.x i 1 := e5.level (e4.level (e3.level (e2.level (e1.level l))))
  obtain ⟨s6,n6,r6,b6,p6,e6,_,u6⟩ := call_step (lsr := lsr) (k := 1) (by decide) (hex_body w)
    l5 p5 (show fixed (0x1003cc+4+5+3+5+4) = some (.call 0xc2a,5) by decide) (by decide) u5
  obtain ⟨s7,r7,e7,_,p7,u7⟩ := sstep (lsr := lsr) (Eff.refl s6.x) p6
    (show fixed (0x1003cc+4+5+3+5+4+5) = some (.movAl 10,2) by decide) rfl u6
  obtain ⟨s8,n8,r8,b8,p8,e8,_,u8⟩ := call_step (lsr := lsr) (k := 1) (by decide) (putc_body w 2)
    (e7.level (e6.level l5)) p7
    (show fixed (0x1003cc+4+5+3+5+4+5+2) = some (.call 0xc44,5) by decide) (by decide) u7
  have e : Eff i s.x s8.x :=
    e1.trans (e2.trans (e3.trans (e4.trans (e5.trans (e6.trans (e7.trans e8))))))
  obtain ⟨t,r9,pc,br,ut⟩ := ret_step (lsr := lsr) e p8
    (show fixed (0x1003cc+4+5+3+5+4+5+2+5) = some (.ret,1) by decide) u8
  refine ⟨t,_,r1.trans (r2.trans (r3.trans (r4.trans (r5.trans (r6.trans (r7.trans
    (r8.trans r9))))))),?_,pc,br,⟨fun h => absurd h (by decide),ut⟩⟩
  unfold rowBound; omega


/-! Composition with the vector-129 exit path. -/

/-- Entry to the valid row after the trace CALL. The guard prefix
0x1383..0x13cc is not executed here: it may leave any RSI. -/
def start (x : XSt) (rsi : Nat) : S :=
  ⟨(BootCallSite.call (caller x) outer.ra).set 6 rsi,0x1003cc,0,[]⟩

theorem start_x (x : XSt) (rsi : Nat) :
    (start x rsi).x = (BootCallSite.call (caller x) outer.ra).set 6 rsi := rfl

/-- The trace CALL and the real row run return to 0x100295 at the caller's
level, having changed only the three return words below the save area. -/
theorem trace {b : ByteArray} (cert : Receipt.accept b) {B : Nat} (w : Within B lsr)
    {x : XSt} (h : Incoming x i) (rsi : Nat) :
    ∃ t n, Run lsr (code b) (start x rsi) t n ∧ n ≤ rowBound B ∧ t.pc = outer.ra ∧
      Eff i (caller x) t.x ∧ Uart t := by
  rw [code_eq cert]
  have level : Level (caller x) i 0 := by
    have saved := save_correct h
    unfold caller
    generalize save x = y at saved ⊢
    exact ⟨saved.sp,saved.stackPage⟩
  have p := push level (by decide) outer
  have rg := registers level (by decide) outer.ra
  have e6 : Eff i (BootCallSite.call (caller x) outer.ra) (start x rsi).x := eff_set _ _ (by decide) (by decide)
  obtain ⟨t,n,r,b,pc,br,_,ut⟩ := row_body w i (start x rsi) (e6.level p.next) rfl
    (fun _ h => by simp [start] at h)
  have br' := e6.ret br
  refine ⟨t,n,r,b,?_,⟨?_,?_,?_,?_,?_⟩,ut⟩
  · rw [pc,e6.sp,start_x,set_mem]; exact p.readback
  · rw [br'.sp]; exact p.pop
  · rw [br'.job]; exact rg.1 3 (by decide)
  · rw [br'.df]; exact rg.2
  · exact p.stable.trans br'.stable
  · intro a ha
    have lt : (BootCallSite.call (caller x) outer.ra).r RSP + 8 = (caller x).r RSP := p.pop
    have lo : word i 2 ≤ (BootCallSite.call (caller x) outer.ra).r RSP := by rw [p.sp]; unfold BootSerialAccess.word; omega
    rw [br'.rest a (by omega),p.store,← p.sp,X86.upd,ite_eq_right (by omega)]


private theorem saved (h : Incoming x i) : Low.Stable x (caller x) ∧
    ∀ a, Outside i a → (caller x).m.mem a = x.m.mem a := by
  have sp : (cld x).r RSP = frame i + 120 := h.sp
  have hits (k) (hk : k < regs.length) : Low.Hit (cld x).m ((cld x).r RSP - 8*(k+1)) true := by
    rw [sp]; change k < 15 at hk
    rw [show frame i + 120 - 8*(k+1) = frame i + (120 - 8*(k+1)) by omega]
    exact (operand_hits h).2.2 true _ (by omega)
  have bound : 8*regs.length ≤ (cld x).r RSP := by rw [sp]; change 120 ≤ _; omega
  obtain ⟨_,_,rest,ctx⟩ := Low.pushes regs (cld x) (by decide) bound hits
  rw [sp,show 8*regs.length = 120 from rfl,Nat.add_sub_cancel] at rest
  unfold caller save
  generalize execL (regs.map .push) (cld x) = y at ctx rest ⊢
  refine ⟨⟨ctx.tlb,ctx.cr3,ctx.cpl,ctx.smap,ctx.ac,ctx.pkru⟩,fun a ha => rest a ?_⟩
  unfold Outside BootSerialAccess.word BootInterrupt.frame at *; omega

private theorem before (h : Incoming x i) : AtService i x (caller x) := by
  obtain ⟨st,rest⟩ := saved h
  have a := save_correct h
  unfold caller at *
  generalize save x = y at *
  exact ⟨a.sp,a.active,a.df,st,rest⟩

/-- The real report returns to the service path with `AtService`. -/
theorem reported (h : Incoming x i) (e : Eff i (caller x) y) : AtService i x y := by
  have a := before h
  refine ⟨e.sp.trans a.sp,e.job.trans a.job,e.df.trans a.df,a.stable.trans e.stable,?_⟩
  intro p hp
  apply Eq.trans (e.rest p ?_) (a.rest p hp)
  rw [a.sp]; unfold Outside at hp; omega

private theorem dispatch (h : Incoming x i) (exit : x.m.mem (x.r RSP) = 129)
    (r : AtService i x y) : (classify y).r 2 = 0 ∧ AtService i x (classify y) := by
  have vector : y.m.mem (y.r RSP + 120) = 129 := by
    rw [r.sp,r.rest _ (.inr (Nat.le_refl _)),← h.sp,exit]
  unfold classify charge
  rw [vector]
  exact ⟨rfl,r.sp,r.job,r.df,
    ⟨r.stable.tlb,r.stable.cr3,r.stable.cpl,r.stable.smap,r.stable.ac,r.stable.pkru⟩,r.rest⟩

/-- `Call` depends only on the `Ready` fields shared by any two ready states. -/
theorem ready_transfer {y' : XSt} (r : Ready i x y) (r' : Ready i x y')
    (c : Scrub.Low.Call (tenant i) y) : Scrub.Low.Call (tenant i) y' := by
  have st : Low.Stable y y' :=
    ⟨r'.stable.tlb.trans r.stable.tlb.symm,r'.stable.cr3.trans r.stable.cr3.symm,
     r'.stable.cpl.trans r.stable.cpl.symm,r'.stable.smap.trans r.stable.smap.symm,
     r'.stable.ac.trans r.stable.ac.symm,r'.stable.pkru.trans r.stable.pkru.symm⟩
  exact ⟨by rw [r'.arg,← r.arg]; exact c.arg,r'.count,r'.sp,fun k hk => st.hit (c.data k hk),
    fun a lo hi w => st.hit (c.slots a lo hi w)⟩

open Guest ServiceHandoff ServiceCertificate ServiceExitGate in
/-- From the checked image to form_reset with the serial report executed
from its linked bytes instead of erased. Remaining premises: `Within B lsr`
(UART ready model) and the guard prefix (any RSI). -/
theorem reaches_reset_serial {b uart} (ok : ServiceCapstone.check b = some uart)
    (exit : Exit.check b) (i : Bool) (u : Sys.X86Trap.St) (cs : u.cs = 0x23) (gf : Nat → Nat)
    {B : Nat} (w : Within B lsr) (rsi : Nat) :
    ∃ y z n irq t m, Shim.Run (Shim.region b) 0x200002 (BootExitContext.user b i) 0x200050 y 12 ∧
      XSteps Invoke.program 0 y Low.Wrapper.exitPC z n ∧
      n + 1 ≤ 95 * (job b (jobId i)).code.length + 76 ∧
      BootIDT.invoke b 129 true (supervisor (BootExitSetup.warm b i) (Exit.publish (exec1 .ret z))) i
        (BootTSS.setStack (BootTSS.planned b i) u) gf = some irq ∧
      Incoming irq i ∧ irq.m.mem (irq.r RSP) = 129 ∧
      Receipt.route (BootTraceSample.sample irq outer.ra) Receipt.branches = .valid ∧
      Run lsr (code b) (start irq rsi) t m ∧ m ≤ rowBound B ∧ t.pc = outer.ra ∧ Uart t ∧
      Eff i (caller irq) t.x ∧
      Ready i irq (setup (classify t.x)) ∧ Scrub.Low.Call (tenant i) (setup (classify t.x)) := by
  obtain ⟨y,z,n,irq,stage,path,bound,run,incoming,vec,route,ready,call⟩ :=
    BootExitSetup.reaches_reset_warm ok exit i u cs gf
  have receipt := (ServiceCertificate.gate
    (ServicePolicy.admission_iff.mp (ServiceCapstone.accepted ok).1).1).2
  obtain ⟨t,m,r,bm,pc,e,ut⟩ := trace (lsr := lsr) receipt w incoming rsi
  have at' := (dispatch incoming vec (reported incoming e)).2
  have ready' := (footprint incoming at').2.2.2.2.2
  exact ⟨y,z,n,irq,t,m,stage,path,bound,run,incoming,vec,route,r,bm,pc,ut,e,ready',
    ready_transfer ready ready' call⟩


open Guest ServiceHandoff ServiceCertificate ServiceExitGate in
/-- Nonvacuity: with an always-ready UART every premise is discharged by the
checked image, and the report takes at most 918 instructions. -/
theorem reaches_reset_ready {b uart} (ok : ServiceCapstone.check b = some uart)
    (exit : Exit.check b) (i : Bool) (u : Sys.X86Trap.St) (cs : u.cs = 0x23) (gf : Nat → Nat) :
    ∃ irq t m, Incoming irq i ∧
      Run (fun _ => 0x20) (code b) (start irq 0) t m ∧ m ≤ 918 ∧ t.pc = outer.ra ∧ Uart t ∧
      Ready i irq (setup (classify t.x)) ∧ Scrub.Low.Call (tenant i) (setup (classify t.x)) := by
  obtain ⟨_,_,_,irq,t,m,_,_,_,_,inc,_,_,r,bm,pc,ut,_,rd,c⟩ :=
    reaches_reset_serial ok exit i u cs gf within_ready 0
  exact ⟨irq,t,m,inc,r,by simpa [rowBound,hexBound,digitBound,putcBound] using bm,pc,ut,rd,c⟩

end FormLang.Architecture.BootSerialReturn
