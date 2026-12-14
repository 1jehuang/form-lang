import FormLang.Architecture.BootRestore
import FormLang.Backend.X64GuestShim

/-! Offline `scripts/proof-witness/native/fixture.inc`, at the paired job-A
addresses. Model the effect of successful forward, non-wrapping, disjoint
REP MOVSQ and REP STOSQ as bulk word writes, then the explicit stores. Assume
stable memory, a supervisor-selected vector, and the same physical placement
as BootRestore.view. No decoding of enter_guest, loader/linker proof, CR3/TSS
switch, segment validation, execution of user code or actual trap delivery.
The accepted image below is a *reference* for the restore bytes only, not an
admission claim about the pilot. -/
namespace FormLang.Architecture.ServicePilotFrame
open Backend.X64 BootInterrupt BootRestore
open Sys.X86Trap (St cpl canonical)

structure Request where
  tag : Nat
  source : Nat -- caller word pointer
  count : Nat -- RDX, also RCX after the equality check
  vector : Nat
  fault : Nat
  timer : Nat

def entry (q : Request) :=
  if q.vector = 32 then q.timer else if q.vector = 6 then q.fault else 0x200000

/-- A word-indexed range written into byte-addressed physical memory. -/
private def put (m : Nat → Nat) (base n : Nat) (src : Nat → Nat) (a : Nat) :=
  if base ≤ a ∧ (a-base) % 8 = 0 ∧ (a-base)/8 < n then src ((a-base)/8) else m a

/-- Physical device address supplied by the checked layout. C passes the
word pointer of the arena following the retained image and alignment gap. -/
structure DeviceAt (base : Nat) : Prop where
  lower : 0x11b020 ≤ base
  upper : base + 2656 ≤ 0x11c600
  aligned : base % 8 = 0

def arena (base : Nat) := (base + 608) / 8

theorem DeviceAt.bounds {base : Nat} (h : DeviceAt base) (j : Nat) (hj : j < 256) :
    8 * arena base + 8*j = base + 608 + 8*j ∧
    0x11b020 ≤ 8 * arena base + 8*j ∧ 8 * arena base + 8*j + 8 ≤ base + 2656 ∧
    8 * arena base + 8*j + 8 ≤ 0x11c600 ∧ 0x107000 + 8*j + 8 ≤ 0x107800 := by
  obtain ⟨_,_,_⟩ := h
  unfold arena; omega

/-- One word per iteration, reading the memory left by prior iterations.
As in build, this assumes successful identity-mapped word operations. -/
def forward (m : Nat → Nat) (src : Nat) : Nat → Nat → Nat
  | 0 => m
  | n+1 => let prior := forward m src n
           X86.upd prior (0x107000 + 8*n) (prior (8*src + 8*n))

private theorem forward_eq (m : Nat → Nat) (src n : Nat) (small : n ≤ 256)
    (apart : ∀ j, j < n → 0x107800 ≤ 8*src + 8*j) :
    forward m src n = put m 0x107000 n (fun j => m (8*src + 8*j)) := by
  induction n with
  | zero => funext a; simp [forward,put]
  | succ n ih =>
    have before := ih (by omega) (fun j hj => apart j (by omega))
    have source := apart n (by omega)
    have read : forward m src n (8*src + 8*n) = m (8*src + 8*n) := by
      rw [before]; exact ite_eq_right (by omega)
    funext a
    rw [forward]; simp only [read,X86.upd,before,put]
    by_cases atEnd : a = 0x107000 + 8*n
    · subst a; simp
    · rw [ite_eq_right atEnd]
      congr 1
      apply propext; omega

private def start := BootPair.token false + 16384 - 22*8

def build (x : XSt) (q : Request) : XSt :=
  let payload := put x.m.mem (Placement.dataPA .a) q.count fun j => x.m.mem (8*q.source + 8*j)
  let m := put payload start 22 fun _ => 0
  let m := X86.upd m (start+72) q.tag
  let m := X86.upd m (start+80) (0x201000/8)
  let m := X86.upd m (start+88) q.count
  let m := X86.upd m (start+96) q.count
  let m := X86.upd m (start+136) (entry q)
  let m := X86.upd m (start+144) 0x23
  let m := X86.upd m (start+152) 0x202
  let m := X86.upd m (start+160) 0x205000
  let m := X86.upd m (start+168) 0x1b
  {x with m := {x.m with mem := m}}

/-- Every aligned arena word, including the untouched suffix and user
stack, agrees with a sequential copy even after all saved-frame stores. -/
theorem staged (x : XSt) (q : Request) (small : q.count ≤ 256)
    (origin : q.count = 0 ∨ ∃ base, DeviceAt base ∧ q.source = arena base)
    (a : Nat) (lo : 0x107000 ≤ a) (hi : a < 0x109000) :
    (build x q).m.mem a = forward x.m.mem q.source q.count a ∧
    (0x107000 + 8*q.count ≤ a → (build x q).m.mem a = x.m.mem a) := by
  have apart : ∀ j, j < q.count → 0x107800 ≤ 8*q.source + 8*j := by
    intro j hj
    rcases origin with z | ⟨base,h,e⟩
    · omega
    · rw [e]; have := (h.bounds j (by omega)).2.1; omega
  have sep : 0x109000 ≤ start := by decide
  have ne (n : Nat) : a ≠ start+n := by omega
  have untouched (m : Nat → Nat) : put m start 22 (fun _ => 0) a = m a :=
    ite_eq_right (by omega)
  rw [forward_eq _ _ _ small apart]
  simp only [build,X86.upd,ne,ite_false,untouched,show Placement.dataPA .a = 0x107000 by decide]
  refine ⟨by first | trivial | rfl,fun h => ?_⟩
  exact ite_eq_right (by omega)

theorem controller (x : XSt) (q : Request) (small : q.count ≤ 256)
    (a : Nat) (lo : 0x117000 ≤ a) : (build x q).m.mem a = x.m.mem a := by
  have sp : start = 0x10cf50 := rfl
  have dst : Placement.dataPA .a = 0x107000 := by decide
  have ne (n : Nat) (hn : n ≤ 168) : a ≠ start+n := by omega
  simp only [build,X86.upd,ne 168 (by decide),ne 160 (by decide),ne 152 (by decide),
    ne 144 (by decide),ne 136 (by decide),ne 96 (by decide),ne 88 (by decide),
    ne 80 (by decide),ne 72 (by decide),ite_false,put]
  split <;> first | omega | split <;> first | omega | rfl

def word (q : Request) (k : Nat) :=
  if k = 21 then 0x1b else if k = 20 then 0x205000 else if k = 19 then 0x202 else
  if k = 18 then 0x23 else if k = 17 then entry q else if k = 12 then q.count else
  if k = 11 then q.count else if k = 10 then Placement.dataVA .a / 8 else
  if k = 9 then q.tag else 0

/-- All 22 slots, including the two skipped by ADD RSP, are fresh. -/
theorem slots (x : XSt) (q : Request) (k : Nat) (hk : k < 22) :
    (build x q).m.mem (frame false + 8*k) = word q k := by
  have addr : frame false = start := by decide
  have off (n : Nat) : start + 8*k = start + n ↔ 8*k = n := Nat.add_left_cancel_iff
  have atSlot (n : Nat) : 8*k = 8*n ↔ k = n := by omega
  have zero (m : Nat → Nat) : put m start 22 (fun _ => 0) (start + 8*k) = 0 := by
    simp [put, hk]
  simp only [build, addr, X86.upd, off,
    atSlot 21, atSlot 20, atSlot 19, atSlot 18, atSlot 17, atSlot 12, atSlot 11, atSlot 10,
    atSlot 9, zero, word, show Placement.dataVA .a = 0x201000 by decide]

private theorem payload (x : XSt) (q : Request) (small : q.count ≤ 256) (j) (hj : j < q.count) :
    (build x q).m.mem (Placement.dataPA .a + 8*j) = x.m.mem (8*q.source + 8*j) := by
  let a := Placement.dataPA .a + 8*j
  have low : Placement.dataPA .a + 8*256 < start := by decide
  have ne (n : Nat) : a ≠ start+n := by unfold a; omega
  have clear (m : Nat → Nat) : put m start 22 (fun _ => 0) a = m a :=
    ite_eq_right (by unfold a; omega)
  change (build x q).m.mem a = _
  simp only [build, X86.upd, ne, ite_false, clear]
  simp [put, a, hj]

/-- SysV live-ins at `user_entry`, before CALL changes RSP. -/
def arg (q : Request) (r : Nat) :=
  if r = 1 then q.count else if r = 2 then q.count else
  if r = 6 then Placement.dataVA .a / 8 else if r = 7 then q.tag else 0

private theorem order : ∀ j : Fin 15,
    (14-j.val = 12 ↔ regs.getD j.val 0 = 1) ∧ (14-j.val = 11 ↔ regs.getD j.val 0 = 2) ∧
    (14-j.val = 10 ↔ regs.getD j.val 0 = 6) ∧ (14-j.val = 9 ↔ regs.getD j.val 0 = 7) := by
  decide +kernel

structure Initial (q : Request) (u : St) : Prop where
  gpr : ∀ r ∈ regs, u.gpr r = arg q r
  ip : u.rip = entry q
  cs : u.cs = 0x23
  flags : u.rflags = 0x202
  stack : 8*u.rsp = 0x205000
  ss : u.ss = 0x1b
  user : cpl u = 3

/-- Execute a byte-identical restore slice from the constructed frame, with
no initial register or saved-memory assumptions. Only probe target addresses
need external bounds. -/
theorem restore {ref b : ByteArray} (cert : PairedImage.accept ref = true)
    (site : b.extract 0x135c 0x1383 = PairedImage.restoreBytes)
    (x : XSt) (q : Request) (scratch : St) (ip : canonical (entry q)) :
    ∃ u, BootRestore.execute b (view (build x q) false scratch) = some u ∧ Initial q u := by
  let v := view (build x q) false scratch
  have read (k) (hk : k < 22) : v.mem (v.rsp+k) =
      if k = 20 then word q k / 8 else word q k := by
    have aligned : 8*(frame false / 8) = frame false := by decide
    simp only [v,view,Nat.add_left_cancel_iff,Nat.mul_add,aligned,slots x q k hk]
  have saved (j) (hj : j < regs.length) : v.mem (v.rsp+regs.length-1-j) =
      arg q (regs.getD j 0) := by
    have len : regs.length = 15 := rfl
    rw [show v.rsp+regs.length-1-j = v.rsp+(14-j) by omega, read _ (by omega)]
    obtain ⟨a,b,c,d⟩ := order ⟨j,hj⟩
    simp only [word, arg, show 14-j ≠ 21 by omega, show 14-j ≠ 20 by omega,
      show 14-j ≠ 19 by omega, show 14-j ≠ 18 by omega, show 14-j ≠ 17 by omega,
      ite_false, a,b,c,d]
  have pc : v.mem (v.rsp+17) = entry q := read 17 (by decide)
  obtain ⟨u,path,g,p,c,f,s,t,priv,_⟩ := BootRestore.returns cert v
    (by change Sys.X86Trap.KCS % 4 = 0; decide) (arg q) saved
    (by rw [pc]; exact ip) (read 18 (by decide))
  have same : BootRestore.execute b v = BootRestore.execute ref v := by
    unfold BootRestore.execute
    rw [site,PairedImage.restore_site cert]
  refine ⟨u,same.trans path,g,p.trans pc,c,f.trans (read 19 (by decide)),?_,t.trans (read 21 (by decide)),priv⟩
  rw [s,read 20 (by decide)]
  simp [word]

/-- Project to byte-addressed guest execution with the same RAM. RSI is a
word address in the user view, not the supervisor pointer or a byte address. -/
theorem Initial.project {q u} (h : Initial q u) (x : XSt) (small : q.count ≤ 256) :
    let y := Guest.Shim.resume (build x q) u
    y.r 7 = q.tag ∧ 8*y.r 6 = Placement.dataVA .a ∧ y.r 2 = q.count ∧ y.r 1 = q.count ∧
    y.r RSP = 0x205000 ∧ y.df = false ∧
    ∀ j, j < y.r 2 → y.m.mem (Placement.dataPA .a + 8*j) = x.m.mem (8*q.source + 8*j) := by
  have rdi := h.gpr 7 (by decide)
  have rsi := h.gpr 6 (by decide)
  have rdx := h.gpr 2 (by decide)
  have rcx := h.gpr 1 (by decide)
  simp [Guest.Shim.resume,XSt.r,RSP,rdi,rsi,rdx,rcx,h.stack,h.flags,arg,
    show Placement.dataVA .a = 0x201000 by decide]
  exact payload x q small

/-- If sampled immediately, the existing normalized trap projection records
the original byte stack and all restored registers. No gate is asserted to fire. -/
theorem Initial.trap {q u} (h : Initial q u) (g : BootGate.Gate) (gf : Nat → Nat) :
    let t := BootGate.trap g u gf
    t.ip = entry q ∧ t.flags = 0x202 ∧ t.sp = 0x205000 ∧ t.ss = 0x1b ∧
    ∀ r ∈ regs, t.regs r = arg q r :=
  ⟨h.ip,h.flags,h.stack,h.ss,h.gpr⟩

end FormLang.Architecture.ServicePilotFrame
