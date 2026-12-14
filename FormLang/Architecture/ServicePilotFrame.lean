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
