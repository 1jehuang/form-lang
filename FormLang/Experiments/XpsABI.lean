import FormLang.Experiments.XpsStack

/-!
The four one-CALL fragments in scripts/xps/{Probe,Map}.form. Decode the
linked bytes (including the two rel32s), not the assembler source. Project
integer registers, DF, aligned stack words and control flow. As for XSt,
assume successful instruction fetch, disjoint code and stack, uninterrupted
execution and valid caller pointers. For the adapter instructions themselves
assume accessible identity-backed stack slots. This projection does not
model arithmetic flags, caches, SIMD state or the bodies of firmware calls.
-/
namespace FormLang.Experiments.XpsABI
open Backend.X64

inductive Op where
  | push (r : Nat) | pop (r : Nat) | mov (dst src : Nat)
  | subSP (n : Nat) | addSP (n : Nat)
  | leaSI (dst disp : Nat) | storeAX (disp : Nat)
  | shlDX (n : Nat) | orAXDX

inductive Target where
  | direct (rva : Nat) | indirect (r : Nat)

structure Block where
  pre : List Op
  target : Target
  link : Nat
  post : List Op

-- Only positive, nonwrapping offsets. Reuse the backend's ModRM, REX,
-- MOV, PUSH, POP and RET decoding. Refuse any unrecognized instruction.
private def ordinary (bs : List Nat) : Option (Op × Nat) :=
  match bs with
  | 0x48 :: 0x83 :: 0xec :: n :: _ => if n < 128 then some (.subSP n, 4) else none
  | 0x48 :: 0x83 :: 0xc4 :: n :: _ => if n < 128 then some (.addSP n, 4) else none
  | 0x4c :: 0x8d :: 0x46 :: d :: _ => if d < 128 then some (.leaSI 8 d, 4) else none
  | 0x4c :: 0x8d :: 0x4e :: d :: _ => if d < 128 then some (.leaSI 9 d, 4) else none
  | 0x48 :: 0x8d :: 0x46 :: d :: _ => if d < 128 then some (.leaSI 0 d, 4) else none
  | 0x48 :: 0x89 :: 0x44 :: 0x24 :: d :: _ => if d < 128 then some (.storeAX d, 5) else none
  | 0x48 :: 0xc1 :: 0xe2 :: n :: _ => if n < 64 then some (.shlDX n, 4) else none
  | 0x48 :: 0x09 :: 0xd0 :: _ => some (.orAXDX, 3)
  | _ => match dec bs with
    | some (.push r, k) => some (.push r, k)
    | some (.pop r, k) => if r ≠ RSP then some (.pop r, k) else none
    | some (.movR a b, k) => some (.mov a b, k)
    | _ => none

private def part : Nat → Nat → List Nat → Option (List Op × Option Target × Nat × List Nat)
  | 0, _, _ => none
  | fuel+1, pc, bs => do
    match bs with
    | 0xe8 :: a :: b :: 0 :: 0 :: tail =>
      return ([], some (.direct (pc+5+a+256*b)), pc+5, tail)
    | 0xff :: 0xd7 :: tail => return ([], some (.indirect 7), pc+2, tail)
    | _ =>
      if let some (.ret, k) := dec bs then return ([], none, pc+k, bs.drop k)
      let (op, n) ← ordinary bs
      let (ops, dst, ip, tail) ← part fuel (pc+n) (bs.drop n)
      return (op :: ops, dst, ip, tail)

/-- A single CALL, then the return sequence, with no trailing bytes. -/
def decode (rva : Nat) (bs : List UInt8) : Option Block := do
  let (pre, some dst, link, tail) ← part bs.length rva (bs.map UInt8.toNat) | none
  let (post, none, _, []) ← part tail.length link tail | none
  return ⟨pre, dst, link, post⟩

structure Adapter where
  rva : Nat
  bytes : List UInt8
  code : Block
  checked : decode rva bytes = some code

def entry : Adapter := ⟨0x1000,
  [0x57,0x56, 0x48,0x83,0xec,8, 0x48,0x89,0xd7, 0xe8,0x43,5,0,0,
   0x48,0x83,0xc4,8, 0x5e,0x5f,0xc3],
  ⟨[.push 7, .push 6, .subSP 8, .mov 7 2], .direct 0x1551, 0x100e,
   [.addSP 8, .pop 6, .pop 7]⟩, rfl⟩

def readMap : Adapter := ⟨0x1015,
  [0x48,0x83,0xec,40, 0x48,0x89,0xf1, 0x4c,0x8d,0x46,8, 0x4c,0x8d,0x4e,16,
   0x48,0x8d,0x46,24, 0x48,0x89,0x44,0x24,32, 0xff,0xd7, 0x48,0x83,0xc4,40,0xc3],
  ⟨[.subSP 40, .mov 1 6, .leaSI 8 8, .leaSI 9 16, .leaSI 0 24, .storeAX 32],
   .indirect 7, 0x102f, [.addSP 40]⟩, rfl⟩

def showText : Adapter := ⟨0x1034,
  [0x48,0x83,0xec,40, 0x48,0x89,0xf1, 0xff,0xd7, 0x48,0x83,0xc4,40,0xc3],
  ⟨[.subSP 40, .mov 1 6], .indirect 7, 0x103d, [.addSP 40]⟩, rfl⟩

def clip : Adapter := ⟨0x174c,
  [0x48,0x83,0xec,8, 0xe8,0x2b,4,0,0, 0x48,0x83,0xc4,8, 0x48,0xc1,0xe2,32,
   0x48,0x09,0xd0,0xc3],
  ⟨[.subSP 8], .direct 0x1b80, 0x1755, [.addSP 8, .shlDX 32, .orAXDX]⟩, rfl⟩

structure Point where
  ip : Nat
  cpu : XSt

def write (t : XSt) (p v : Nat) : XSt :=
  {t with m := {t.m with mem := X86.upd t.m.mem p v}}

def push (t : XSt) (v : Nat) :=
  write (t.set RSP (t.r RSP - 8)) (t.r RSP - 8) v

def step (t : XSt) : Op → XSt
  | .push r => push t (t.r r)
  | .pop r => (t.set r (t.m.mem (t.r RSP))).set RSP (t.r RSP + 8)
  | .mov d s => t.set d (t.r s)
  | .subSP n => t.set RSP (t.r RSP - n)
  | .addSP n => t.set RSP (t.r RSP + n)
  | .leaSI d n => t.set d (t.r 6 + n)
  | .storeAX n => write t (t.r RSP + n) (t.r 0)
  | .shlDX n => t.set 2 ((t.r 2 <<< n) % W)
  | .orAXDX => t.set 0 (t.r 0 ||| t.r 2)

def issue (a : Adapter) (base : Nat) (t : XSt) : Point :=
  let x := a.code.pre.foldl step t
  let dst := match a.code.target with
    | .direct rva => base + rva
    | .indirect r => x.r r
  ⟨dst, push x (base + a.code.link)⟩

def ret (t : XSt) : Point := ⟨t.m.mem (t.r RSP), exec1 .ret t⟩

def finish (a : Adapter) (t : XSt) := ret (a.code.post.foldl step t)

def msSaved := 6 :: 7 :: saved

structure Returned (t : XSt) (preserve : List Nat) (z : Point) : Prop where
  pc : z.ip = t.m.mem (t.r RSP)
  sp : z.cpu.r RSP = t.r RSP + 8
  regs : ∀ q ∈ preserve, z.cpu.r q = t.r q
  direction : z.cpu.df = false

structure Ready (base depth : Nat) (t : XSt) : Prop where
  image : base + 0x15000 < W
  room : depth ≤ t.r RSP
  fit : t.r RSP + 8 < W
  aligned : t.r RSP % 16 = 8
  direction : t.df = false

/-- State at the nested callee's first instruction. The hole above the
return address is for the callee, not space owned by the outer caller. -/
structure Called (t u : XSt) (depth link : Nat) : Prop where
  sp : u.r RSP = t.r RSP - depth
  aligned : u.r RSP % 16 = 8
  ra : u.m.mem (u.r RSP) = link
  regs : ∀ q ∈ saved, u.r q = t.r q
  frame : ∀ p, p < t.r RSP - depth ∨ t.r RSP ≤ p → u.m.mem p = t.m.mem p
  direction : u.df = false

private theorem preserved {q : Nat} (hq : q ∈ saved) :
    q ≠ 0 ∧ q ≠ 1 ∧ q ≠ 2 ∧ q ≠ 4 ∧ q ≠ 6 ∧ q ≠ 7 ∧ q ≠ 8 ∧ q ≠ 9 := by
  simp [saved] at hq
  omega

/-- EFI passes ImageHandle in RCX and SystemTable in RDX. Only the latter
is forwarded to inspect. RDI and RSI are saved *before* changing RDI. -/
theorem enter {t : XSt} {b : Nat} (h : Ready b 32 t) :
    let c := issue entry b t
    c.ip = b + 0x1551 ∧ Called t c.cpu 32 (b+0x100e) ∧ c.cpu.r 7 = t.r 2 ∧
    c.cpu.m.mem (t.r RSP - 8) = t.r 7 ∧ c.cpu.m.mem (t.r RSP - 16) = t.r 6 := by
  let c := (issue entry b t).cpu
  have room := h.room
  have sp : c.r RSP = t.r RSP - 32 := by
    change t.r RSP - 8 - 8 - 8 - 8 = _; omega
  have mem (p : Nat) : c.m.mem p =
      if p = t.r RSP - 32 then b + 0x100e else
      if p = t.r RSP - 16 then t.r 6 else
      if p = t.r RSP - 8 then t.r 7 else t.m.mem p := by
    rw [show t.r RSP - 32 = t.r RSP - 8 - 8 - 8 - 8 by omega,
        show t.r RSP - 16 = t.r RSP - 8 - 8 by omega]
    rfl
  refine ⟨rfl, ⟨sp, ?_, ?_, ?_, ?_, h.direction⟩, rfl, ?_, ?_⟩
  · rw [sp]; have := h.aligned; omega
  · rw [sp, mem, ite_eq_left rfl]
  · intro q hq
    obtain ⟨_, _, _, n4, _, n7, _⟩ := preserved hq
    simp [issue, entry, step, push, write, XSt.set, XSt.r, RSP, X86.upd, n4, n7]
  · intro p hp
    rw [mem, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  · rw [mem, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]
  · rw [mem, ite_eq_right (by omega), ite_eq_left rfl]

/-- Given a SysV return from inspect which leaves its caller's frame
intact, pop both extra Microsoft nonvolatiles and return its EFI_STATUS. -/
theorem entryReturn {t : XSt} {b : Nat} (h : Ready b 32 t) {z : Point}
    (ok : Returned (issue entry b t).cpu saved z)
    (keep : ∀ p, (issue entry b t).cpu.r RSP + 8 ≤ p → p ≤ t.r RSP →
      z.cpu.m.mem p = (issue entry b t).cpu.m.mem p) :
    z.ip = b + entry.code.link ∧ Returned t msSaved (finish entry z.cpu) ∧
      (finish entry z.cpu).cpu.r 0 = z.cpu.r 0 := by
  obtain ⟨_, c, _, di, si⟩ := enter h
  have room := h.room
  have sp := ok.sp.trans (congrArg (· + 8) c.sp)
  have ra := (keep (t.r RSP) (by rw [c.sp]; omega) (by omega)).trans
    (c.frame _ (.inr (Nat.le_refl _)))
  have r6 := (keep _ (by rw [c.sp]; show _ ≤ t.r RSP - 16; omega) (by omega)).trans si
  have r7 := (keep _ (by rw [c.sp]; show _ ≤ t.r RSP - 8; omega) (by omega)).trans di
  have a : z.cpu.m.reg 4 + 8 = t.r RSP - 16 := by change z.cpu.r RSP + 8 = _; omega
  have d : t.r RSP - 16 + 8 = t.r RSP - 8 := by omega
  have e : t.r RSP - 8 + 8 = t.r RSP := by omega
  refine ⟨ok.pc.trans c.ra, ⟨?_, ?_, ?_, ok.direction⟩, rfl⟩
  · change z.cpu.m.mem (z.cpu.m.reg 4 + 8 + 8 + 8) = _
    rw [a, d, e, ra]
  · change z.cpu.m.reg 4 + 8 + 8 + 8 + 8 = _
    rw [a, d, e]
  · intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · change z.cpu.m.mem (z.cpu.m.reg 4 + 8) = _; rw [a, r6]
    rcases List.mem_cons.mp hq with rfl | hq
    · change z.cpu.m.mem (z.cpu.m.reg 4 + 8 + 8) = _; rw [a, d, r7]
    obtain ⟨_, _, _, n4, n6, n7, _⟩ := preserved hq
    have eq := (ok.regs q hq).trans (c.regs q hq)
    simpa [finish, entry, ret, step, exec1, RSP, n4, n6, n7] using eq

/-- The return address occupies the first 8 bytes. Four 8-byte home
slots lie before the fifth argument (or unused padding) at +40. -/
def Shadow (t u : XSt) : Prop :=
  u.r RSP + 48 = t.r RSP ∧ (u.r RSP + 8) % 16 = 0 ∧
  ∀ i, i < 4 → u.r RSP + 8 ≤ u.r RSP + 8 + 8*i ∧
    u.r RSP + 8 + 8*i + 8 ≤ u.r RSP + 40

private theorem shadow {b t u ra} (h : Ready b 48 t) (c : Called t u 48 ra) : Shadow t u := by
  have := h.room
  have := c.aligned
  have := c.sp
  unfold Shadow
  exact ⟨by omega, by omega, fun _ _ => by omega⟩

/-- The nested GetMemoryMap receives &bytes, buffer, &key, &stride,
&version. In particular argument 5 is not in the 32-byte home space. -/
theorem readCall {t : XSt} {b : Nat} (h : Ready b 48 t) (reply : t.r 6 + 32 < W) :
    let c := issue readMap b t
    c.ip = t.r 7 ∧ Called t c.cpu 48 (b+0x102f) ∧ Shadow t c.cpu ∧
    c.cpu.r 1 = t.r 6 ∧ c.cpu.r 2 = t.r 2 ∧ c.cpu.r 8 = t.r 6 + 8 ∧
    c.cpu.r 9 = t.r 6 + 16 ∧ c.cpu.m.mem (c.cpu.r RSP + 40) = t.r 6 + 24 ∧
    c.cpu.m.mem (c.cpu.r RSP + 40) < W := by
  let c := issue readMap b t
  have room := h.room
  have sp : c.cpu.r RSP = t.r RSP - 48 := by change t.r RSP - 40 - 8 = _; omega
  have mem (p : Nat) : c.cpu.m.mem p =
      if p = t.r RSP - 48 then b + 0x102f else
      if p = t.r RSP - 8 then t.r 6 + 24 else t.m.mem p := by
    rw [show t.r RSP - 48 = t.r RSP - 40 - 8 by omega,
        show t.r RSP - 8 = t.r RSP - 40 + 32 by omega]
    rfl
  have call : Called t c.cpu 48 (b+0x102f) := by
    refine ⟨sp, ?_, ?_, ?_, ?_, h.direction⟩
    · rw [sp]; have := h.aligned; omega
    · rw [sp, mem, ite_eq_left rfl]
    · intro q hq
      obtain ⟨n0, n1, _, n4, _, _, n8, n9⟩ := preserved hq
      simp [c, issue, readMap, step, push, write, XSt.set, XSt.r, RSP, X86.upd, n0, n1, n4, n8, n9]
    · intro p hp; rw [mem, ite_eq_right (by omega), ite_eq_right (by omega)]
  have fifth : c.cpu.m.mem (c.cpu.r RSP + 40) = t.r 6 + 24 := by
    rw [sp, mem, ite_eq_right (by omega), ite_eq_left (by omega)]
  exact ⟨rfl, call, shadow h call, rfl, rfl, rfl, rfl, fifth, fifth ▸ (by omega)⟩

/-- OutputString takes the protocol in RCX and the message in RDX. -/
theorem showCall {t : XSt} {b : Nat} (h : Ready b 48 t) :
    let c := issue showText b t
    c.ip = t.r 7 ∧ Called t c.cpu 48 (b+0x103d) ∧ Shadow t c.cpu ∧
    c.cpu.r 1 = t.r 6 ∧ c.cpu.r 2 = t.r 2 := by
  let c := issue showText b t
  have sp : c.cpu.r RSP = t.r RSP - 48 := by change t.r RSP - 40 - 8 = _; omega
  have mem (p : Nat) : c.cpu.m.mem p =
      if p = t.r RSP - 48 then b + 0x103d else t.m.mem p := by
    rw [show t.r RSP - 48 = t.r RSP - 40 - 8 by omega]; rfl
  have call : Called t c.cpu 48 (b+0x103d) := by
    have room := h.room
    refine ⟨sp, ?_, ?_, ?_, ?_, h.direction⟩
    · rw [sp]; have := h.aligned; omega
    · rw [sp, mem, ite_eq_left rfl]
    · intro q hq
      obtain ⟨_, n1, _, n4, _⟩ := preserved hq
      simp [c, issue, showText, step, push, write, XSt.set, XSt.r, RSP, X86.upd, n1, n4]
    · intro p hp; rw [mem, ite_eq_right (by omega)]
  exact ⟨rfl, call, shadow h call, rfl, rfl⟩

/-- Neither adapter needs a home slot or the fifth argument to survive.
A conforming service may overwrite all of them. Only the original return
slot must be intact, and volatile registers (including status) are free. -/
theorem serviceReturn {a : Adapter} {t : XSt} {b : Nat} {z : Point}
    (kind : a = readMap ∨ a = showText) (h : Ready b 48 t)
    (reply : a = readMap → t.r 6 + 32 < W)
    (ok : Returned (issue a b t).cpu msSaved z)
    (keep : z.cpu.m.mem (t.r RSP) = (issue a b t).cpu.m.mem (t.r RSP)) :
    z.ip = b + a.code.link ∧ Returned t saved (finish a z.cpu) ∧
      (finish a z.cpu).cpu.r 0 = z.cpu.r 0 := by
  have call : Called t (issue a b t).cpu 48 (b + a.code.link) := by
    rcases kind with rfl | rfl
    · exact (readCall h (reply rfl)).2.1
    · exact (showCall h).2.1
  have post : a.code.post = [.addSP 40] := by rcases kind with rfl | rfl <;> rfl
  have sp : z.cpu.r RSP + 40 = t.r RSP := by rw [ok.sp, call.sp]; have := h.room; omega
  have ra := keep.trans (call.frame _ (.inr (Nat.le_refl _)))
  rw [finish, post]
  refine ⟨ok.pc.trans call.ra, ⟨?_, ?_, ?_, ok.direction⟩, rfl⟩
  · change z.cpu.m.mem (z.cpu.r RSP + 40) = _; rw [sp, ra]
  · change z.cpu.r RSP + 40 + 8 = _; rw [sp]
  · intro q hq
    have n4 : q ≠ RSP := (preserved hq).2.2.2.1
    have member : q ∈ msSaved := .tail _ (.tail _ hq)
    simpa [ret, step, exec1, n4] using (ok.regs q member).trans (call.regs q hq)

end FormLang.Experiments.XpsABI
