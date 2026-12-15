import FormLang.Architecture.ServicePlatformStepWindow
import FormLang.Architecture.ServicePlatformWrapDecode

/-! One byte-PC semantics for the paired startup wrapper and its lowered
procedures. Each step reads 15 bytes of the current XSt projection. Only the
consumed bytes need to be linked. Absolute data operands use the ABI's flat
word projection. CALL, lowered accesses and RET reuse the existing machine
model. No physical fetch, fault delivery, or asynchronous steps are modeled. -/
namespace FormLang.Architecture.ServicePlatformStep
open Backend.X64 BootByteWalk ServicePlatformInitABI ServicePlatformInitPrefix
open ServicePlatformWrapDecode (Op)

/-- Absolute, aligned caller stores in the flat data view. -/
def put (x : XSt) (a v : Nat) : XSt := {x with m := {x.m with mem := X86.upd x.m.mem a v}}

def popPC (x : XSt) := (Guest.RetAccess.destination x).map fun ret => (ret, back x)

/-- Execute a decoded caller instruction. The first argument is the
fall-through address, including for relative branches and CALL. -/
def wrap (pc : Nat) (x : XSt) : Op → Option (Nat × XSt)
  | .subSP =>
    let v := wr ((x.r RSP : Int) - 8)
    some (pc, (flags x (decide (x.r RSP < 8)) (decide (v = 0))).set RSP v)
  | .addSP =>
    let n := x.r RSP + 8
    some (pc, (flags x (decide (2^64 ≤ n)) (decide (n % 2^64 = 0))).set RSP (n % 2^64))
  | .mov r v => some (pc, x.set r v)
  | .call d => some (pc + d, BootCallSite.call x pc)
  | .load r a => some (pc, x.set r (x.m.mem a))
  | .store a v => some (pc, put x a v)
  | .save a => some (pc, put x a (x.r 0))
  | .cmp n => some (pc, flags x (decide (x.r 0 < n)) (decide (x.r 0 = n)))
  | .ja d => some (if !x.cf && !x.zf then pc+d else pc, x)
  | .jne d => some (if !x.zf then pc+d else pc, x)
  | .inc =>
    let v := (x.r 0 + 1) % 2^64
    some (pc, flags (x.set 0 v) x.cf (decide (v = 0)))
  | .clear => some (pc, (tested x).set 7 0)
  | .ret => popPC x

def lowered (pc : Nat) (x : XSt) (i : XInstr) : Option (Nat × XSt) :=
  match Guest.Fetch.byteNext pc x i with
  | some k => if k < 0 then none else some (k.toNat, exec1 i x)
  | none => popPC x

/-- The wrapper and the generated procedures have disjoint addresses.
The outer return PC ends the slice. -/
def decodeWindow (pc : Nat) (bs : List UInt8) : Option ((Op ⊕ XInstr) × Nat) :=
  if 0x10040d ≤ pc ∧ pc < 0x10050b then
    (ServicePlatformWrapDecode.decode bs).map fun (o,n) => (.inl o,n)
  else if 0x10050b ≤ pc then
    (dec (bytesOf bs)).map fun (i,n) => (.inr i,n)
  else none

def fetch (pc : Nat) (x : XSt) :=
  decodeWindow pc (ServiceLoader.block (ServicePlatformInitBytes.byte x) pc 15)

/-- Shared successor function for projected and page-walked windows. -/
def applyDecoded (pc : Nat) (x : XSt) (d : Option ((Op ⊕ XInstr) × Nat)) : Option (Nat × XSt) := do
  let (instr,n) ← d
  match instr with
  | .inl o => wrap (pc+n) x o
  | .inr i => lowered (pc+n) x i

def step (pc : Nat) (x : XSt) := applyDecoded pc x (fetch pc x)

/-- The observation is checked for every consumed byte, not for over-read
padding used to supply the decoder window. -/
structure Safe (ram : Bytes) (pc : Nat) (x : XSt) : Prop where
  intact : Intact ram x
  codeSpan : pc + 15 ≤ 0x101000 ∨ 0x117000 ≤ pc ∧ pc + 15 ≤ 2^21
  instruction : ∃ i n, fetch pc x = some (i,n) ∧ 0 < n ∧ n ≤ 15 ∧
    ∀ j, j < n → ServicePlatformInitFetch.Read x (pc+j)

/-- Even the decoder's lookahead stays clear of installed descriptors. -/
theorem Safe.span {ram pc x} (h : Safe ram pc x) :
    pc + 15 ≤ 0x103000 ∨ 0x117000 ≤ pc ∧ pc + 15 ≤ 2^21 := by
  have := h.codeSpan
  omega

inductive Steps (P : Nat → XSt → Prop) : Nat → XSt → Nat → XSt → Nat → Prop where
  | refl {pc x} : Steps P pc x pc x 0
  | cons {pc x q y r z n} : P pc x → step pc x = some (q,y) → Steps P q y r z n →
      Steps P pc x r z (n+1)

abbrev Path (ram : Bytes) := Steps (Safe ram)
abbrev Trace := Steps (fun _ _ => True)

variable {P : Nat → XSt → Prop} {ram : Bytes} {pc q r n k : Nat} {x y z : XSt}

theorem Steps.trans (l : Steps P pc x q y n) (h : Steps P q y r z k) : Steps P pc x r z (n+k) := by
  induction l with
  | refl => simpa using h
  | cons a b _ ih => rw [Nat.add_right_comm]; exact .cons a b (ih h)

theorem Steps.one (a : P pc x) (b : step pc x = some (q,y)) : Steps P pc x q y 1 :=
  .cons a b .refl

/-- A tail-independent instruction in the 254-byte caller. -/
structure Site (pc : Nat) (o : Op) (n : Nat) : Prop where
  low : 0x10040d ≤ pc
  pos : 0 < n
  width : n ≤ 15
  high : pc+n ≤ 0x10050b
  decode : ∀ tail, ServicePlatformWrapDecode.decode
    (((ServicePlatformInitCode.caller.data.toList.drop (pc - 0x10040d)).take n) ++ tail) = some (o,n)

theorem Site.run {o : Op} (site : Site pc o n) (live : Intact ram x)
    (e : wrap (pc+n) x o = some (q,y)) : Path ram pc x q y 1 := by
  have f : fetch pc x = some (.inl o,n) := by
    have inside : pc < 0x10050b := by have := site.high; have := site.pos; omega
    rw [fetch, decodeWindow, ite_eq_left (And.intro site.low inside), ServicePlatformStepWindow.decode live
      site.low n site.width site.high ServicePlatformWrapDecode.decode _ site.decode]
    rfl
  have span := site.high
  refine Steps.one ⟨live,.inl (by omega),_,_,f,site.pos,site.width,?_⟩ ?_
  · intro j hj
    have := site.low
    have := site.high
    exact live.reads _ (.inl (by omega))
  · rw [step,f]; exact e

end FormLang.Architecture.ServicePlatformStep
