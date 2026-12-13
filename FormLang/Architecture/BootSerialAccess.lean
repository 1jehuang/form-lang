import FormLang.Architecture.BootStackSafety
import FormLang.Architecture.BootTraceSample

/-! Static stack projection of the non-timer reporting path. File offsets
are relocated by 0xff000. We check the specified instruction sites, not
instruction fetch or reachability. Between calls the serial arithmetic and
I/O are omitted: they must preserve the stack and translations. No nested
interrupt, UART progress, or transfer to a popped PC is modeled. -/
namespace FormLang.Architecture.BootSerialAccess
open Backend.X64 Backend.X64.Dispatch BootPair BootWrapped BootInterrupt

structure Site where
  pc : Nat
  target : Nat
  ra : Nat
  deriving DecidableEq

/-- Signed E8 rel32 in the low supervisor mapping. -/
def decode (base pc : Nat) (bytes : Receipt.Bytes) : Option Site := do
  guard (base ≤ pc)
  let 0xe8 :: a :: b :: c :: d :: _ := bytes.drop (pc-base) | none
  let disp := a.toNat + 256*(b.toNat + 256*(c.toNat + 256*d.toNat))
  let ra := 0xff000 + pc + 5
  let bias := if disp < 2^31 then 0 else 2^32
  guard (bias ≤ ra + disp)
  return ⟨pc,ra + disp - bias,ra⟩

def outer : Site := ⟨0x1290,0x100383,0x100295⟩
def fields : List Site := [⟨0x13d0,0x101010,0x1003d5⟩,⟨0x13d8,0x101010,0x1003dd⟩,
  ⟨0x13e1,0x101010,0x1003e6⟩,⟨0x13f2,0x101010,0x1003f7⟩,
  ⟨0x13f9,0x101010,0x1003fe⟩,⟨0x1400,0x101010,0x100405⟩]
def newlines : List Site := [⟨0x13e8,0x101031,0x1003ed⟩,⟨0x1407,0x101031,0x10040c⟩]
def digit : Site := ⟨0x2028,0x101031,0x10102d⟩
def banner : Site := ⟨0x205f,0x101031,0x101064⟩

def span (b : ByteArray) (off len : Nat) := (b.extract off (off+len)).data.toList

private theorem read_span {b : ByteArray} (cert : Receipt.accept b) {off bs}
    (mem : (off,bs) ∈ Receipt.spans) : span b off bs.length = bs := by
  unfold span
  rw [Receipt.linked cert mem]

/-- Both rows call hex three times then putc directly. Hex calls putc
for a digit, but falls through to it for the space (no extra CALL).
The failure branch instead enters the banner loop without a CALL. -/
structure Linked (b : ByteArray) : Prop where
  traceCall : decode 0x1282 outer.pc (span b 0x1282 19) = some outer
  row : ∀ s ∈ fields ++ newlines, decode 0x1383 s.pc (span b 0x1383 138) = some s
  traceReturns : (span b 0x1383 138)[0x13ed-0x1383]? = some 0xc3 ∧
    (span b 0x1383 138)[0x140c-0x1383]? = some 0xc3
  hexCall : decode 0x2010 digit.pc (span b 0x2010 33) = some digit
  space : (span b 0x2010 33).drop (0x202d-0x2010) = [0xe2,0xe9,0xb0,32] ∧
    0x2010 + 33 = 0x2031
  putcReturn : (span b 0x2031 19)[0x2043-0x2031]? = some 0xc3
  failure : decode 0x2044 banner.pc (span b 0x2044 39) = some banner

set_option maxRecDepth 4096 in
theorem linked {b : ByteArray} (cert : Receipt.accept b) : Linked b := by
  have t := read_span cert (off := 0x1383) (bs := Receipt.traceBytes) (by
    unfold Receipt.spans; iterate 5 apply List.Mem.tail
    exact .head _)
  have x := read_span cert (off := 0x2010) (bs := Receipt.hexBytes) (by
    unfold Receipt.spans; iterate 7 apply List.Mem.tail
    exact .head _)
  have p := read_span cert (off := 0x2031) (bs := Receipt.putcBytes) (by
    unfold Receipt.spans; iterate 8 apply List.Mem.tail
    exact .head _)
  have f := read_span cert (off := 0x2044) (bs := Receipt.finishBytes) (by
    unfold Receipt.spans; iterate 9 apply List.Mem.tail
    exact .head _)
  change span b 0x1383 138 = _ at t
  change span b 0x2010 33 = _ at x
  change span b 0x2031 19 = _ at p
  change span b 0x2044 39 = _ at f
  constructor
  · have a := read_span cert (off := 0x1282) (bs := [0x48,0x83,0x7c,0x24,120,32,
      0x75,6,0xb0,32,0xe6,32,0xeb,5,0xe8,0xee,0,0,0]) (by
        unfold Receipt.spans; iterate 3 apply List.Mem.tail
        exact .head _)
    change span b 0x1282 19 = _ at a
    rw [a]; rfl
  · rw [t]; decide
  · rw [t]; decide
  · rw [x]; rfl
  · rw [x]; decide
  · rw [p]; rfl
  · rw [f]; rfl

/-- Depth is zero-based: trace, then hex or direct putc, then digit putc. -/
def word (i : Bool) (k : Nat) := stack i - 8*k

variable {i : Bool} {k : Nat} {x y : XSt} {s : Site}

theorem bounds (i : Bool) (hk : k < 3) :
    word i k % 8 = 0 ∧ word i k + 8*(k+1) = frame i ∧
    stack i - 16 ≤ word i k ∧ word i k + 8 ≤ frame i ∧
    token i + 3*4096 ≤ word i k ∧ word i k + 8 ≤ token i + 16384 ∧
    (word i k + 8 ≤ token (!i) ∨ token (!i) + 16384 ≤ word i k) := by
  have align := (BootStackSafety.layout i).2.1
  have top := (BootStackSafety.layout i).2.2.1
  have sep : frame i ≤ token (!i) ∨ token (!i) + 16384 + 16 ≤ stack i := by
    cases i <;> decide
  unfold word
  unfold BootInterrupt.frame at *
  omega

theorem disjoint (i : Bool) (hk : k < 3) {j n a} (h : BootStackSafety.Slot j n a) :
    word i k + 8 ≤ a ∨ a + 8 ≤ word i k := by
  have outside := (h.byte 0 (by decide)).calls i
  have := bounds i hk
  unfold BootInterrupt.frame at this
  omega

theorem byte_hit (hk : k < 3) {m w} (hit : Low.Hit m (stack i) w)
    (d : Nat) (hd : d < 8) : Low.Hit m (word i k + d) w := by
  have lo := bounds i hk
  have range : (stack i - 16) / 4096 = stack i / 4096 ∧
      (stack i + 7) / 4096 = stack i / 4096 ∧ stack i + 8 ≤ X86.KBASE := by
    cases i <;> decide
  unfold BootInterrupt.frame at lo
  apply same_page hit (by omega)
  unfold X86.vpn
  omega

structure Level (x : XSt) (i : Bool) (k : Nat) : Prop where
  sp : x.r RSP + 8*k = frame i
  hits : ∀ w, Low.Hit x.m (stack i) w

/-- Native word write and stack readback, with byte footprints for both
accesses. The model's RET increments RSP only, so expose memory separately. -/
structure Push (x y : XSt) (i : Bool) (k : Nat) (s : Site) : Prop where
  depth : k < 3
  sp : y.r RSP = word i k
  store : y.m.mem = X86.upd x.m.mem (word i k) s.ra
  stable : Low.Stable x y
  next : Level y i (k+1)
  readback : y.m.mem (y.r RSP) = s.ra
  pop : (exec1 .ret y).r RSP = x.r RSP
  bytes : ∀ d, d < 8 → Low.Hit x.m (word i k + d) true ∧ Low.Hit y.m (word i k + d) false

theorem push (h : Level x i k) (hk : k < 3) (s : Site) :
    Push x (BootCallSite.call x s.ra) i k s := by
  have loc := (bounds i hk).2.1
  have top := h.sp
  have addr : x.r RSP - 8 = word i k := by omega
  have hit : Low.Hit (x.set 0 s.ra).m ((x.set 0 s.ra).r RSP - 8) true := by
    change Low.Hit x.m (x.r RSP - 8) true
    rw [addr]; exact byte_hit hk (h.hits true) 0 (by decide)
  have step := Low.pushSlot (r := 0) (by decide) hit
  unfold BootCallSite.call
  generalize exec1 (.push 0) (x.set 0 s.ra) = v at step ⊢
  obtain ⟨rsp,_,mem,ctx⟩ := step
  let y := v.set 0 (x.r 0)
  have stable : Low.Stable x y := ⟨ctx.tlb,ctx.cr3,ctx.cpl,ctx.smap,ctx.ac,ctx.pkru⟩
  have sp : y.r RSP = word i k := rsp.trans addr
  have store : y.m.mem = X86.upd x.m.mem (word i k) s.ra := by rw [← addr]; exact mem
  refine ⟨hk,sp,store,stable,⟨by rw [sp,loc],fun w => stable.hit (h.hits w)⟩,?_,?_,?_⟩
  · change y.m.mem (y.r RSP) = _
    rw [sp,store]; simp [X86.upd]
  · change y.r RSP + 8 = x.r RSP
    omega
  · exact fun d hd => ⟨byte_hit hk (h.hits true) d hd,stable.hit (byte_hit hk (h.hits false) d hd)⟩

theorem Push.protect (h : Push x y i k s) {j n a} (slot : BootStackSafety.Slot j n a)
    (d : Nat) (hd : d < 8) : y.m.mem (a+d) = x.m.mem (a+d) := by
  have := disjoint i h.depth slot
  rw [h.store,X86.upd,ite_eq_right (by omega)]

theorem Push.older (h : Push x y i k s) (n : Nat) (hn : n < k) :
    y.m.mem (word i n) = x.m.mem (word i n) := by
  have := (bounds i h.depth).2.1
  have := (bounds i (Nat.lt_trans hn h.depth)).2.1
  rw [h.store,X86.upd,ite_eq_right (by omega)]

/-- Caller just after the GPR save and load of the current job. -/
def caller (x : XSt) := (save x).set 3 ((save x).m.mem current)

theorem trace_push (h : Incoming x i) :
    Push (caller x) (BootTraceSample.entry x outer.ra) i 0 outer := by
  have saved := save_correct h
  have level : Level (caller x) i 0 := by
    unfold caller
    generalize save x = y at saved ⊢
    exact ⟨saved.sp,saved.stackPage⟩
  exact push level (by decide) outer

/-- A direct newline or failure-banner putc uses just the second word.
The banner path need not return from trace. -/
theorem direct {b : ByteArray} (cert : Receipt.accept b) (h : Incoming x i)
    (hs : s ∈ newlines ∨ s = banner) :
    let t := BootTraceSample.entry x outer.ra
    let u := BootCallSite.call t s.ra
    decode 0x1282 outer.pc (span b 0x1282 19) = some outer ∧
    (decode 0x1383 s.pc (span b 0x1383 138) = some s ∨
     decode 0x2044 s.pc (span b 0x2044 39) = some s) ∧
    Push (caller x) t i 0 outer ∧ Push t u i 1 s ∧
    u.m.mem (word i 0) = outer.ra := by
  have first := trace_push h
  have second := push first.next (by decide) s
  refine ⟨(linked cert).traceCall,?_,first,second,?_⟩
  · rcases hs with hs | rfl
    · exact .inl ((linked cert).row s (List.mem_append_right _ hs))
    · exact .inr (linked cert).failure
  · rw [second.older 0 (by decide),← first.sp,first.readback]

private theorem unwind {a t u v : XSt} (first : Push a t i 0 outer)
    (second : Push t u i 1 s) (third : Push u v i 2 digit) :
    let space := exec1 .ret v
    let row := exec1 .ret space
    v.m.mem (v.r RSP) = 0x10102d ∧ space.m.mem (space.r RSP) = s.ra ∧
    row.m.mem (row.r RSP) = 0x100295 ∧ (exec1 .ret row).r RSP = frame i ∧
    ∀ j n p, BootStackSafety.Slot j n p → ∀ d, d < 8 →
      v.m.mem (p+d) = a.m.mem (p+d) := by
  intro space row
  have pop1 : space.r RSP = u.r RSP := third.pop
  have pop2 : row.r RSP = t.r RSP := by
    change space.r RSP + 8 = t.r RSP
    rw [pop1]; exact second.pop
  refine ⟨third.readback,?_,?_,?_,?_⟩
  · change v.m.mem (space.r RSP) = _
    rw [pop1,second.sp,third.older 1 (by decide),← second.sp,second.readback]
  · change v.m.mem (row.r RSP) = _
    rw [pop2,first.sp,third.older 0 (by decide),second.older 0 (by decide),← first.sp]
    exact first.readback
  · change row.r RSP + 8 = _
    rw [pop2]; exact first.next.sp
  · intro j n a slot d hd
    exact (third.protect slot d hd).trans ((second.protect slot d hd).trans (first.protect slot d hd))

/-- Deepest prefix, for each of the six checked field sites. Reading
three consecutive RET operands in the stack projection gives digit,
field and trace continuations in order. The space uses the same putc
RET as a digit but starts with the digit word already popped. -/
theorem nested {b : ByteArray} (cert : Receipt.accept b) (h : Incoming x i)
    (hs : s ∈ fields) :
    let t := BootTraceSample.entry x outer.ra
    let u := BootCallSite.call t s.ra
    let v := BootCallSite.call u digit.ra
    let space := exec1 .ret v
    let row := exec1 .ret space
    Linked b ∧ decode 0x1383 s.pc (span b 0x1383 138) = some s ∧
    Push (caller x) t i 0 outer ∧ Push t u i 1 s ∧ Push u v i 2 digit ∧
    v.m.mem (v.r RSP) = 0x10102d ∧ space.m.mem (space.r RSP) = s.ra ∧
    row.m.mem (row.r RSP) = 0x100295 ∧ (exec1 .ret row).r RSP = frame i ∧
    ∀ j n a, BootStackSafety.Slot j n a → ∀ d, d < 8 →
      v.m.mem (a+d) = (caller x).m.mem (a+d) := by
  have first := trace_push h
  have second := push first.next (by decide) s
  have third := push second.next (by decide) digit
  exact ⟨linked cert,(linked cert).row s (List.mem_append_left _ hs),first,second,third,
    unwind first second third⟩

end FormLang.Architecture.BootSerialAccess
