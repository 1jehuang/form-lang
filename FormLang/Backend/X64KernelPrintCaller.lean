import FormLang.Backend.X64KernelPrintMemory

/-!
# Recover the caller's private frame and control flow from the linked bytes

Use RX-relative PCs and absolute data addresses, as in KernelPrint.Site. Each
of the four calling procedures starts with PUSH RBP, MOV RBP,RSP and a fixed
SUB. Once established, the frame is addressed only by negative offsets.

Decode just the instruction forms used by these procedures (long mode,
Intel SDM 325383-086US vol. 2). This is an effect projection: track RAX, RDI,
stack reads and writes, indirect stores, calls and all possible successors.
Branches can go either way. Do not consume source labels, trusted successor
lists or a caller-supplied claim that the argument survives until its use.
-/
namespace FormLang.Backend.KernelPrint.Caller

structure Body where
  first : Nat
  stop : Nat
  depth : Nat
  deriving DecidableEq, Repr

/-- Bounds in link order: kExit, kernelStart, kCheckBudget, kernelTrap. -/
def bodies : List Body := [⟨0xd40,0xda5,16⟩, ⟨0xda5,0x1304,176⟩,
  ⟨0x1304,0x1371,32⟩, ⟨0x1371,0x1800,112⟩]

/-- RSP after reserving locals is the bottom of the frame. RBP is at
RSP+depth. The boot arena starts just above the 256 KiB supervisor stack. -/
def stackTop : Nat := 0x16d000

def Body.header (b : Body) : List UInt8 :=
  [0x55,0x48,0x89,0xe5,0x48] ++
  if b.depth < 128 then [0x83,0xec,UInt8.ofNat b.depth]
  else [0x81,0xec,UInt8.ofNat b.depth,0,0,0]

def Body.entry (b : Body) := b.first + b.header.length

def Body.installed (b : Body) (image : ByteArray) : Bool :=
  0 < b.depth && b.depth < 256 && b.depth % 16 == 0 &&
  b.entry < b.stop && b.stop ≤ 0x208cb &&
  (image.extract (4096+b.first) (4096+b.entry)).data.toList == b.header

inductive Reg where | ax | di | other
  deriving Repr, DecidableEq

inductive Action where
  | load (dst : Reg) (depth : Nat)
  | save (src : Reg) (depth : Nat)
  | lea (ptr : Nat)
  | clobber (dst : Reg)
  | store (disp : Nat)
  | call (dest : Nat)
  | branch (dest : Nat)
  | jump (dest : Nat)
  | finish
  deriving Repr, DecidableEq

structure Insn where
  width : Nat
  act : Action
  deriving Repr, DecidableEq

private def le (a b c d : Nat) := a + 256 * (b + 256 * (c + 256 * d))

/-- Decode a signed relative field. Reject negative targets rather than
letting natural subtraction clamp them to the start of text. -/
private def relative (base field limit : Nat) : Option Nat := do
  if field < limit/2 then return base + field
  guard (limit ≤ base + field)
  return base + field - limit

private def below (field limit : Nat) : Option Nat := do
  guard (limit/2 ≤ field)
  return limit - field

private def readSlot (reg width field limit : Nat) : Option Insn := do
  let dst ← match reg with
    | 0 => some Reg.ax
    | 7 => some .di
    | 1 | 2 | 6 | 8 => some .other
    | _ => none
  return ⟨width, .load dst (← below field limit)⟩

/-- No guessed instruction sizes. Every immediate and displacement byte must
be present, even for an instruction that only affects untracked registers.
The terminal LEAVE;RET pair is one block with no intra-body successor. -/
def parse (pc : Nat) : List Nat → Option Insn
  | 0x48::0x8b::0x00::_ => some ⟨3, .clobber .ax⟩
  | 0x48::0x8b::0x40::_::_ => some ⟨4, .clobber .ax⟩
  | 0x48::0x8b::0x80::_::_::_::_::_ => some ⟨7, .clobber .ax⟩
  | 0x48::0x8b::r::d::tail => do
    guard (r % 8 == 5)
    if 0x40 ≤ r ∧ r < 0x80 then readSlot ((r-0x40)/8) 4 d 256
    else
      guard (0x80 ≤ r && r < 0xc0)
      let x::y::z::_ := tail | none
      readSlot ((r-0x80)/8) 7 (le d x y z) (2^32)
  | 0x4c::0x8b::0x45::d::_ => readSlot 8 4 d 256
  | 0x8b::0x00::_ => some ⟨2, .clobber .ax⟩
  | 0x8b::0x40::_::_ => some ⟨3, .clobber .ax⟩
  | 0x48::0x89::0x45::d::_ => do return ⟨4, .save .ax (← below d 256)⟩
  | 0x48::0x89::0x7d::d::_ => do return ⟨4, .save .di (← below d 256)⟩
  | 0x48::0x89::0x85::a::b::c::d::_ => do
      return ⟨7, .save .ax (← below (le a b c d) (2^32))⟩
  | 0x48::0x89::0x08::_ => some ⟨3, .store 0⟩
  | 0x48::0x89::0x48::d::_ => do guard (d < 128); return ⟨4, .store d⟩
  | 0x48::0x89::0x88::a::b::c::d::_ => do
      guard (d < 128)
      return ⟨7, .store (le a b c d)⟩
  | 0x48::0x8d::5::a::b::c::d::_ => do
      guard (d < 128)
      return ⟨7, .lea (0x100000 + pc + 7 + le a b c d)⟩
  | 0x48::0xc7::0xc0::_::_::_::_::_ => some ⟨7, .clobber .ax⟩
  | 0x48::0xc7::0xc1::_::_::_::_::_ => some ⟨7, .clobber .other⟩
  | 0x48::0xc7::0xc7::_::_::_::_::_ => some ⟨7, .clobber .di⟩
  | 0x48::0xb8::_::_::_::_::_::_::_::_::_ => some ⟨10, .clobber .ax⟩
  | 0x48::0xb9::_::_::_::_::_::_::_::_::_ => some ⟨10, .clobber .other⟩
  | 0x48::0x01::0xc8::_ | 0x48::0x21::0xc8::_ | 0x48::0x29::0xc8::_
  | 0x48::0xd3::0xe0::_ => some ⟨3, .clobber .ax⟩
  | 0x48::0x0f::0x42::0xc2::_ => some ⟨4, .clobber .ax⟩
  | 0x48::0x39::0xc8::_ => some ⟨3, .clobber .other⟩
  | 0x31::0xd2::_ => some ⟨2, .clobber .other⟩
  | 0xe8::a::b::c::d::_ => do return ⟨5, .call (← relative (pc+5) (le a b c d) (2^32))⟩
  | 0xe9::a::b::c::d::_ => do return ⟨5, .jump (← relative (pc+5) (le a b c d) (2^32))⟩
  | 0xeb::d::_ => do return ⟨2, .jump (← relative (pc+2) d 256)⟩
  | 0x0f::r::a::b::c::d::_ => do
      guard (0x82 ≤ r && r ≤ 0x87)
      return ⟨6, .branch (← relative (pc+6) (le a b c d) (2^32))⟩
  | 0xc9::0xc3::_ => some ⟨2, .finish⟩
  | r::d::_ => do
      guard (0x72 ≤ r && r ≤ 0x77)
      return ⟨2, .branch (← relative (pc+2) d 256)⟩
  | _ => none

/-- Decode directly at the byte PC, not at an index chosen by a certificate. -/
def decode (image : ByteArray) (pc : Nat) : Option Insn :=
  parse pc ((image.extract (4096+pc) (4096+pc+10)).data.toList.map UInt8.toNat)

/-- Instruction-boundary inventory. Require a contiguous complete prefix up
through the end of the body. A short immediate or a straddling end fails. -/
def scanBody (image : ByteArray) (stop : Nat) : Nat → Nat → Option (List Nat)
  | 0, pc => if pc = stop then some [] else none
  | fuel+1, pc => do
    if pc = stop then return []
    let i ← decode image pc
    guard (0 < i.width && pc + i.width ≤ stop)
    return pc :: (← scanBody image stop fuel (pc+i.width))

inductive Boundary (image : ByteArray) (b : Body) : Nat → Prop
  | first : Boundary image b b.entry
  | next {pc i} : Boundary image b pc → decode image pc = some i →
      0 < i.width → pc + i.width ≤ b.stop → Boundary image b (pc+i.width)

theorem scanned {image b pc fuel pcs} (start : Boundary image b pc)
    (scan : scanBody image b.stop fuel pc = some pcs) :
    ∀ a ∈ pcs, Boundary image b a ∧ ∃ i, decode image a = some i ∧
      0 < i.width ∧ a + i.width ≤ b.stop := by
  induction fuel generalizing pc pcs with
  | zero => simp only [scanBody] at scan; split at scan <;> simp_all
  | succ fuel ih =>
    rw [scanBody] at scan
    split at scan
    · cases scan; simp
    obtain ⟨i,fetch,more⟩ := Option.bind_eq_some_iff.mp scan
    simp only [guard, Option.bind_eq_bind, Option.pure_def] at more
    split at more
    · rename_i span
      simp only [Bool.and_eq_true, decide_eq_true_eq] at span
      simp only [Option.bind_some] at more
      obtain ⟨rest,tail,eq⟩ := Option.bind_eq_some_iff.mp more
      cases eq
      intro a ha
      rcases List.mem_cons.mp ha with rfl | mem
      · exact ⟨start,i,fetch,span⟩
      · exact ih (.next start fetch span.1 span.2) tail a mem
    · contradiction

/-- Returning direct calls resume at the following instruction. Both exits
of a conditional branch are possible, independently of any flags. -/
def Insn.edges (i : Insn) (pc : Nat) : List Nat :=
  match i.act with
  | .finish => []
  | .jump q => [q]
  | .branch q => [q, pc+i.width]
  | _ => [pc+i.width]

/-- The only external summaries used are for these linked direct calls.
Check both directions, so changing a CALL to a different opcode is not a
way to evade the target check. Offsets reviewed against linked.py and the
installed RX. No reliance on the file's optional symbol table at run time. -/
def calls : List (Nat × List Nat) := [
  (0x4d1, [0x12d5]),
  (putByte, [0xd70, 0xd8e, 0xdcf, 0x12ea, 0x1357, 0x1487, 0x149c, 0x17e6]),
  (0x5de, [0xd97, 0x12f6, 0x1363, 0x17f2]), (0x63c, [0x15df]), (0x766, [0xe0e]),
  (puts, [0xd79, 0xdc3, 0x12de, 0x134b, 0x140a, 0x17b6]),
  (0x941, [0xd82, 0x141f, 0x1434, 0x1449, 0x145e, 0x1490, 0x17bf, 0x17c8, 0x17d1, 0x17da]),
  (0x1304, [0x1542]), (0x1869, [0x1467]), (0x22f5, [0x1034]), (0x29f0, [0x10ab]),
  (0x2a30, [0x10b4]), (0x3d11, [0x121e]), (0x3e3e, [0x128f]), (0x4e4e, [0x16c4]),
  (0x6c26, [0x1254]), (0x7d20, [0x10d7]), (0xb3ee, [0x10f4]), (0x10239, [0x12c9]),
  (0x15758, [0x1547]), (0x15ae8, [0x11c0]), (0x15c04, [0x12c4]), (0x1621c, [0x14a9]),
  (0x165cc, [0x14c6]), (0x19801, [0x1781]), (0x1991a, [0x14f6]), (0x1f602, [0x1166]),
  (0x1fb62, [0xfe5, 0x11dd])]

def Action.callee : Action → Option Nat
  | .call p => some p
  | _ => none

def expected (pc : Nat) : Option Nat := (calls.find? (·.2.contains pc)).map Prod.fst

def Slot (b : Body) (k : Nat) : Prop := 8 ≤ k ∧ k ≤ b.depth ∧ k % 8 = 0
instance (b k) : Decidable (Slot b k) := by unfold Slot; infer_instance

def Action.fits (b : Body) : Action → Bool
  | .load _ k | .save _ k => decide (Slot b k)
  | _ => true

def Body.scan (b : Body) (image : ByteArray) := scanBody image b.stop (b.stop-b.entry) b.entry

def Body.cfg (b : Body) (image : ByteArray) (pcs : List Nat) : Bool :=
  b.installed image && pcs.contains b.entry &&
  (calls.all fun c => c.2.all fun pc => pc < b.first || b.stop ≤ pc || pcs.contains pc) &&
  pcs.all fun pc => (decode image pc).any fun i =>
    i.act.fits b && i.act.callee == expected pc && (i.edges pc).all (pcs.contains ·)

/-- Each row of the CFG is decoded at a genuine instruction boundary and
all of its possible nonterminal successors are other rows of this body. -/
structure Graph (image : ByteArray) (b : Body) (pcs : List Nat) : Prop where
  scan : b.scan image = some pcs
  checked : b.cfg image pcs = true

variable {image : ByteArray} {b : Body} {pcs : List Nat} {pc : Nat} {i : Insn}

theorem Graph.entry (g : Graph image b pcs) : b.entry ∈ pcs := by
  have ok := g.checked
  simp only [Body.cfg, Bool.and_eq_true, List.contains_iff_mem] at ok
  exact ok.1.1.2

theorem Graph.boundary (g : Graph image b pcs) (atPC : pc ∈ pcs) :
    Boundary image b pc ∧ ∃ op, decode image pc = some op ∧
      0 < op.width ∧ pc + op.width ≤ b.stop :=
  scanned .first g.scan pc atPC

theorem Graph.instruction (g : Graph image b pcs) (atPC : pc ∈ pcs)
    (read : decode image pc = some i) :
    i.act.fits b = true ∧ i.act.callee = expected pc ∧ ∀ q ∈ i.edges pc, q ∈ pcs := by
  have ok := g.checked
  simp only [Body.cfg, Bool.and_eq_true] at ok
  have current := List.all_eq_true.mp ok.2 pc atPC
  simp only [read, Option.any_some, Bool.and_eq_true, beq_iff_eq,
    List.all_eq_true, List.contains_iff_mem] at current
  exact ⟨current.1.1, current.1.2, current.2⟩

end FormLang.Backend.KernelPrint.Caller
