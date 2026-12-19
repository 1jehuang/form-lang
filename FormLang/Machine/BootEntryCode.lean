import FormLang.Machine.BootPages
import FormLang.Machine.BootElf

namespace FormLang.Machine.BootEntryCode
open BootPages

/- Specialized block semantics, not a general x86 decoder. Requires CPL0 flat
32-bit protected mode, paging off, ordinary coherent writable table RAM,
no asynchronous interference, and successful privileged operations (including
PAE, NX, SYSCALL, long mode, valid GDTR operand and selector). Models requested
writes, not hardware-set bits, TLBs, faults or the descriptor validation. -/
abbrev Bytes := List UInt8

def le (x : Nat) : Bytes := [x.toUInt8, (x/256).toUInt8, (x/65536).toUInt8, (x/16777216).toUInt8]

def writes : List (Nat × Nat) :=
  [(0x124000,0x125007),(0x125000,0x126007),(0x126000,0x12b003),(0x126008,0x12c003),
   (0x124800,0x127003),(0x127000,0x128003),(0x127008,0x129003),(0x127010,0x12a003),
   (0x128000,0x12b003),(0x128004,0x80000000),(0x128008,0x12c003),(0x12800c,0x80000000)]

structure Pages where
  stores : List (Nat × Nat)
  smallBase : Nat
  smallCount : Nat
  nx : Nat
  start : Nat
  ro : Nat
  rw : Nat
  stride : Nat
  bigBase : Nat
  bigCount : Nat
  first : Nat
  bigStride : Nat

def pages : Pages := ⟨writes,0x12b000,1024,0x80000000,0x100000,0x121000,0x122000,
  4096,0x128010,1534,0x400083,0x200000⟩

def rel (next target : Nat) := (256 + target - next).toUInt8

def Pages.encode (p : Pages) : Bytes :=
  [0xfa,0xfc] ++ p.stores.flatMap (fun w => [0xc7,5] ++ le w.1 ++ le w.2) ++
  [0xbf] ++ le p.smallBase ++ [0x31,0xf6,0xb9] ++ le p.smallCount ++
  [0x8d,0x46,1,0xba] ++ le p.nx ++ [0x81,0xfe] ++ le p.start ++
  [0x72,rel 0xa2 0xb9,0x81,0xfe] ++ le p.ro ++
  [0x73,rel 0xaa 0xae,0x31,0xd2,0xeb,rel 0xae 0xb9,0x81,0xfe] ++ le p.rw ++
  [0x72,rel 0xb6 0xb9,0x83,0xc8,2,0x89,7,0x89,0x57,4,0x81,0xc6] ++ le p.stride ++
  [0x83,0xc7,8,0xe2,rel 0xc9 0x92,0xbf] ++ le p.bigBase ++ [0xb9] ++ le p.bigCount ++
  [0xb8] ++ le p.first ++ [0x89,7,0xc7,0x47,4] ++ le p.nx ++ [5] ++ le p.bigStride ++
  [0x83,0xc7,8,0xe2,rel 0xeb 0xd8]

/-- Unsigned JB, JAE, JB. Only the writable path executes OR EAX,2. -/
def Pages.body (p : Pages) (i : Nat) : BootPages.Entry :=
  let s := p.stride*i
  let ax := s+1
  if s < p.start then (ax,p.nx)
  else if p.ro ≤ s then (if s < p.rw then ax else ax ||| 2,p.nx)
  else (ax,0)

def Pages.run (p : Pages) (m : RAM) :=
  let m := p.stores.foldl (fun r w => put r w.1 w.2) m
  let m := loop m p.smallBase p.body p.smallCount
  loop m p.bigBase (fun i => (p.first+p.bigStride*i,p.nx)) p.bigCount

private theorem writable (i : Nat) : (4096*i+1 ||| 2) = 4096*i+3 := by
  have h := Nat.mod_add_div (4096*i+1 ||| 2) (2^2)
  rw [Nat.or_mod_two_pow, Nat.or_div_two_pow, show (4096*i+1) % 2^2 = 1 by omega,
    show 2 / 2^2 = 0 by decide, Nat.or_zero, show (1 ||| 2 % 2^2) = 3 by decide] at h
  omega

theorem body_eq : pages.body = leaf := by
  funext i
  simp only [Pages.body, pages, leaf, writable]
  repeat' first | rfl | omega | split

theorem run_eq (m : RAM) : pages.run m = init m := by
  unfold Pages.run
  rw [body_eq]
  rfl

structure Control where
  cr4 : Nat
  cr3 : Nat
  msr : Nat
  enable : Nat
  gdtrOperand : Nat
  keep : UInt8
  set : Nat
  target : Nat
  selector : UInt16

def control : Control := ⟨0x630,0x124000,0xc0000080,0x901,0x122038,0xf3,0x80010023,0x100125,8⟩

def Control.encode (c : Control) : Bytes :=
  ([0xb8] : Bytes) ++ le c.cr4 ++ ([0x0f,0x22,0xe0,0xb8] : Bytes) ++ le c.cr3 ++
  ([0x0f,0x22,0xd8,0xb9] : Bytes) ++ le c.msr ++ ([0x0f,0x32,0x0d] : Bytes) ++ le c.enable ++
  ([0x0f,0x30,0x0f,1,0x15] : Bytes) ++ le c.gdtrOperand ++
  ([0x0f,0x20,0xc0,0x83,0xe0,c.keep,0x0d] : Bytes) ++ le c.set ++
  ([0x0f,0x22,0xc0,0xea] : Bytes) ++ le c.target ++ [c.selector.toUInt8,(c.selector >>> 8).toUInt8]

structure Requests where
  cr4 : Nat
  cr3 : Nat
  wrmsr : Nat × Nat
  lgdt : Nat
  cr0 : Nat
  jump : UInt16 × Nat

def Control.run (c : Control) (oldCR0 oldMSR : Nat) : Requests :=
  let mask := if c.keep.toNat < 128 then c.keep.toNat else 0xffffff00 + c.keep.toNat
  ⟨c.cr4,c.cr3,(c.msr,oldMSR ||| c.enable),c.gdtrOperand,
    (oldCR0 &&& mask) ||| c.set,(c.selector,c.target)⟩

def code := pages.encode ++ control.encode

set_option maxRecDepth 4096 in
theorem span : 12 + pages.encode.length = 0xeb ∧ 12 + code.length = 0x125 := by decide

def accept (f : Array UInt8) : Bool :=
  decide (0x125 ≤ BootElf.textSize f ∧ 4096+0x125 ≤ f.size) &&
  (List.range code.length).all fun i => f[4096+(12+i)]? == code[i]?

variable {f : Array UInt8}

theorem fetched (elf : BootElf.accept f = true) (ok : accept f = true)
    (before : RAM) (i : Nat) (hi : i < code.length) :
    BootElf.load f before (BootElf.entry f + i) = code[i].toNat := by
  obtain ⟨sz,h⟩ := Bool.and_eq_true_iff.mp ok
  have ht := (of_decide_eq_true sz).1
  have eq := eq_of_beq (List.all_eq_true.mp h i (List.mem_range.mpr hi))
  have len := span.2
  rw [BootElf.entry_eq elf, show 0x10000c+i = 0x100000+(12+i) by omega,
    BootElf.text elf before (by omega), eq, List.getElem?_eq_getElem hi]
  rfl

/-- Little-endian dword view of physical RAM before the first store. -/
def dwords (b : RAM) : RAM := fun a =>
  b a + 256*b (a+1) + 65536*b (a+2) + 16777216*b (a+3)

theorem zero (elf : BootElf.accept f = true) (before : RAM) :
    ZeroBSS (dwords (BootElf.load f before)) := by
  intro a lo hi _
  unfold dwords
  rw [BootElf.bss elf before (by omega) (by omega),
      BootElf.bss elf before (by omega) (by omega),
      BootElf.bss elf before (by omega) (by omega),
      BootElf.bss elf before (by omega) (by omega)]

/-- Fixed-template interpretation. No fallback for unrecognized files. -/
def interpret (f : Array UInt8) (before : RAM) (cr0 efer : Nat) : Option (RAM × Requests) :=
  if accept f then some (pages.run (dwords (BootElf.load f before)), control.run cr0 efer)
  else none

theorem checked (ok : accept f = true) (before : RAM) (cr0 efer : Nat) :
    interpret f before cr0 efer = some (init (dwords (BootElf.load f before)),
      ⟨0x630,0x124000,(0xc0000080,efer ||| 0x901),0x122038,
        (cr0 &&& 0xfffffff3) ||| 0x80010023,(8,0x100125)⟩) := by
  unfold interpret
  rw [ite_eq_left ok, run_eq]
  rfl

theorem targetMapped (elf : BootElf.accept f = true) (before : RAM) :
    walk (pages.run (dwords (BootElf.load f before))) control.target =
      ⟨0x100125,True,False,False,True⟩ := by
  rw [run_eq]
  exact (BootPages.text (zero elf before) 0x100125 (by decide) (by decide)).1

end FormLang.Machine.BootEntryCode
