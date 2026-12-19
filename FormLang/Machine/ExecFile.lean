import FormLang.Machine.Sites

/-! Static ET_EXEC profile. Model successful Linux mappings on 4 KiB pages,
without relocations or later writes. Only declared segment bytes are modeled,
not page slack, stack, ASLR, kernel admission or enforcement of permissions. -/
namespace FormLang.Machine.ExecFile
open BootElf (word)

private def half (f : Proc.File) (p : Nat) := word f p % 65536
private def quad (f : Proc.File) (p : Nat) := word f p + 2^32 * word f (p+4)

structure Segment where
  kind : Nat
  flags : Nat
  off : Nat
  base : Nat
  phys : Nat
  filesz : Nat
  memsz : Nat
  align : Nat
  deriving BEq, Repr

def ph (f : Proc.File) (i : Nat) : Segment :=
  let p := 64 + 56*i
  ⟨word f p, word f (p+4), quad f (p+8), quad f (p+16), quad f (p+24),
    quad f (p+32), quad f (p+40), quad f (p+48)⟩

def entry (f : Proc.File) := quad f 24

def Segment.stop (s : Segment) := s.base + s.memsz

def Segment.valid (s : Segment) (f : Proc.File) (flags : Nat) : Bool := decide (
  s.kind = 1 ∧ s.flags = flags ∧ (s.align = 4096 ∨ (flags = 5 ∧ s.align = 16384 ∧ s.off = 16384)) ∧ s.phys = s.base ∧
  s.base % 4096 = s.off % 4096 ∧ s.filesz ≤ s.memsz ∧
  s.off + s.filesz ≤ f.size ∧ s.stop ≤ 2^47 - 4096)

def Segment.byte (s : Segment) (f : Proc.File) (p : Nat) :=
  (f[s.off + (p - s.base)]?.getD 0).toNat

def Segment.map (s : Segment) (f : Proc.File) (old : Nat → Nat) (p : Nat) :=
  if s.base ≤ p ∧ p < s.stop then
    if p < s.base + s.filesz then s.byte f p else 0
  else old p

def text (f : Proc.File) := ph f 1

def view (f : Proc.File) (mem : Nat → Nat) : Proc.Code :=
  ⟨(text f).base, (text f).stop, fun p =>
    if (text f).base ≤ p ∧ p < (text f).stop then mem p else 0⟩

def code (f : Proc.File) : Proc.Code := view f ((text f).byte f)

private def count (f : Proc.File) := half f 56
private def emptyAt (p : Nat) : Segment := ⟨0,0,0,p,p,0,0,4096⟩

def constants (f : Proc.File) := ph f 2

def writable (f : Proc.File) :=
  if count f = 7 then ph f 3 else emptyAt (constants f).stop

def load (f : Proc.File) (before : Nat → Nat) :=
  (writable f).map f ((constants f).map f ((text f).map f ((ph f 0).map f before)))

private def header (f : Proc.File) : Bool := decide (
  quad f 0 = 0x010102464c457f ∧ quad f 8 = 0 ∧ word f 16 = 0x3e0002 ∧
  word f 20 = 1 ∧ quad f 32 = 64 ∧ word f 48 = 0 ∧ half f 52 = 64 ∧
  half f 54 = 56 ∧ 2 ≤ count f ∧ 64 + 56 * count f ≤ f.size ∧ f.size < 2^63 ∧
  half f 58 = 64 ∧ 0 < half f 60 ∧ half f 62 < half f 60 ∧
  quad f 40 + 64 * half f 60 = f.size)

private def segments (f : Proc.File) : Bool :=
  let h := ph f 0
  let t := text f
  let r := constants f
  let w := writable f
  let n := if count f = 7 then 4 else 3
  let note := fun kind => Segment.mk kind 4 (r.off + r.filesz - 48)
    (r.stop - 48) (r.stop - 48) 48 48 8
  h.valid f 4 && h.off == 0 && h.base == 0x400000 + t.off - 4096 &&
  h.filesz == 64 + 56 * count f && h.filesz == h.memsz && h.stop ≤ t.base &&
  t.valid f 5 && t.off == t.align && t.base == 0x400000 + t.off && 0 < t.filesz &&
  r.valid f 4 && r.base == 0x400000 + r.off && r.off % 4096 == 0 &&
  t.off + t.filesz ≤ r.off && 48 ≤ r.filesz && r.filesz % 8 == 0 &&
  r.off + r.filesz ≤ quad f 40 &&
  (count f == 6 || (count f == 7 && w.valid f 6 && w.filesz == 0 &&
    w.off == 4096 && 0 < w.memsz)) &&
  ph f n == note 4 && ph f (n+1) == note 0x6474e553 &&
  ph f (n+2) == ⟨0x6474e551,6,0,0,0,0,0,16⟩

def layout (f : Proc.File) := header f = true ∧ segments f = true ∧
  ((text f).base ≤ entry f ∧ entry f < (text f).stop) ∧ (text f).flags = 5 ∧
  (text f).off + (text f).filesz ≤ f.size ∧
  (text f).filesz = (text f).memsz ∧ (constants f).filesz = (constants f).memsz ∧
  (text f).stop ≤ (constants f).base ∧ (constants f).stop ≤ (writable f).base

instance (f : Proc.File) : Decidable (layout f) := by unfold layout; infer_instance

def accept (f : Proc.File) : Bool := decide (layout f)

variable {f : Proc.File}

theorem executable (ok : accept f = true) {p : Nat}
    (lo : (code f).start ≤ p) (hi : p < (code f).limit) :
    ((code f).start ≤ entry f ∧ entry f < (code f).limit) ∧ (text f).flags = 5 ∧
    (text f).off + (p - (text f).base) < f.size := by
  obtain ⟨_,_,e,x,b,s,_⟩ := (of_decide_eq_true ok : layout f)
  change (text f).base ≤ p at lo
  change p < (text f).base + (text f).memsz at hi
  exact ⟨e,x,by omega⟩

theorem disjoint (ok : accept f = true) : (text f).stop ≤ (writable f).base := by
  obtain ⟨_,_,_,_,_,_,_,a,b⟩ := (of_decide_eq_true ok : layout f)
  unfold Segment.stop at b
  omega

theorem loaded (ok : accept f = true) (before : Nat → Nat) :
    view f (load f before) = code f := by
  have d := disjoint ok
  obtain ⟨_,_,_,_,_,e,_,a,_⟩ := (of_decide_eq_true ok : layout f)
  simp only [code, view, Proc.Code.mk.injEq, true_and]
  funext p
  split
  · unfold load Segment.map
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_left]
    unfold Segment.stop at *
    omega
  · rfl

/-- Compare the entire supplied array, including any terminating NUL. -/
def ro (f : Proc.File) (addr : Nat) (xs : Array UInt8) : Bool :=
  accept f && (constants f).flags == 4 && (constants f).base ≤ addr && addr + xs.size ≤ (constants f).stop &&
  (List.range xs.size).all fun i =>
    (constants f).byte f (addr+i) == (xs[i]?.getD 0).toNat

def space (f : Proc.File) (addr bytes : Nat) : Bool :=
  accept f && (writable f).flags == 6 && addr % 4096 == 0 && 0 < bytes &&
  (writable f).base + (writable f).filesz ≤ addr && addr + bytes ≤ (writable f).stop

theorem ro_sound {addr xs} (ok : ro f addr xs = true) (before : Nat → Nat)
    {i : Nat} (hi : i < xs.size) :
    load f before (addr+i) = xs[i].toNat ∧ addr+i < (writable f).base ∧
    (constants f).flags = 4 := by
  simp only [ro, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range, beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨acc,flags⟩,l⟩,u⟩,eq⟩ := ok
  obtain ⟨_,_,_,_,_,_,e,_,d⟩ := (of_decide_eq_true acc : layout f)
  refine ⟨?_, by omega, flags⟩
  unfold load Segment.map
  rw [ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_left]
  · simpa [hi] using eq i hi
  · unfold Segment.stop at u
    omega

theorem space_sound {addr bytes} (ok : space f addr bytes = true) (before : Nat → Nat)
    {i : Nat} (hi : i < bytes) :
    load f before (addr+i) = 0 ∧ addr % 4096 = 0 ∧ (writable f).flags = 6 ∧
    (text f).stop ≤ addr+i ∧ (writable f).base ≤ addr+i ∧ addr+i < (writable f).stop := by
  simp only [space, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨acc,flags⟩,al⟩,_⟩,l⟩,u⟩ := ok
  have d := disjoint acc
  refine ⟨?_, al, flags, by omega, by omega, by omega⟩
  unfold load Segment.map
  rw [ite_eq_left (by omega), ite_eq_right (by omega)]

end FormLang.Machine.ExecFile
