import FormLang.FramePilot
import FormLang.Surface

namespace FormLang.X86CopyFn
open FramePilot (Mem)

/-- Normal data memory under the machine assumptions of `FramePilot.execute`. -/
structure State where
  mem : Mem
  src : Nat
  dst : Nat
  srcRange : src + 4096 ≤ 2^64
  dstRange : dst + 4096 ≤ 2^64
  disjoint : src + 4096 ≤ dst ∨ dst + 4096 ≤ src

def prefixMem (s : State) (n a : Nat) : UInt8 :=
  if s.dst ≤ a ∧ a < s.dst+n then s.mem (s.src+(a-s.dst)) else s.mem a

/-- Competitors can copy any prefix of the frame, branch on memory, or repeat. -/
def iface : Iface Unit where
  St := State
  Op := Fin 4097
  step n s := ({ s with mem := prefixMem s n.val }, ⟨fun _ => n.val⟩)

def spec (s t : State) : Prop := t.dst = s.dst ∧ ∀ a, t.mem a = prefixMem s 4096 a

private def lastByte (s : State) := s.mem (s.dst+4095)
private def Preserves (f : State → State × Cost Unit) := ∀ s,
  (f s).2.get () < 4096 → lastByte (f s).1 = lastByte s

private theorem compose {f g} (hf : Preserves f) (hg : Preserves g) : Preserves (seqC f g) := by
  intro s h
  change (f s).2.get () + (g (f s).1).2.get () < 4096 at h
  exact (hg _ (by omega)).trans (hf _ (by omega))

private theorem preserves (p : Prog iface.Op iface.St) : Preserves (exec iface.step p) := by
  induction p with
  | op n =>
    intro s h
    change n.val < 4096 at h
    change (if s.dst ≤ s.dst+4095 ∧ s.dst+4095 < s.dst+n.val then _ else _) = _
    rw [ite_eq_right (by omega)]
    rfl
  | skip => exact fun _ _ => rfl
  | seq _ _ hp hq => exact compose hp hq
  | ite c p q hp hq => intro s; simp only [exec]; split <;> first | apply hp | apply hq
  | rep n p hp =>
    induction n with
    | zero => exact fun _ _ => rfl
    | succ n ih => exact compose hp ih

def bound (s : State) : Cost Unit := ⟨fun _ =>
  if s.mem (s.src+4095) = lastByte s then 0 else 4096⟩

private theorem valid : LowerBound iface spec bound := by
  intro p meets s u
  cases u
  change (if _ then 0 else 4096) ≤ _
  split
  · exact Nat.zero_le _
  · rename_i differs
    apply Nat.le_of_not_gt
    intro cheap
    have same := preserves p s cheap
    change (post iface p s).mem ((post iface p s).dst+4095) = lastByte s at same
    rw [(meets s).1] at same
    have copied := (meets s).2 (s.dst+4095)
    simp [prefixMem, show s.dst+4095 < s.dst+4096 by omega] at copied
    exact differs (copied.symm.trans same)

/-- Little-endian MOV ECX immediate shared by instruction lowering and encoding. -/
structure Kernel where
  a : UInt8
  b : UInt8
  c : UInt8
  e : UInt8

def Kernel.count (k : Kernel) := k.a.toNat + 256*k.b.toNat + 65536*k.c.toNat + 16777216*k.e.toNat

def Kernel.bytes (k : Kernel) : List UInt8 := [0xb9,k.a,k.b,k.c,k.e,0xf3,0xa4,0xc3]

def Kernel.check (k : Kernel) (h : k.count = 4096) : FnEvidence iface where
  body := .op ⟨k.count, by omega⟩
  spec := spec
  costFn := fun _ => ⟨fun _ => 4096⟩
  lowerBound := bound
  spec_ok := by intro s; refine ⟨rfl, ?_⟩; intro a; change prefixMem s k.count a = _; rw [h]
  cost_exact := by intro s; ext u; exact h
  lb_valid := valid

def frame : Kernel := ⟨0,16,0,0⟩
def checked : FnEvidence iface := frame.check rfl
def certifiedBytes := frame.bytes

theorem linked (s : State) : FramePilot.execute certifiedBytes s.mem s.src s.dst =
    some (post iface checked.body s).mem :=
  FramePilot.linked_copy _ rfl _ _ _ s.srcRange s.dstRange s.disjoint

end FormLang.X86CopyFn
