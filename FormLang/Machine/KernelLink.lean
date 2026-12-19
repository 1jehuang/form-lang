import FormLang.Machine.Kernel
import FormLang.Machine.SourceOrder
import FormLang.Machine.OnlyFault

namespace FormLang.Machine.Kernel
open Proc Observable

variable {i : Inputs} {f : File} {k : Image} {t : Site}

theorem Image.lower (k : Image) : 0x100000 < k.raw.base := by
  unfold Raw.base
  split <;> decide

/-- A byte can be traced back to a single translated site and a resolved
source operation, even for backward branches and split call results. -/
def Covers (f : File) (k : Image) (a : Nat) : Prop :=
  ∃ s ∈ k.sites, s.pc ≤ a ∧ a < s.fall ∧
    (∀ t ∈ k.sites, t.pc ≤ a → a < t.fall → t = s) ∧
    (∃ b ∈ k.program.rows, Linked k.program.layout b s) ∧
    (∀ before u, Option.Rel Agrees
      (Proc.run (codeView f (BootElf.load f before)) s.cost s.pc u)
      (s.stmt.eval s.fall u.f u.r)) ∧
    (∀ before r, LoadedText.Tables r (BootEntryCode.dwords (BootElf.load f before)) →
      LoadedText.AtByte f before r a)

theorem Certified.covered (h : Certified i f k) {a : Nat}
    (lo : k.raw.base ≤ a) (hi : a < 0x100000 + BootElf.textSize f) : Covers f k a := by
  obtain ⟨s,m,p,q,u⟩ := Proc.covered h.translated lo hi
  exact ⟨s,m,p,q,u,Relocate.blocks_mem h.relocate m,fun _ _ => linked h.elf h.translated m _,
    fun _ _ r => LoadedText.linkedByte h.elf r (Nat.le_of_lt k.lower) h.translated m p q⟩

theorem Certified.no_overlap (h : Certified i f k) {s : Site} (m : s ∈ k.sites)
    (o : Primitives.Op) (present : o.present k.raw) : o.pc k.raw < s.pc :=
  Nat.lt_of_lt_of_le (Primitives.Op.pc_lt_base present) (range_of_chain h.translated m).1

theorem Certified.same (h : Certified i f k) {s : Site} (ms : s ∈ k.sites)
    (mt : t ∈ k.sites) (p : t.pc = s.pc) : t = s := by
  obtain ⟨l,b,u⟩ := range_of_chain h.translated ms
  have lt := (range_of_chain h.translated mt).2.1
  obtain ⟨z,_,_,_,one,_⟩ := h.covered l (Nat.lt_of_lt_of_le b u)
  exact (one t mt (Nat.le_of_eq p) (p ▸ lt)).trans (one s ms (Nat.le_refl _) b).symm

theorem Certified.bounds (h : Certified i f k) (m : t ∈ k.sites) :
    0x100000 < t.pc ∧ t.pc < t.fall ∧ t.fall < 2^64 := by
  have a := k.lower
  have b := (BootElf.checked h.elf).2.2.2.1
  obtain ⟨l,p,q⟩ := range_of_chain h.translated m
  change t.fall ≤ 0x100000 + BootElf.textSize f at q
  omega

theorem Certified.tables (h : Certified i f k) : BootTables.accept f = true := by
  have a := h.long
  simp only [BootLong.accept,Bool.and_eq_true] at a
  exact a.1.1.1.1.1.1

def Entry (k : Image) (name : String) (pc : Nat) : Prop :=
  ∃ s ∈ k.sites, s.owner = name ∧ s.pc = pc ∧ ∃ n, s.stmt = .enter 1 n

theorem entry_of_any {name p} (a : k.sites.any (entry · name p) = true) : Entry k name p := by
  obtain ⟨s,m,e⟩ := List.any_eq_true.mp a
  simp only [entry,Bool.and_eq_true,beq_iff_eq] at e
  refine ⟨s,m,e.1.1,e.1.2,?_⟩
  have a := e.2
  split at a
  · exact ⟨_,by assumption⟩
  · contradiction

theorem Certified.roots (h : Certified i f k) :
    Entry k "kernelStart" k.start ∧ Entry k "kernelTrap" k.trap :=
  ⟨entry_of_any h.start,entry_of_any h.trap⟩

theorem Certified.noShadow (h : Certified i f k) {n a b} (trusted : (n,a) ∈ i.trusted) :
    (n,b) ∉ i.ordinary := Inputs.noShadow (SourceOrder.prepareLink_ok h.sources).1 trusted

/-- No executions need to be supplied to relate every byte of the accepted
ordinary interval to its source operation, or to ensure entry availability. -/
theorem binding (ok : check i f = .ok k) :
    BootElf.entry f = 0x10000c ∧ Entry k "kernelStart" k.start ∧ Entry k "kernelTrap" k.trap ∧
    Relocate.List.Forall₂ (Linked k.program.layout) k.program.rows k.sites ∧
    (∀ a, k.raw.base ≤ a → a < 0x100000 + BootElf.textSize f → Covers f k a) ∧
    (∀ n a b, (n,a) ∈ i.trusted → (n,b) ∉ i.ordinary) := by
  have h := certified ok
  exact ⟨BootElf.entry_eq h.elf,h.roots.1,h.roots.2,Relocate.blocks_ok h.relocate,
    fun _ => h.covered,fun _ _ _ => h.noShadow⟩

end FormLang.Machine.Kernel
