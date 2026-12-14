import FormLang.Architecture.ServicePilotFrame
import FormLang.Backend.X64ShippedPaired

/-! Local byte gate, not paired image admission. The ELF layout check must
separately place the slice at the expected supervisor virtual address.
The setup prefix is pinned, not interpreted by BootRestore.execute. -/
namespace FormLang.Architecture.ServicePilotRestore
open Backend.X64 Backend.X64ShippedAccept Backend.X64ShippedPaired
open ServicePilotFrame
open Sys.X86Trap (St canonical)

def check (b : ByteArray) : Bool :=
  b.extract 0x1337 0x135c == PairedImage.resumeSetup &&
  b.extract 0x135c 0x1383 == PairedImage.restoreBytes

def accept (b : ByteArray) := check b && Sys.KBootPages.accept b

/-- Both user roots exclude the region containing the pilot stack, mailbox
and controller text. Static layout must locate them inside that region.
This covers modeled successful walks, not stale translations or DMA. -/
theorem protected_region {b : ByteArray} (h : accept b) (t : Sys.KBootPages.Tenant)
    (k : Sys.KBootPages.Access) (v p : Nat)
    (w : Sys.KBootPages.Walk b (Sys.KBootPages.jobCR3 b t / 4096) k v p) :
    ¬ (0x117000 ≤ p ∧ p < 0x200000) := by
  simp only [accept, Sys.KBootPages.accept, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at h
  rw [h.2.2 t (by cases t <;> simp), Nat.mul_div_cancel _ (by decide)] at w
  have region := Sys.KBootPages.confinement h.2.1 t k v p w
  cases t <;> simp [Sys.KBootPages.privateByte,Sys.KBootPages.root] at region <;> omega

theorem sites {b : ByteArray} (h : check b) :
    b.extract 0x1337 0x135c = PairedImage.resumeSetup ∧
    b.extract 0x135c 0x1383 = PairedImage.restoreBytes := by simpa [check] using h

theorem returns {b : ByteArray} (h : check b) (x : XSt) (q : Request)
    (scratch : St) (ip : canonical (entry q)) :
    ∃ u, BootRestore.execute b (BootRestore.view (build x q) false scratch) = some u ∧
      Initial q u := by
  exact restore staged_paired (sites h).2 x q scratch ip

end FormLang.Architecture.ServicePilotRestore
