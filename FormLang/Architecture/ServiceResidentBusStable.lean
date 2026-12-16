import FormLang.Architecture.ServiceResidentBusFire
import FormLang.Architecture.ServiceResidentBusHistory
import FormLang.Architecture.ServiceResidentBusCover

/-! The full partial function factors through protected memory, not just its
successful paths. For failures the reverse implication uses a path in the
other memory. No address of an unexecuted read is inferred from a probe log. -/
namespace FormLang.Architecture.ServiceResidentBus
open BootByteWalk (Bytes)

open ServiceResidentWipe ServiceResidentWipe.Scrub
open ServiceResidentWitnessElf
open ServiceResidentWitnessElf renaming resident → elf
open ServicePilotLiveDecode (bytes)
open ServiceResidentPages (Ready)

variable {w : Backend.X64.XSt} {pc k : Nat} {c ie : Bool} {m n : Bytes} {f : Sense}

theorem Stable.path {s t j} (h : Stable m n) (p : Path (reader f m) s t j)
    (log : ∃ ys, (reads elf).reverse = ys ++ t.probes) : Path (reader f n) s t j := by
  induction p with
  | refl => exact .refl _
  | @step s u t op len j fe act rest ih =>
    refine .step fe (transfer act ?_) (ih log)
    obtain ⟨xs,eq⟩ := rest.histories.2.1
    intro a ha
    have hit : a ∈ t.probes := by rw [eq]; exact List.mem_append_right _ ha
    exact h.sample_eq f s.stores a (probed Return.wipeCode log hit)

/-- Standalone computation with an arbitrary initial byte image. -/
def cpu (w : Backend.X64.XSt) (pc : Nat) (ie : Bool) (f : Sense) (m : Bytes) (j : Nat) :=
  Scrub.run (ram m) (reader f m) j (start pc w.r w.zf w.df ie)

theorem Stable.move (p : Mapped w pc c k) (txt : Text m) (h : Stable m n)
    {j u} (ok : cpu w pc ie f m j = some u) : cpu w pc ie f n j = some u := by
  obtain ⟨path,stores,probes⟩ := coverAt p txt ok
  exact (h.path path probes).execute ((intact (text txt h) Return.wipeCode).smaller stores)

theorem Stable.cpu_eq (p : Mapped w pc c k) (h : Stable (bytes w) m)
    (ie : Bool) (f : Sense) (j : Nat) : cpu w pc ie f m j = cpu w pc ie f (bytes w) j := by
  apply option_ext
  intro u
  exact ⟨h.symm.move p (text p.text h), h.move p p.text⟩

#print axioms Stable.path
#print axioms Stable.move
#print axioms Stable.cpu_eq
end FormLang.Architecture.ServiceResidentBus
