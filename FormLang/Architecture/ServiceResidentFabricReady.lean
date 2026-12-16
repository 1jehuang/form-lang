import FormLang.Architecture.ServiceResidentFabricSwitch
import FormLang.Architecture.ServiceResidentEnrollExecute
import FormLang.Architecture.ServiceResidentTerminal

namespace FormLang.Architecture.ServiceResidentWitnessElf.Enroll.Fabric
open Backend.X64
open ServicePilotWirePoll (Status)
open ServiceResidentWipe ServiceResidentBus
open BootByteWalk (Bytes)
open Nonce.Shared (backing fill blend)

/-- Read the walker's actual aligned words, retaining its A/D marks. -/
theorem tables {m : Bytes} (ok : ServiceResidentPages.Ready resident m) (x : XSt) :
    ServicePilotTableBridge.ByteTables resident (backing m x).m.mem := by
  intro t l hl i hi
  have live := ok.tables t l hl i hi
  rw [BootCacheWalk.tableWordView_interprets _ t l hl i hi] at live
  let a := (Sys.KBootPages.root t + l)*4096 + 8*i
  have cell : ServicePilotDenied.TableByte t a := by
    unfold ServicePilotDenied.TableByte a
    omega
  have marked : ¬ (Safe a ∨ a % 8 ≠ 0) := by
    rintro (h | h)
    · exact h.2 t cell
    · unfold a at h; omega
  simp only [backing]
  rw [fill, ite_eq_right marked]
  exact live

theorem ready {m : Bytes} (ok : ServiceResidentPages.Ready resident m) {x : XSt}
    (r : ServiceResidentStage.Ready x) : ServiceResidentStage.Ready (backing m x) := by
  refine ⟨⟨tables ok x, ?_⟩, ?_, ?_, r.lo, r.hi, r.align⟩
  · exact (Nonce.Shared.fill_safe m x.m.mem _ (by decide)).trans r.source.root
  · exact (Nonce.Shared.fill_safe m x.m.mem _ (by decide)).trans r.peer
  · exact (Nonce.Shared.fill_safe m x.m.mem _ (by decide)).trans r.vector

#print axioms tables
#print axioms ready

end FormLang.Architecture.ServiceResidentWitnessElf.Enroll.Fabric
