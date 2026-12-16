import FormLang.Architecture.ServiceResidentEnrollSpill
import FormLang.Architecture.ServiceResidentEnrollLive
import FormLang.Architecture.ServiceResidentEnrollScatter

namespace FormLang.Architecture.ServiceResidentWitnessElf.Enroll
open Backend.X64 Sys.KResident
open ServicePilotWirePoll (Status)

/-- Post-spill controller and callee invariants in the fixed 64-bit projection. -/
theorem banked {ram x p h} {c : Core} {y : XSt}
    (armed : Startup.Armed ram x) (set : Prime.Setup x p) (valid : Header.Valid h)
    (a : Active x p c) (rows : c.base = scatter y h.accounts)
    (empty : ∀ k, 0x11b800 ≤ k → k < 0x11b900 → y.m.mem k = 0)
    (word : y.m.mem 0x11b408 = h.nonce) (j ax cx dx : Nat) (z f : Bool) :
    let u := machine (point (spill c) 0x11e428 j ax cx dx z f)
    Controller.Live ram h.nonce 0 (bank h.accounts) [] u ∧
    Scheduler.Table u (Sys.Kernel.rec 15) 0 ∧ ServicePilotRecurring.counter u = 0 ∧
    Prologue.Saved x u := by
  intro u
  have bound : ∀ b ∈ h.accounts, b.1 < 16 := by
    intro b hb
    have id : b.1 ∈ owners h.enabled := valid.ids ▸ List.mem_map_of_mem hb
    exact List.mem_range.mp (List.mem_filter.mp id).1
  have held : Admission.Holds (bank h.accounts) u := by
    apply (scatter_bank valid y empty).transport
    intro k lo hi
    exact (spill_frame c k (by omega)).trans (congrArg (fun t : XSt => t.m.mem k) rows)
  have nonce : u.m.mem 0x11b408 = h.nonce := by
    change (spill c).base.m.mem 0x11b408 = _
    rw [spill_frame c _ (by decide), rows, scatter_frame y bound _ (by decide), word]
  obtain ⟨l, table, zero⟩ := live (y := u) set armed valid a.sp held nonce a.exterior
  exact ⟨l, table, zero, a.slots.transport (fun _ _ _ => rfl)⟩

#print axioms banked
end FormLang.Architecture.ServiceResidentWitnessElf.Enroll
