import FormLang.Architecture.ServicePilotOnlyB

/-! Tenant B restored GPRs from pilot-only checks (mirror of
`ServicePilotOnly.ready` for tenant A).

Under `ServicePilotOnly.check b` (no `ServiceCapstone`, no `PairedImage.accept`):
* `restored_raw`: for any raw memory satisfying `LoadedB` and whose frame slot 18
  has RPL 3, the B path with GPR restore succeeds, B is `Ready`, and every
  restored GPR equals the saved frame word `raw (frame true + 8*slot)`; the same
  over `restoreXB` and `restoreLB`. No premise on slot 17 or on RAX.
* `ready`: over `buildB x q` (the B frame fixture) with `LoadedX b x`, all
  loader frame-slot premises are discharged: slot 18 = 0x23, so `cs` is free,
  and every restored GPR equals `argB q r`.
* `ready_token`: the same through `pathT` with `rax = token true`.

Remaining premises: `LoadedX b x` (table cells and B record word of `x` agree
with `byteImageMem b`, `loadedX_cold` for the cold image), `q.count ≤ 256`,
and for `ready_token` RAX = `token true`. Slot 17 = 0x200002 is *not* derivable
from image bytes: it is `entry q` written by the frame fixture, not a byte of `b`. -/
namespace FormLang.Architecture.ServicePilotOnlyBRestore
open Backend.X64 X86 Sys.KBootPages BootCacheLive BootCacheWalk ServicePilotTlb
  ServicePilotFrame ServicePilotIretLink ServicePilotTableBridge ServicePilotGprRestore
  ServicePilotTenantB ServicePilotOnlyB
open BootPair (token)
open BootInterrupt (regs frame)

/-- Saved-word view of the B frame. -/
def saved (raw : Nat → Nat) (k : Nat) : Nat := raw (frame true + 8*k)

/-- Frame slot popped into GPR `g` (RAX is pushed first, so popped last). -/
def slotOf (g : Nat) : Nat := 14 - regs.idxOf g

/-- Every restored GPR is its saved frame word. -/
theorem popped_saved (raw : Nat → Nat) (f : Nat → Nat) (g : Nat) (hg : g ∈ regs) :
    popAt raw (frame true) regs.reverse 0 f g = saved raw (slotOf g) := by
  rw [popAt_eq _ _ (saved raw) 22 (fun _ _ => rfl) _ _ _ (by decide)]
  rw [ServicePilotGprRestore.mem] at hg
  simp only [ServicePilotGprRestore.mem, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.cons_append, popW, upd]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

/-- Restored GPRs equal saved frame words, for any loaded raw memory with an
RPL-3 CS slot. No slot-17 or RAX premise. -/
theorem restored_raw {b : ByteArray} (ok : ServicePilotOnly.check b = true) {raw : Nat → Nat}
    (l : LoadedB b raw) (cs : raw (frame true + 8*18) % 4 = 3) (r : Nat) :
    let k := ServicePilotReadyDerive.supervisor b raw .b
    ∃ s u, restorePathB b raw k = some (s, u) ∧ restoreXB b raw k = some (s, u) ∧
      restoreLB b raw r k = some (s, u) ∧ Ready b .b s ∧ s.cr3 = jobCR3 b .b ∧
      s.cpl = 3 ∧ s.mem = k.mem ∧ u = ⟨saved raw 17, saved raw 18, saved raw 19,
        saved raw 20, saved raw 21⟩ ∧
      (∀ g ∈ regs, s.reg g = saved raw (slotOf g)) := by
  intro k
  have pages := ServicePilotOnly.pages ok
  have bytes := byteTablesB l
  obtain ⟨s, u, h, rd, c, lv, m, hu⟩ := ServicePilotOnlyB.path_readyB ok raw k (saved raw)
    (l.2.trans (record_rootB b)) (fun _ _ _ => rfl) cs
    (ServicePilotReadyClose.supervisor_tables bytes .b)
    (ServicePilotReadyClose.supervisor_noGlobal _ .b)
  have hp : restorePathB b raw k =
      some ({s with reg := popAt raw (frame true) regs.reverse 0 s.reg}, u) := by
    simp only [restorePathB, h, Option.map_some]
  exact ⟨_, u, hp, (restoreXB_eq pages raw k).trans hp,
    (restoreLB_eq pages bytes r k).trans hp, ready_withReg rd _, c, lv, m, hu,
    popped_saved raw s.reg⟩

/-- Loader facts on the pre-frame memory `x`. -/
def LoadedX (b : ByteArray) (x : XSt) : Prop := LoadedB b x.m.mem

theorem loadedX_cold (b : ByteArray) (x : XSt) (h : x.m.mem = byteImageMem b) : LoadedX b x := by
  unfold LoadedX; rw [h]; exact loadedB_cold b

/-- The B frame fixture preserves the loader facts. -/
theorem loaded_buildB {b : ByteArray} {x : XSt} (l : LoadedX b x) (q : Request)
    (small : q.count ≤ 256) : LoadedB b (buildB x q).m.mem :=
  ⟨fun a c => (buildB_frame x q small a (by
      have := ServicePilotTableRun.cell_range c; omega)).trans (l.1 a c),
   (buildB_frame x q small _ (by
      have : token true = 0x113000 := rfl; omega)).trans l.2⟩

/-- Tenant B `Ready` over `buildB x q` with all 15 GPRs restored to `argB q`
(B mirror of `ServicePilotOnly.ready`/`ready_phys`/`ready_live`). -/
theorem ready {b : ByteArray} (ok : ServicePilotOnly.check b = true) {x : XSt}
    (l : LoadedX b x) (q : Request) (small : q.count ≤ 256) (r : Nat) :
    let raw := (buildB x q).m.mem
    let k := ServicePilotReadyDerive.supervisor b raw .b
    ∃ s u, restorePathB b raw k = some (s, u) ∧ restoreXB b raw k = some (s, u) ∧
      restoreLB b raw r k = some (s, u) ∧ Ready b .b s ∧ s.cr3 = jobCR3 b .b ∧
      s.cpl = 3 ∧ s.mem = k.mem ∧ u = ⟨entry q, 0x23, 0x202, 0x205000, 0x1b⟩ ∧
      (∀ g ∈ regs, s.reg g = saved raw (slotOf g)) ∧
      (∀ g ∈ regs, s.reg g = argB q g) ∧
      s.reg 7 = q.tag ∧ s.reg 6 = Placement.dataVA .b / 8 ∧ s.reg 2 = q.count ∧
      s.reg 1 = q.count := by
  intro raw k
  have sl : ∀ i, i < 22 → (buildB x q).m.mem (frame true + 8*i) = wordB q i := fun i hi => buildB_slots x q i hi
  obtain ⟨s, u, h1, h2, h3, rd, c, lv, m, hu, sv⟩ := restored_raw ok (loaded_buildB l q small)
    (by rw [buildB_slots x q 18 (by omega)]; simp [wordB, ServicePilotFrame.word]) r
  have g := fun g hg => (sv g hg).trans
    ((popped_saved raw (fun _ => 0) g hg).symm.trans (poppedB raw q sl _ g hg))
  refine ⟨s, u, h1, h2, h3, rd, c, lv, m, ?_, sv, g, ?_, ?_, ?_, ?_⟩
  · rw [hu]; simp only [saved, sl 17 (by omega), sl 18 (by omega), sl 19 (by omega),
      sl 20 (by omega), sl 21 (by omega)]; simp [wordB, ServicePilotFrame.word]
  all_goals
    simp only [g 7 (by rw [ServicePilotGprRestore.mem]; simp),
      g 6 (by rw [ServicePilotGprRestore.mem]; simp), g 2 (by rw [ServicePilotGprRestore.mem]; simp),
      g 1 (by rw [ServicePilotGprRestore.mem]; simp), argB, arg]
    simp

/-- `ready` through `pathT` with RAX = B token. -/
theorem ready_token {b : ByteArray} (ok : ServicePilotOnly.check b = true) {x : XSt}
    (l : LoadedX b x) (q : Request) (small : q.count ≤ 256) {rax : Nat} (sel : rax = token true) :
    let raw := (buildB x q).m.mem
    let k := ServicePilotReadyDerive.supervisor b raw .b
    ∃ s u, pathT b rax raw k = some (s, u) ∧ Ready b .b s ∧ s.cr3 = jobCR3 b .b ∧ s.cpl = 3 ∧
      (restorePathB b raw k).map (fun su => ∀ g ∈ regs, su.1.reg g = argB q g) = some True := by
  intro raw k
  obtain ⟨s, u, h, rd, c, lv, -, -⟩ := ServicePilotOnlyB.path_readyB ok raw k (wordB q)
    ((loaded_buildB l q small).2.trans (record_rootB b)) (fun i _ hi => buildB_slots x q i hi)
    (by simp [wordB, ServicePilotFrame.word])
    (ServicePilotReadyClose.supervisor_tables (byteTablesB (loaded_buildB l q small)) .b)
    (ServicePilotReadyClose.supervisor_noGlobal _ .b)
  refine ⟨s, u, (ServicePilotTenantBPublish.pathT_token sel raw k).trans h, rd, c, lv, ?_⟩
  simp only [restorePathB, h, Option.map_some, Option.some.injEq, eq_iff_iff, iff_true]
  exact poppedB raw q (fun i hi => buildB_slots x q i hi) s.reg

end FormLang.Architecture.ServicePilotOnlyBRestore
