import FormLang.Architecture.ServiceResidentRenewEnding

namespace FormLang.Architecture.ServiceResidentWitnessElf.Renew
open Backend.X64
open ServicePilotWirePoll (Status)
open Enroll (S Core machine point)
open Packet (Code)
open Sys.KResident (putLE Entry)
open Sys.KResident (play)
open Sys.KReady.Progress (maskOrder_perm maskFlag_ne)

theorem nonempty {h s b} (p : Sys.KResident.Batch.Valid h s b) : (play s b).entries ≠ [] := by
  intro empty
  have frames := Sys.KResident.play_frames s b
  rw [empty, List.map_nil, Sys.KResident.Batch.frames, Sys.KResident.Batch.order] at frames
  have member := (maskOrder_perm s.cursor b.mask).mem_iff.mpr
    (List.mem_filter.mpr ⟨List.mem_range.mpr ((Nat.log2_lt p.nonempty).mpr p.maskFits),
      bne_iff_ne.mpr (maskFlag_ne.mpr (Nat.testBit_log2 p.nonempty))⟩)
  rw [List.map_eq_nil_iff.mp frames.symm] at member
  exact List.not_mem_nil member

#print axioms nonempty
end FormLang.Architecture.ServiceResidentWitnessElf.Renew
