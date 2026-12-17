import FormLang.Architecture.ServiceResidentRefillDefs
import FormLang.Architecture.ServiceResidentRefillOrder
import FormLang.Architecture.ServiceResidentRefillKeep

namespace FormLang.Architecture.ServiceResidentWitnessElf.Refill
open Backend.X64
open ServicePilotWirePoll (Status)
open Enroll (S Core machine point)
open Packet (Code)
open Sys.KResident (Header Batch Entry)
open Sys.KReady.Progress (Call Round)
open ServicePilotLiveDecode (bytes)

variable {ram : BootByteWalk.Bytes} {origin : XSt} {h : Header}
variable {i count : Nat} {bank : Sys.KService.Bank} {s y v : S}
variable {u w : Status} {b : Batch} {m j k : Nat}
open Sys.KReady.Progress (maskOrder)

theorem Loaded.pick (p : Loaded ram origin h i count bank s u w b j y v) :
    ∃ c : Call, ∃ tail : List Nat, ∃ chosen, maskOrder i b.mask = c.owner :: tail ∧
      c.owner ∈ Sys.KResident.owners h.enabled ∧ 1 ≤ c.probes ∧ c.probes ≤ 16 ∧ c.owner = (i+c.probes)%16 ∧
      Advance.Chosen (machine y) chosen b.mask c ∧
      Submit.translated (machine y) (machine v) = Scheduler.enter .probe (machine y) ∧
      ∃ a z, Sys.KReady.X64.Native (Submit.translated (machine y) (machine v)) z a c.cost (22+16*c.probes) ∧
        z.m.mem (z.r RSP) = 0x11e550 ∧ chosen = Scheduler.takeFlag (exec1 .ret z) := by
  have mask : Sys.KReady.Progress.BatchMask b.mask := by
    rw [p.input.2.1]
    exact ⟨p.start.nonempty, p.start.fit⟩
  obtain ⟨c, tail, head, inv, hit, lo, hi, owner⟩ := Refill.order p.start.cursor mask
  obtain ⟨_, _, _, _, _, _, _, code, _⟩ := p.start.keep p.scan.front
  obtain ⟨chosen, sel⟩ := Advance.selected (x := machine y) code p.rows.sp p.active inv hit
  refine ⟨c, tail, chosen, head, ?_, lo, hi, owner, sel, ?_⟩
  · have mem : c.owner ∈ maskOrder i b.mask := by rw [head]; exact List.mem_cons_self
    obtain ⟨bound, bit⟩ := (Sys.KReady.Progress.maskOrder_mem p.start.cursor).mp mem
    have enabled := congrArg (fun m => m.testBit c.owner) p.input.1.subset
    simp [Nat.testBit_and, bit] at enabled
    exact List.mem_filter.mpr ⟨List.mem_range.mpr bound,
      bne_iff_ne.mpr (Sys.KReady.Progress.maskFlag_ne.mpr enabled)⟩
  · obtain ⟨core, ax, dx, z, f, sp, rfl, rfl⟩ := p.scan.link
    exact Submit.native sp sel.pick

#print axioms Loaded.pick

end FormLang.Architecture.ServiceResidentWitnessElf.Refill
