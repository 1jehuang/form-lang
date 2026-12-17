import FormLang.Architecture.ServiceResidentBurstFetch
import FormLang.Architecture.ServiceResidentBurstPrivate

namespace FormLang.Architecture.ServiceResidentWitnessElf.Burst
open Backend.X64
open BootByteWalk (Bytes word)
open ServicePilotLiveDecode (bytes)
open ServiceResidentDma (reserved)
open BootCacheWalk (Ready)
open Sys.KBootPages (Tenant privateByte)
open X86 (MSt)
open Fence (Outside Alike Probes)
open Interrupt (Mark Line Change Track Cut Visit Observed Sound Located)
open Sys.KService (Request)
open Sys.X86Trap (St)
open ServicePilotInvokeSafety (SafeCall entryState attempt Checked Private)
open ServicePilotTickRound (Pattern)
open ServicePilotTickSwitch (Tick Switch)
open Preemption (Device Invocation Template Path Reference)
variable {ram : Bytes} {s : ServicePilotHistory.Setup} {q : Request} {u v v' : St}
  {c next z o out g x y t w x' : XSt} {dev : Device} {b n m k pc p i j budget : Nat}
  {tick d : Tick} {r : Pattern n}
variable {cl : SafeCall ram s c q next b u z o n} {a : Mark}
open ServicePilotLoadedText (decodeAt)
theorem access (m : Bytes) (loc : Located cl a) :
    (∃ op len, decodeAt (bytes (put m a.cpu)) a.pc = some (op,len) ∧
      0x200030 ≤ a.pc ∧ 0 < len ∧ a.pc+len ≤ 0x2001a2) ∧
    ∀ {op len}, decodeAt (bytes (put m a.cpu)) a.pc = some (op,len) →
      ∀ {wr v width}, attempt (put m a.cpu) op = some (wr,v,width) → Private (put m a.cpu) wr v width := by
  obtain ⟨⟨op, len, hit, lo, bounds⟩, safe⟩ := loc.access
  simp only [decode m a.cpu lo]
  refine ⟨⟨op, len, hit, lo, bounds⟩, ?_⟩
  intro instr size decoded wr v width tried
  apply preserve m loc.timer.ready
  apply safe decoded
  cases instr <;> exact tried

theorem inactive (m : Bytes) (loc : Located cl a) :
    ServicePilotTickPoint.Inactive (put m a.cpu) ∧
    (∀ tag, tag ≠ 0 → (put m a.cpu).m.tlb tag = fun _ => none) ∧
    (put m a.cpu).m.pkru = 0 := loc.cache

#print axioms access
#print axioms inactive
end FormLang.Architecture.ServiceResidentWitnessElf.Burst
