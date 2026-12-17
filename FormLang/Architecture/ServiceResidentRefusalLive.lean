import FormLang.Architecture.ServiceResidentRefusalExchange
import FormLang.Architecture.ServiceResidentRefusalEmit
import FormLang.Architecture.ServiceResidentRefusalRead
import FormLang.Architecture.ServiceResidentRefusalBack
import FormLang.Architecture.ServiceResidentRefusalSplit

namespace FormLang.Architecture.ServiceResidentWitnessElf.Refusal
open Backend.X64
open ServicePilotLiveDecode (bytes)
open ServicePilotWirePoll (Status)
open ServiceResidentWipe
open Sys.KResident (Entry)
open Packet (Code)
/-- From the failure PC to the actual OUT. Two instructions reach the
common epilogue, nine return, and 20523 complete the mapped wipe. -/
theorem Recovery.run_out {origin x st d i r out v}
    (a : Recovery origin x st d i r out v) (ie : Bool) (irq : Mask.Supply) :
    run origin ie st d irq 20534 (.fault i r out ⟨0x11e77c,x⟩) =
      some (.post (.scrub v (Done.last v false))) ∧
    Terminal (.post (.scrub v (Done.last v false))) := by
  obtain ⟨path,stop⟩ := Submit.cleanup (a.cleanup irq) ie
  exact ⟨link (back a.edge origin ie st d irq i r out) (post path),stop⟩

theorem sending {v st i out j ops t} (a : Transmit.Outcome v st i out j true ops t)
    (origin : XSt) (ie : Bool) (d : Status) (irq : Mask.Supply) (r : Nat) :
    run origin ie st d irq (Transmit.bill st i j true ops.length) (start v i r out) =
      some (ack (Echo.initial (Transmit.machine t) t.reads r t.sent)) := by
  have h := emit a.path origin ie d irq r
  have enter : send r t = .ack (Echo.initial (Transmit.machine t) t.reads r t.sent) := by
    simp [send, a.pc]
  rw [enter] at h
  exact h

/-- The same decoder is used at every cut. Neither handoff advances the
clock or reinstalls RAM. A successful attempt stops before NEXT or the
next probe; both kinds of refusal continue through the actual wipe. -/
theorem Exchange.execute {origin v st d i r out n z} (a : Exchange origin v st d i r out n z)
    (ie : Bool) (irq : Mask.Supply) :
    run origin ie st d irq n (start v i r out) = some z ∧ Terminal z := by
  cases a with
  | short tx a =>
    have p := emit tx.path origin ie d irq r
    simp only [send,tx.pc,Bool.false_eq_true,↓reduceIte] at p
    obtain ⟨path,stop⟩ := a.run_out ie irq
    exact ⟨link p path,stop⟩
  | refused tx rx a =>
    have p := link (sending tx origin ie d irq r) (read rx.path origin ie irq)
    have pc : _ = 0x11e77c := rx.pc
    simp only [ack,pc,↓reduceIte] at p
    obtain ⟨path,stop⟩ := a.run_out ie irq
    exact ⟨link p path,stop⟩
  | accepted tx rx =>
    have p := link (sending tx origin ie d irq r) (read rx.path origin ie irq)
    have pc := rx.pc
    have good : _ ≠ 0x11e77c := pc ▸ (mt (Echo.target_fail _ true).mp (by decide))
    rw [ack,ite_eq_right good] at p
    exact ⟨p,rx.stop.resolve_left good⟩

#print axioms Recovery.run_out
#print axioms sending
#print axioms Exchange.execute

end FormLang.Architecture.ServiceResidentWitnessElf.Refusal
