import FormLang.Architecture.ServiceResidentFenceDeviceRun

namespace FormLang.Architecture.ServiceResidentWitnessElf.Fence
open Backend.X64
open Enroll (S machine)
open Sys.KResident (Header Batch Entry)
open Sys.KService (Bank)
open Sys.KServiceSession (Frame)
open ServicePilotWirePoll (Status)
open ServicePilotLiveDecode (bytes)
open ServiceResidentDma (reserved)
open ServiceResidentBus (Pulse ticks)
open ServiceResidentWipe
open Circulate (Row End Boundary BatchRun Attempt Chain)
open Roundtrip (Port Turn Session Leg Result Admit Arrive)
open Repeat (Channels)
open Resume (Work Report)
open Hardware.ServiceDma (Reply Request run)
open BootByteWalk (word)
open Sys.KBootPages (Tenant root)
open ServiceResidentPages (arena job)

variable {ram : BootByteWalk.Bytes} {q : List Pulse}

theorem clear_after {rs mem} (c : Probes ram q rs mem) (z : Cleared mem)
    (zs : List (Request reserved)) : Cleared (run zs mem).1 := by
  have keep {a n} (old : Zero mem a n) (inside : ∀ i, i < n → reserved (a+i)) :
      Zero (run zs mem).1 a n := fun i hi =>
    ((c.test zs).2.2 _ (inside i hi)).trans (old i hi)
  have keepWord {a} (old : word mem a = 0) (inside : ∀ p, a ≤ p → p < a+8 → reserved p) :
      word (run zs mem).1 a = 0 := by
    simp only [word, zero_iff] at old ⊢
    intro p lo hi
    exact ((c.test zs).2.2 p (inside p lo hi)).trans (old p lo hi)
  refine ⟨keepWord z.current ?_, keepWord z.next ?_, keepWord z.rsp0 ?_,
    keep z.scheduler ?_, fun t => keep (z.arenas t) ?_, fun t => keepWord (z.tokens t) ?_,
    fun t => keep (z.jobs t) ?_, keep z.caller ?_, keep z.tickets ?_,
    fun i hi => keep (z.bank i hi) ?_, keep z.staging ?_,
    fun i hi => keep (z.slots i hi) ?_, keep z.storage ?_⟩
  all_goals
    intros
    unfold reserved
    first | omega | (cases ‹Tenant› <;> simp only [arena, job, root] at * <;> omega)

#print axioms clear_after

end FormLang.Architecture.ServiceResidentWitnessElf.Fence
