import FormLang.Architecture.ServiceResidentSubmitMixed

namespace FormLang.Architecture.ServiceResidentWitnessElf.Submit
open Backend.X64
open ServicePilotWirePoll (Status)
open Sys.KResident hiding store
open Enroll (S Core machine point)
open ServiceResidentPacked (store write base place)
open ServiceResidentWipe ServiceResidentBus
open Enroll.Fabric (overlay)

variable {st d : Status} {s : S}

private theorem afterImage (ready : ServiceResidentPages.Ready resident (Prime.image s.base.m.mem))
    (a : ServiceResidentDma.Event) :
    let m := (ServiceResidentDma.run resident [a] (Prime.image s.base.m.mem)).1
    Prime.image (overlay m s).base.m.mem = m := by
  dsimp only
  rw [image]
  funext p
  unfold Nonce.Shared.blend
  split
  · next h => exact ((ServiceResidentDma.history ready [a]).2 p h.1 h.2).symm
  · rfl

private theorem externalFixed (ready : ServiceResidentPages.Ready resident (Prime.image s.base.m.mem))
    {q : List Pulse} (z : ticks q = 0)
    (empty : q = [] → overlay (Prime.image s.base.m.mem) s = s) :
    mixed st d q s = some (merge (ServiceResidentDma.run resident (events q) (Prime.image s.base.m.mem)) s) := by
  induction q generalizing s with
  | nil => simp only [mixed, events, ServiceResidentDma.run, merge, empty rfl]
  | cons a q ih =>
    cases a with
    | cpu => simp [ticks] at z
    | io a =>
      let m := (ServiceResidentDma.run resident [a] (Prime.image s.base.m.mem)).1
      have eq : Prime.image (overlay m s).base.m.mem = m := afterImage ready a
      have r : ServiceResidentPages.Ready resident (Prime.image (overlay m s).base.m.mem) := by
        rw [eq]
        exact (ServiceResidentDma.history ready [a]).1
      have tail := ih r z (fun _ => by rw [eq, twice])
      rw [eq] at tail
      rw [mixed, events, show a :: events q = [a] ++ events q from rfl, ServiceResidentDma.run_append]
      rw [tail]
      simp only [merge, Option.bind_eq_bind, Option.bind_some, twice]
      rfl

/-- With no events the original Nat-valued word map is retained verbatim.
The first event installs the byte projection, even when it emits no reply. -/
theorem externalOnly (ready : ServiceResidentPages.Ready resident (Prime.image s.base.m.mem))
    {q : List Pulse} (z : ticks q = 0) :
    mixed st d q s = some (if q.isEmpty then (s, []) else
      merge (ServiceResidentDma.run resident (events q) (Prime.image s.base.m.mem)) s) := by
  cases q with
  | nil => rfl
  | cons => exact externalFixed ready z (by simp)

theorem halted (ready : ServiceResidentPages.Ready resident (Prime.image s.base.m.mem))
    (e : stopped s.pc) (q : List Pulse) : mixed st d q s ≠ none ↔ ticks q = 0 := by
  induction q generalizing s with
  | nil => simp [mixed, ticks]
  | cons a q ih =>
    cases a with
    | cpu =>
      have h : step st d s = none := by unfold step; rw [ite_eq_left e]
      simp [mixed, h, ticks]
    | io a =>
      let m := (ServiceResidentDma.run resident [a] (Prime.image s.base.m.mem)).1
      have r : ServiceResidentPages.Ready resident (Prime.image (overlay m s).base.m.mem) := by
        rw [afterImage ready a]
        exact (ServiceResidentDma.history ready [a]).1
      rw [mixed, ticks, ← ih r e]
      cases mixed st d q (overlay m s) <;> simp

/-- The unconditional merge formula at the empty trace would require a
fixed point of the word-to-byte round trip, not just ready page tables. -/
theorem emptyMergeIff :
    mixed st d [] s = some (merge (ServiceResidentDma.run resident [] (Prime.image s.base.m.mem)) s) ↔
      overlay (Prime.image s.base.m.mem) s = s := by
  simp [mixed, merge, ServiceResidentDma.run, eq_comm]

#print axioms emptyMergeIff
#print axioms externalOnly
#print axioms halted
end FormLang.Architecture.ServiceResidentWitnessElf.Submit
