import FormLang.Architecture.ServiceResidentInterleaveView
import FormLang.Architecture.ServiceResidentInterleaveScrub
import FormLang.Architecture.ServiceResidentInterleaveInstall

namespace FormLang.Architecture.ServiceResidentWitnessElf.Done.Bus
open Backend.X64
open ServicePilotWirePoll (Status)
open ServiceResidentWipe ServiceResidentBus
open BootByteWalk (Bytes)
open Nonce.Shared (backing fill blend)
open Enroll (S Core machine point)
open Enroll.Fabric (overlay)

/-- The observed OUT latch, including refusals before the resident loop. -/
def output (x : XSt) : State → Option (Nat × Nat)
  | .before v => (v.cleaned x).bind (fun z => z.2.out)
  | .scrub _ w => w.out
  | .active _ => none

theorem output_install (x : XSt) (m : Bytes) (v : State) :
    output x (install m v) = output x v := by
  cases v with
  | active | scrub => rfl
  | before v =>
    cases v with
    | header | refusal => rfl
    | prior v =>
      cases v with
      | intake | refusal => rfl
      | prior v => cases v <;> rfl

private theorem refusal_full {w ie u} (a : Nonce.Wiping w ie u) (sent : u.out ≠ none) :
    Scrub.ram (ServicePilotLiveDecode.bytes w) u.stores =
      wipe resident (ServicePilotLiveDecode.bytes w) :=
  Clearing.full ⟨⟨false,a.map⟩,a.part⟩ sent

private theorem full {ram cpu plan x ie st d f v} (boot : Startup.Run ram cpu plan x)
    (path : Reached x ie st d f v) (sent : output x v ≠ none) :
    memory v = wipe resident (source v) := by
  cases path with
  | active => exact False.elim (sent rfl)
  | scrub _ a => exact a.full sent
  | before p =>
    cases Enroll.Fabric.reached boot p with
    | header => exact False.elim (sent rfl)
    | refusal _ a => have eq := refusal_full a sent; exact eq
    | prior _ r =>
      cases r with
      | setup | serial | intake => exact False.elim (sent rfl)
      | scrub _ a | refusal _ _ _ a => have eq := refusal_full a sent; exact eq

/-- At any observed OUT, the fixed resident projection retains exactly the
external history outside the wipe. -/
theorem Cut.cleared {ram cpu plan x ie st d f q u rs v} (c : Cut ram x ie st d f q u rs v)
    (boot : Startup.Run ram cpu plan x) (out : output x u ≠ none) :
    memory u = wipe resident (Nonce.Shared.traffic x q).1 ∧ Cleared (memory u) := by
  rw [c.state, output_install] at out
  have wiped := full boot c.frame.path out
  have ready : ServiceResidentPages.Ready resident (Prime.image x.m.mem) :=
    ready_frame c.frame.ready fun a off => (c.frame.fixed a off).symm
  suffices eq : memory u = wipe resident (Nonce.Shared.traffic x q).1 by
    rw [eq]
    exact ⟨rfl, ServiceResidentWipe.cleared Return.wipeCode _⟩
  rw [c.state, memory_install boot c.frame.path]
  funext a
  rw [ServiceResidentWipe.exact Return.wipeCode]
  unfold blend
  by_cases h : Written a
  · rw [ite_eq_left (safe_write h), wiped, ServiceResidentWipe.exact Return.wipeCode,
      ite_eq_left h, ite_eq_left h]
  rw [ite_eq_right h]
  split
  · next safe => exact (c.frame.fixed a h).trans (invariant ready (events q) a safe).symm
  · rfl

#print axioms output_install
#print axioms Cut.cleared

end FormLang.Architecture.ServiceResidentWitnessElf.Done.Bus
