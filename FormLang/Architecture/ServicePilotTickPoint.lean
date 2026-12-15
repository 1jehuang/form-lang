import FormLang.Architecture.ServicePilotTickReplay
import FormLang.Architecture.ServicePilotTickRebase
import FormLang.Architecture.ServicePilotTickExpire
import FormLang.Architecture.ServicePilotTickCuts

/-! A live point after at least one projected timer return. The reference
invocation fixes the interrupted instruction index, not the machine used
for the next fetch. Keep the latest restore snapshot for the next gate.
The page-walk cache is tracked separately from the TLB. -/
namespace FormLang.Architecture.ServicePilotTickPoint
open Backend.X64 Sys.KService
open BootByteWalk (Bytes)
open Sys.X86Trap (St)
open ServicePilotWitnessElf (pilot)
open ServicePilotLoadedRun (load)
open ServicePilotLiveDecode renaming Trace → Live
open ServicePilotInvokeSafety (SafeCall entryState)
open ServicePilotActiveOnly (EmptyPSC)
open ServicePilotTickReplay (Match Segment)

variable {ram : Bytes} {s : ServicePilotHistory.Setup} {q : Request} {u v : St}
  {prev next z out x y w : XSt} {b m k pc credit p n : Nat}

abbrev Inactive (x : XSt) := ∀ tag : Nat, tag ≠ 0 → EmptyPSC tag x

theorem along (empty : Inactive x) (tr : Live pc x p w n) : Inactive w := by
  induction tr with
  | done => exact empty
  | step _ _ _ _ _ _ ih => exact ih fun tag ne => (empty tag ne).step _

theorem before (call : SafeCall ram s prev q next b u z out m)
    (seg : Segment (entryState s prev q u) pc y k) : Inactive y := by
  apply along _ seg
  intro tag ne
  have e := call.execution
  have cold : EmptyPSC tag (entryState s prev q u) :=
    ⟨by rw [show X86.pcid (entryState s prev q u).m = 0 from ServicePilotActiveOnly.guest_pcid e]; exact ne,
      fun a j => by unfold entryState; rw [e.start.entry.hp]⟩
  exact cold.afterCall

structure Point (_call : SafeCall ram s prev q next b u z out m)
    (v : St) (credit pc : Nat) (y x : XSt) (k : Nat) : Prop where
  matched : Match ram q (entryState s prev q u) credit pc y x k
  allowed : ServicePilotTickIret.Allowed v
  cs : v.cs = 0x23
  ss : v.ss = 0x1b
  inactive : Inactive x

variable {call : SafeCall ram s prev q next b u z out m}

theorem Point.timer (r : Point call v credit pc y x k) :
    ServicePilotPrefixTimer.Prefix (load pilot ram) v x pc k credit := by
  have a := r.matched
  have h := a.sync
  exact ServicePilotTickRebase.rebase (call.every a.reference).timer a.fetch h.ready
    (h.agrees.regs RSP (by decide)) h.job h.record h.peer (h.controller _ (by decide))
    h.ticks r.allowed.inv r.cs r.ss

/-- Arbitrary actual suffixes, including the zero-length suffix, stay
synchronized with the same reference and cannot overrun it. -/
theorem Point.advance (r : Point call v credit pc y x k) (tr : Live pc x p w n) :
    ∃ t, Live pc y p t n ∧ Point call v credit p t w (k+n) ∧ k+n ≤ m := by
  obtain ⟨t, ref, a⟩ := ServicePilotTickReplay.every call r.matched.reference r.matched.sync tr
  exact ⟨t, ref, ⟨a, r.allowed, r.cs, r.ss, along r.inactive tr⟩,
    (call.decoded.run.every_prefix a.reference).bound⟩

/-- Every remaining numerical cut is realizable, including pending RET. -/
theorem Point.cut (r : Point call v credit pc y x k) (j : Nat) (le : k+j ≤ m) :
    ∃ p t w, Live pc x p w j ∧ Live pc y p t j ∧ Point call v credit p t w (k+j) := by
  obtain ⟨n, w, add, rest, _⟩ := ServicePilotTickReplay.remainder call r.matched.reference r.matched.sync
  obtain ⟨p, x', path, _⟩ := ServicePilotTickCuts.split rest j (by omega)
  obtain ⟨t, ref, point, _⟩ := r.advance path
  exact ⟨p, t, x', path, ref, point⟩

theorem Point.expire (r : Point call v 1 pc y x k) (irr : Nat → Bool) (raised : irr 0 = true) :
    ∃ d, ServicePilotTickExpire.Refused (load pilot ram) v x pc s.gf irr d :=
  ServicePilotTickExpire.expire r.timer s.gf irr raised

#print axioms before
#print axioms Point.timer
#print axioms Point.advance
#print axioms Point.cut
#print axioms Point.expire
end FormLang.Architecture.ServicePilotTickPoint
