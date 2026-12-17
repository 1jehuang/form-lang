import FormLang.Architecture.ServiceResidentExpirationPolicy

namespace FormLang.Architecture.ServiceResidentWitnessElf.Expiration
open Backend.X64
open Sys.KService (Request Bank)
open Sys.KResident (Entry)
open Sys.X86Trap (St)
open BootByteWalk (Bytes)
open ServicePilotLiveDecode renaming Trace → Live
open ServicePilotLiveDecode (bytes)
open ServicePilotInvokeSafety (SafeCall entryState)
open ServicePilotTickReplay (Segment)
open ServicePilotTickRound (Pattern)
open ServicePilotTickSwitch (Tick)
open ServicePilotTickPrefix (One Two)
open ServicePilotTickPoint (Point)
open ServiceResidentWipe (Cleared wipe)
open ServicePilotWitnessElf (pilot)
open ServicePilotLoadedRun (load)
open ServicePilotPrefixTimer (view entry)
open Preemption (Device Template)
open Fence (Outside Alike Probes)
open Interrupt (Mark Line Change Track Cut Visit Observed start events elapsed)
variable {ram : Bytes} {s : ServicePilotHistory.Setup} {q : Request} {u v v' : St}
  {c next z o out g x y t w x' : XSt} {dev : Device} {b n m k pc p i j budget : Nat}
  {tick d : Tick} {r : Pattern n}
variable {cl : SafeCall ram s c q next b u z o n} {a h l e : Mark} {ts ls rs : List (Nat × Tick)}
variable {irr : Nat → Bool} {stop : XSt}
variable {f : Controller.Inputs} {nonce : Nat} {item : Entry} {rep : Resume.Report} {result : XSt}
variable {before : List ServiceResidentBus.Pulse} {replies : List Hardware.ServiceDma.Reply}
variable {job : Visit ram dev q rep.target.cpu out n u z next o v w}

/-- For a twice-dispatched visit the first expirable cut is precisely
the second dispatch offset. This includes both equal offsets and RET. -/
theorem threshold (h : Policy (rep := rep) before replies nonce item job)
    (fit : i+j ≤ n) (plan : dev.plan n = .twice tick d i j fit)
    (raised : irr 0 = true) (k : Nat) (le : k ≤ n) :
    ∃ a ls rs, a.index = k ∧ Cut job a ls rs ∧
      ((∃ stop, Fired job a irr stop ∧ Shutdown ram before replies nonce item rep stop) ↔ i+j ≤ k) := by
  obtain ⟨a,ls,rs,idx,cut⟩ := job.cut k le
  refine ⟨a,ls,rs,idx,cut,?_⟩
  have armed := trigger cut raised
  rw [idx,plan,Interrupt.elapsed_twice] at armed
  constructor
  · rintro ⟨stop,hit,_⟩
    have val := armed.mp ⟨_,hit⟩
    split at val <;> split at val <;> omega
  · intro enough
    obtain ⟨stop,hit⟩ := armed.mpr (by
      rw [ite_eq_left (Nat.le_trans (Nat.le_add_right i j) enough),ite_eq_left enough])
    exact ⟨_,hit,((h.atCut cut).2.2.2 raised).2 hit⟩

/-- After the last continuing delivery, expiration at the pending RET
is possible exactly for a two-delivery plan. -/
theorem pending (h : Policy (rep := rep) before replies nonce item job) (raised : irr 0 = true) :
    (∃ stop, Fired job (Interrupt.finish (dev.plan n) v w) irr stop ∧
      Shutdown ram before replies nonce item rep stop) ↔ (dev.plan n).count = 2 := by
  have atEnd := trigger (last_cut job) raised
  simp only [Interrupt.finish, Interrupt.all_at_end] at atEnd
  constructor
  · rintro ⟨_,hit,_⟩
    exact atEnd.mp ⟨_,hit⟩
  · intro two
    obtain ⟨stop,hit⟩ := atEnd.mpr two
    exact ⟨_,hit,((h.atCut (last_cut job)).2.2.2 raised).2 hit⟩

#print axioms threshold
#print axioms pending

end FormLang.Architecture.ServiceResidentWitnessElf.Expiration
