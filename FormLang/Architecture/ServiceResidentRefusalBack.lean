import FormLang.Architecture.ServiceResidentRefusalRun

namespace FormLang.Architecture.ServiceResidentWitnessElf.Refusal
open Backend.X64
open ServicePilotLiveDecode (bytes)
open ServicePilotWirePoll (Status)
open ServiceResidentWipe
open Sys.KResident (Entry)
open Packet (Code)

theorem back {n s t} (h : Reclaim.Trail n s t) (x : XSt) (ie : Bool) (st d : Status)
    (f : Mask.Supply) (i r : Nat) (out : List UInt8) :
    run x ie st d f n (fault ie i r out s) = some (fault ie i r out t) := by
  induction n generalizing s with
  | zero => rw [run, show s = t from h]
  | succ n ih =>
    obtain ⟨safe, u, hu, tail⟩ := h
    have live : s.pc ≠ 0x11e450 := fun e => safe.inside (.inr (.inr e))
    rw [run, fault, ite_eq_right live, step, hu]
    exact ih tail

theorem post {x ie st d f n s t} (h : Done.runAt x ie st d f n s = some t) :
    run x ie st d f n (.post s) = some (.post t) := by
  induction n generalizing s with
  | zero => rw [run, Option.some.inj (show some s = some t from h)]
  | succ n ih =>
    rw [Done.runAt] at h
    rw [run, step]
    cases hs : Done.stepAt x ie st d f s with
    | none => rw [hs] at h; contradiction
    | some u => rw [hs] at h; exact ih (s := u) h

#print axioms back
#print axioms post

end FormLang.Architecture.ServiceResidentWitnessElf.Refusal
