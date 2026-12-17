import FormLang.Architecture.ServiceResidentEchoFull
import FormLang.Architecture.ServiceResidentEchoTotal

namespace FormLang.Architecture.ServiceResidentWitnessElf.Echo
open Backend.X64
open Dispatch.Low (touch)
open Packet (Code)
open Scrub.Low (byte)
open Sys.KResident (Entry)
open ServicePilotWirePoll (Status)

/-- Both acceptance and refusal are bounded in the fixed 64-bit resident projection. -/
theorem classify (v : XSt) (st d : Status) (i r : Nat) (out : List UInt8)
    (h : Ready (source v out)) :
    ∃ j l pass n t, Outcome v st d i r out j l pass n t ∧
      9 ≤ n ∧ n ≤ 136000175 ∧ i < j ∧ j ≤ i+17000000 ∧ r ≤ l ∧ l ≤ r+17 := by
  obtain ⟨j, l, pass, n, plan⟩ := total (source v out) st d fields i r
  obtain ⟨t, a⟩ := plan.execute h
  refine ⟨j, l, pass, n, t, a, ?_⟩
  cases pass with
  | false => have bounds := plan.refusal; omega
  | true => have bounds := plan.time; omega

/-- Recover the outcome from any terminating run, using its observed cursors. -/
theorem terminal {v st d i r out n t} (h : Ready (source v out))
    (p : run st d n (initial v i r out) = some t) (stop : exit t.pc) :
    ∃ pass, Outcome v st d i r out t.reads t.rx pass n t := by
  obtain ⟨j, l, pass, k, b, a, _⟩ := classify v st d i r out h
  have hn := (a.first n).2.1.mp ⟨t, p, stop⟩
  subst k
  have ht := Option.some.inj (p.symm.trans a.path.run)
  subst b
  refine ⟨pass, ?_⟩
  rw [a.reads, a.rx]
  exact a

#print axioms classify
#print axioms terminal

end FormLang.Architecture.ServiceResidentWitnessElf.Echo
