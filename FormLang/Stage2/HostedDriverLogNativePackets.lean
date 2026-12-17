import FormLang.Stage2.HostedDriverLogNativePrint
import FormLang.Stage2.HostPortRealized

/-! Chronological projection of the physical report suffix. `prior` permits
other services before the first print. The payload in each `send` is
indexed by the bytes read through the syscall input registers. Its equality
to the command snapshot follows from the checked copy, not an extra premise. -/
namespace FormLang.Stage2.HostedDriver.Reporting
open Artifact (Bytes)
open HostPort (Window Realized Action)
open HostPort.Log (text Delivered Returned)
open LinuxExec (State)
open ProofJobs (Cells)

/-- A single execution, with one concrete write and its raw response at each
report occurrence. The suffix starts at the actual continuation of the
preceding call. Even an identical packet at another site cannot be spliced in. -/
inductive Packets (seed : Bytes) (w : Window) (service : HostPort.Service)
    (body : HostPort.Implementation) :
    List Event → Nat → State → Nat → State → List Event → List Event → List Cells → Prop where
  | done {history pc x dest z prior} : Realized seed w service body history pc x dest z prior →
      Packets seed w service body history pc x dest z prior [] []
  | send {history pc x dest z prior ip caller request u reply post e es data rest} :
      Realized seed w service body history pc x (ip+31) caller prior →
      Action seed w service (history ++ prior) e ip caller request 0x2a8
        (HostPort.Log.finish u reply) post →
      body (history ++ prior) e ip request 0x2a8 (HostPort.Log.finish u reply) →
      Returned seed w e ip request data u reply → Delivered w u reply data →
      Packets seed w service body ((history ++ prior) ++ [e]) (ip+40) post dest z [] es rest →
      Packets seed w service body history pc x dest z prior (e :: es) (data :: rest)

namespace Packets
variable {seed : Bytes} {w : Window} {service : HostPort.Service} {body : HostPort.Implementation}
  {history prior es : List Event} {pc dest : Nat} {x z : State} {out : List Cells}
  (sent : Packets seed w service body history pc x dest z prior es out)
include sent

theorem realized : Realized seed w service body history pc x dest z (prior ++ es) := by
  induction sent with
  | done run => simpa only [List.append_nil] using run
  | send before act physical _ _ _ ih => exact before.trans (.cons .refl act physical ih)

theorem texts : es.map text = out := by
  induction sent with
  | done => rfl
  | send _ _ _ write _ _ ih => rw [List.map_cons, HostPort.Log.text_eq write.run.print, ih]

/-- Project by position, keeping the actual body, write, response, live
caller and both adjacent executions together. No new provider is used. -/
theorem at_event {pre post : List Event} {e : Event} (split : es = pre ++ e :: post) :
    ∃ ip caller request u reply resume,
      Realized seed w service body history pc x (ip+31) caller (prior ++ pre) ∧
      Action seed w service (history ++ (prior ++ pre)) e ip caller request 0x2a8
        (HostPort.Log.finish u reply) resume ∧
      body (history ++ (prior ++ pre)) e ip request 0x2a8 (HostPort.Log.finish u reply) ∧
      Returned seed w e ip request (text e) u reply ∧ Delivered w u reply (text e) ∧
      Realized seed w service body ((history ++ (prior ++ pre)) ++ [e]) (ip+40) resume dest z post := by
  subst es
  induction pre generalizing history pc x prior out with
  | nil =>
    cases sent with
    | send before act physical write seen tail =>
      rw [List.append_nil, HostPort.Log.text_eq write.run.print]
      exact ⟨_, _, _, _, _, _, before, act, physical, write, seen, tail.realized⟩
  | cons a pre ih =>
    cases sent with
    | send before act physical _ _ tail =>
      obtain ⟨_, _, _, _, _, _, first, called, ran, write, seen, last⟩ := ih tail
      have eq : ((history ++ prior) ++ [a]) ++ ([] ++ pre) = history ++ (prior ++ a :: pre) := by simp
      rw [eq] at called ran last
      exact ⟨_, _, _, _, _, _, before.trans (.cons .refl act physical first),
        called, ran, write, seen, last⟩

end Packets
end FormLang.Stage2.HostedDriver.Reporting
