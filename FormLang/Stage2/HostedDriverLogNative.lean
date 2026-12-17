import FormLang.Stage2.HostedDriverLogNativePackets

/-! Slot 22's returning diagnostic service. The logical contract selects
only bounded stdout packets. The physical implementation keeps the actual
post-CALL and pre-RET states and the fetched write that connects them.
`possible` constructs a full-count reply, not a promise that Linux returns
that count. `stdout` also treats every nonmatching return separately. -/
namespace FormLang.Stage2.HostedDriver
open Artifact (Bytes)
open HostPort (Window Stack Deep Request)
open HostPort.Log (text)
open LinuxExec (State)

namespace Reporting

/-- No other service or return site can witness this implementation. -/
def impl (seed : Bytes) (w : Window) : HostPort.Implementation := fun _ ev ip x exit y =>
  exit = 0x2a8 ∧ HostPort.Log.Service seed w ev ip x (text ev) y

/-- For a driver with other services, only its command-2 branch must expose
this implementation. Compiler and publisher bodies are not constrained. -/
def ChecksPrint (seed : Bytes) (w : Window) (body : HostPort.Implementation) : Prop :=
  ∀ ⦃history⦄ ⦃ev : Event⦄ ⦃ip x exit y⦄, ev.command = 2 → body history ev ip x exit y →
    impl seed w history ev ip x exit y

/-- Open each body once, in order. There is no rerun of a provider using a
new reply and no replacement of its private memory by an equivalent state. -/
theorem Packets.of_realized {seed : Bytes} {w : Window} {service : HostPort.Service}
    {body : HostPort.Implementation} {history prior es : List Event} {pc dest : Nat} {x z : State}
    (run : HostPort.Realized seed w service body history pc x dest z (prior ++ es))
    (commands : ∀ ev ∈ es, ev.command = 2) (unwrap : ChecksPrint seed w body) :
    Packets seed w service body history pc x dest z prior es (es.map text) := by
  induction es generalizing history pc x prior with
  | nil => rw [List.append_nil] at run; exact .done run
  | cons e es ih =>
    obtain ⟨cmd, rest⟩ := List.forall_mem_cons.mp commands
    obtain ⟨_, _, _, _, _, _, before, act, actual, tail⟩ := run.at_event
    obtain ⟨rfl, ran⟩ := unwrap cmd actual
    obtain ⟨_, _, write, seen, rfl⟩ := ran.write
    exact .send before act actual write seen (ih (prior := []) tail rest)

theorem dialogue {es : List Event} (allowed : ∀ ev ∈ es, Allowed ev) (history : List Event) :
    HostPort.Dialogue (fun _ => Allowed) history es := by
  induction es generalizing history with
  | nil => exact .nil
  | cons ev es ih =>
    obtain ⟨head, tail⟩ := List.forall_mem_cons.mp allowed
    exact .cons head (ih tail _)

end Reporting

namespace LogReport
open Reporting
variable {s t : St} {compiler file : Mem} {src dst seed : Bytes} {es : List Event}
  (h : LogReport s compiler file src dst t es) (ready : LogReady file src dst)
include h ready

theorem contract : HostPort.Contract (fun _ => Allowed) es := by
  refine ⟨dialogue (fun _ hit => h.print ready hit) [], ?_, h.replies⟩
  intro ev hit
  simp [HostPort.Command, (h.logs ev hit).command]

variable {w : Window} {x z : State} {service : HostPort.Service} {body : HostPort.Implementation}
  {history prior : List Event} {pc dest : Nat}

/-- The whole driver may have called a compiler and publisher first. Only
the reporting suffix is projected. All the earlier actions remain in the
same physical execution, and in the history given to each print. -/
theorem physical_after
    (run : HostPort.Realized seed w service body history pc x dest z (prior ++ es))
    (unwrap : ChecksPrint seed w body) :
    ∃ d ∈ es, DecimalPacket d ∧ Packets seed w service body history pc x dest z prior es
      (outputs file src dst (text d)) := by
  obtain ⟨d, hit, packet, payloads⟩ := h.texts ready
  refine ⟨d, hit, packet, ?_⟩
  rw [← payloads]
  exact Packets.of_realized run (fun ev mem => (h.logs ev mem).command) unwrap

/-- A standalone reporting trace needs no mixed-body projection lemma. -/
theorem physical
    (run : HostPort.Realized seed w service (impl seed w) history pc x dest z es) :
    ∃ d ∈ es, DecimalPacket d ∧ Packets seed w service (impl seed w) history pc x dest z [] es
      (outputs file src dst (text d)) :=
  h.physical_after ready (prior := []) run (by
    intro _ _ _ _ _ _ _ checked
    exact checked)

variable {e : Event} {ip : Nat}
  (ok : LinuxSeed.verify seed = true) (stack : Stack w) (deep : Deep w 32768)
include ok stack deep

/-- The write input is fixed before the reply. On a full write, only the
ordinary memory and DF frame are needed. A mismatching count reaches the
refusal branch without a frame, errno convention or any retry assumption. -/
theorem stdout (hit : e ∈ es) (req : Request seed w e ip x) :
    ∃ u, HostPort.Log.Ready seed w e ip x (text e) u ∧ ∀ reply : State,
      ((reply.reg .rax).toNat = (text e).length → reply.df = false → reply.mem = u.mem →
        HostPort.Log.Returned seed w e ip x (text e) u reply ∧
        HostPort.Log.Delivered w u reply (text e)) ∧
      ((reply.reg .rax).toNat ≠ (text e).length →
        HostPort.Log.Refused seed w e ip x (text e) u reply) := by
  have p := h.print ready hit
  obtain ⟨u, reached⟩ := req.log_ready ok p.print p.bounds (deep.shorten p.short)
  refine ⟨u, reached, fun reply => ⟨?_, (reached.refused_iff ok).mpr⟩⟩
  intro full df mem
  exact ⟨(reached.returned_iff ok stack).mpr ⟨full, fun _ => ⟨df, mem⟩⟩, reached.full_iff.mpr full⟩

/-- Non-vacuity of the success branch at any reached physical request. -/
theorem possible (hit : e ∈ es) (req : Request seed w e ip x) :
    ∃ y, HostPort.Log.Service seed w e ip x (text e) y := by
  have p := h.print ready hit
  exact req.log_possible ok stack p.print p.bounds (deep.shorten p.short)

/-- The same checked endpoint supplies the body and the actual caller
continuation, at every occurrence and after arbitrary earlier history. -/
theorem provides (history : List Event) : HostPort.Provides seed w (impl seed w) history es := by
  intro pre ev post split ip x req
  have hit : ev ∈ es := split.symm ▸ List.mem_append_right _ (.head _)
  obtain ⟨y, ran⟩ := h.possible ready ok stack deep hit req
  exact ⟨0x2a8, y, ⟨rfl, ran⟩, ran.endpoint⟩

end LogReport
end FormLang.Stage2.HostedDriver
