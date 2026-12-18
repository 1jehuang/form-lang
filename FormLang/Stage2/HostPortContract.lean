import FormLang.Stage2.HostPortExpr
import FormLang.Stage2.HostPackingMeasure

/-!
# Logical interface to returning Linux services

`service` must describe *returning* requests, including credentials,
external state and all effects needed by the caller. The structural tests
here are necessary, not sufficient, to make a Linux call return. In
particular a signal, failed reset, exiting syscall or nonterminating nested
module cannot be justified by a mere command ID. Every actual request at
the ABI boundary is checked against the corresponding ordered event.
-/
namespace FormLang.Stage2.HostPort

/-- Admitted commands in a verified seed. The launcher does not inspect
the transfer width on a zero-length request. -/
def Command (ev : Event) : Prop :=
  1 ≤ ev.command ∧ ev.command ≤ 61 ∧
    (ev.command = 5 ∨ ev.command = 6 → ev.before 9997 ≠ 0 → HostPacking.Width (ev.before 9998))

structure Contract (service : Service) (es : List Event) : Prop where
  dialogue : Dialogue service [] es
  commands : ∀ ev ∈ es, Command ev
  replies : Replies es

/-- Version with history for induction over fragments of the host loop. -/
structure Fragment (service : Service) (history es : List Event) : Prop where
  dialogue : Dialogue service history es
  commands : ∀ ev ∈ es, Command ev
  replies : Replies es

variable {service : Service} {history es fs : List Event}

theorem Contract.fragment (h : Contract service es) : Fragment service [] es :=
  ⟨h.dialogue,h.commands,h.replies⟩

theorem Fragment.split (h : Fragment service history (es ++ fs)) :
    Fragment service history es ∧ Fragment service (history ++ es) fs := by
  obtain ⟨a,b⟩ := h.dialogue.split
  obtain ⟨c,d⟩ := List.forall_mem_append.mp h.commands
  obtain ⟨e,f⟩ := List.forall_mem_append.mp h.replies
  exact ⟨⟨a,c,e⟩,⟨b,d,f⟩⟩

end FormLang.Stage2.HostPort
