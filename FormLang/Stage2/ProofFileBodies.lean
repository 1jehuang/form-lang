import FormLang.Stage2.HostPortRaw
import FormLang.Stage2.HostPortPack
import FormLang.Stage2.HostPortRealized

/-!
# Implement each slot 20 service on the caller's actual RAM

For a raw syscall the external boundary is the supplied Linux packet.
Construct one compatible physical OS reply and execute the launcher's
result store. Commands five and six require no external transition at all.
Both transfer loops are fetched from the same verified image as the caller.
-/
namespace FormLang.Stage2.ProofGate.FileSlot
open Artifact (Bytes)
open HostPort
open HostedFile (Allowed sys)
open LinuxExec (State)

inductive Body (seed : Bytes) (w : Window) : Event → Nat → State → Nat → State → Prop where
  | syscall {s r ip x reply y} (run : Raw.Run seed w s r ip x reply y) :
      Body seed w (sys s r) ip x 0x2ef y
  | transfer {e : Event} {ip x exit y} (cmd : e.command = 5 ∨ e.command = 6)
      (run : Pack.Run seed w e ip x exit y) : Body seed w e ip x exit y

abbrev impl (seed : Bytes) (w : Window) : HostPort.Implementation := fun _ => Body seed w

variable {seed : Bytes} {w : Window} {es : List Event} {ev : Event} {ip : Nat} {x : State}

private theorem body (ok : LinuxSeed.verify seed = true) (stack : Stack w)
    (req : Request seed w ev ip x) (valid : Allowed ev) :
    ∃ exit y, Body seed w ev ip x exit y ∧ HostPort.CheckedIO.Endpoint seed w ev ip x exit y := by
  by_cases transfer : ev.command = 5 ∨ ev.command = 6
  · obtain ⟨_,_,ran⟩ := req.pack ok stack valid transfer
    exact ⟨_,_,.transfer transfer ran,ran.endpoint⟩
  cases valid with
  | sys s r =>
    obtain ⟨os,packet⟩ := Raw.Packet.realize w (Raw.atSyscall x s) r
    obtain ⟨_,ran⟩ := req.raw ok stack packet
    exact ⟨_,_,.syscall ran,ran.endpoint⟩
  | pack => exact (transfer (.inl rfl)).elim
  | unpack => exact (transfer (.inr rfl)).elim

theorem provide (ok : LinuxSeed.verify seed = true) (stack : Stack w)
    (valid : HostedFile.Returned es) : HostPort.Provides seed w (impl seed w) [] es := by
  intro pre e rest eq site u req
  exact body ok stack req (valid e (eq.symm ▸ List.mem_append_right _ (.head _)))

end FormLang.Stage2.ProofGate.FileSlot
