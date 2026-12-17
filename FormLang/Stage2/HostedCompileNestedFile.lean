import FormLang.Stage2.HostedCompileReads
import FormLang.Stage2.ProofFileNative
import FormLang.Stage2.HostPortNested

/-!
# Nested file services on the actual compiler and driver stacks

Both readers and writers start with zero register homes in the new frame.
The file service receives exactly the port request. Each raw system call
runs through its own observed kernel transition and each transfer through
the verified packing loop. Only the supplied OS packets remain external.
-/
namespace FormLang.Stage2.HostedCompile
open Artifact (Bytes)
open LinuxExec (State returnIP)
open LinuxSeed (verify address imageBase)
open HostPort (Window Stack Deep Request Realized)
open HostPort.Nested (Isolated)
open HostPort.CheckedIO (Endpoint)
open ProofGate

variable {seed : Bytes} {ev : Event} {w : Window} {ip start : Nat} {x a b y : State}
  {rd : HostedFile.ReadReplies} {wr : HostedFile.WriteReplies} {f : HostedFile.St} {es : List Event}

structure FileCall (ev : Event) (rd : HostedFile.ReadReplies) (wr : HostedFile.WriteReplies)
    (f : HostedFile.St) (es : List Event) : Prop where
  command : ev.command = 20
  path : HostedFile.Run HostedFile.B.entry (Resolve.beginFile ev) HostedFile.B.halt f es
  post : HostedFile.Post ev.before rd wr f es
  result : ev.after = f.mem

structure FileRun (seed : Bytes) {w : Window} (d : Deep w 256) (ev : Event) (ip : Nat) (x y : State)
    (rd : HostedFile.ReadReplies) (wr : HostedFile.WriteReplies) (f : HostedFile.St) (es : List Event) : Prop where
  ran : ∃ start a b, HostPort.Nested.Run seed d ev ip x y FileSlot.service (FileSlot.impl seed d.host)
    es start a b ∧ FileSlot.Native seed d.host a ev.before rd wr f es b

theorem FileRun.endpoint {d : Deep w 256} (h : FileRun seed d ev ip x y rd wr f es) :
    Endpoint seed w ev ip x 0x348 y := by
  obtain ⟨_,_,_,call,_⟩ := h.ran
  exact call.endpoint

theorem FileCall.bounded (h : FileCall ev rd wr f es) (fit : HostPort.Bounded ev.before) :
    HostPort.Bounded ev.after := by
  rw [h.result]
  exact (h.path.fits ⟨fun _ => show 0 < 2^64 by decide,fit⟩ h.post.returned.replies).mem

theorem FileCall.nested (h : FileCall ev rd wr f es) (req : Request seed w ev ip x)
    (ok : verify seed = true) (stack : Stack w) (d : Deep w 256) (iso : Isolated w) :
    ∃ y, FileRun seed d ev ip x y rd wr f es := by
  obtain ⟨start,a,entered⟩ := req.host_start ok d (by rw [h.command]; decide) (by rw [h.command]; decide)
  have run : HostedFile.Run HostedFile.B.entry (FileSlot.beginState d.host a ev.before)
      HostedFile.B.halt f es := by
    rw [FileSlot.beginState,entered.named (by decide : 21 ≤ 26)]
    exact h.path
  obtain ⟨b,native⟩ := FileSlot.lift ok entered.stack entered.entry entered.mapped run h.post
  obtain ⟨pc,addr,inside⟩ := native.implemented
  have same := entered.slot
  rw [h.command] at same
  have eq : pc = start := Nat.add_left_cancel (Option.some.inj (addr.symm.trans same))
  subst pc
  obtain ⟨y,back⟩ := entered.at_event stack iso inside native.ret (fun _ _ => congrFun h.result _)
  exact ⟨y,⟨start,a,b,back,native⟩⟩

end FormLang.Stage2.HostedCompile
