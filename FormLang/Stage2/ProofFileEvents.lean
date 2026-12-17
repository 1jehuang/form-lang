import FormLang.Stage2.ProofFileNative

/-! Physical execution at a selected occurrence in the slot 20 dialogue,
not an arbitrary call with the same syscall number. The native kernel
projection uses translated bytes directly. A separate adapter to the
word-cached model assumes translation hits at entry and return. -/
namespace FormLang.Stage2.ProofGate.FileSlot
open Artifact (Bytes)
open HostPort (Window Stack Mapped Steps Entry Event)
open HostedFile (Mem St ReadReplies WriteReplies Post Caller)
open LinuxSeed (address imageBase)
open LinuxExec (State returnIP)
open HostPath (Parts)

variable {seed file : Bytes} {w : Window} {x y : State} {m : Mem} {s : St} {a : Parts}
  {rd : ReadReplies} {wr : WriteReplies} {es : List Event}

open HostedFile (Action Recorded Records)
open Backend.X64 (XSt)
open HostPort.Syscall (Agrees)

variable {ops front back : List Action} {op : Action}

private theorem split (ok : Records es ops) (hit : ops = front ++ op :: back) :
    ∃ pre e rest, es = pre ++ e :: rest ∧ Records pre front ∧ Recorded e op ∧ Records rest back := by
  subst ops
  induction front generalizing es with
  | nil =>
    cases ok with
    | cons head tail => exact ⟨[],_,_,rfl,.nil,head,tail⟩
  | cons a xs ih =>
    cases ok with
    | cons head tail =>
      obtain ⟨pre,e,rest,rfl,p,atOp,q⟩ := ih tail
      exact ⟨_ :: pre,e,rest,rfl,.cons head p,atOp,q⟩

/-- Classification depends only on the selected abstract action. -/
def Kernel : Action → Prop
  | .meta .. | .io .. => True
  | _ => False

private theorem fourth {e : Event} (obs : Recorded e op) (k : Kernel op) : e.command = 4 := by
  cases obs with
  | «meta» | io => rfl
  | pack | unpack => contradiction

variable (run : Native seed w x m rd wr s es y)
include run

theorem Native.operation (hit : HostedFile.actions m rd wr = front ++ op :: back) :
    ∃ pre e rest pc ip caller u exit v post,
      es = pre ++ e :: rest ∧ Records pre front ∧ Recorded e op ∧ Records rest back ∧
      address seed 20 = some (imageBase+pc) ∧
      HostPort.Realized seed w service (impl seed w) [] pc x (ip+31) caller pre ∧
      HostPort.Action seed w service pre e ip caller u exit v post ∧
      Body seed w e ip u exit v ∧
      HostPort.Realized seed w service (impl seed w) (pre ++ [e]) (ip+40) post returnIP y rest ∧
      (∀ i, Caller i → i < LinuxSeed.hostWords → mem w u i = mem w x i) := by
  obtain ⟨pre,e,rest,eq,prior,obs,later⟩ := split run.post.records hit
  obtain ⟨pc,addr,trace⟩ := run.implemented
  rw [eq] at trace
  obtain ⟨ip,caller,u,exit,v,post,prefixTrace,action,physical,suffixTrace⟩ := trace.at_event
  rw [List.nil_append] at action suffixTrace
  refine ⟨_,_,_,_,_,_,_,_,_,_,eq,prior,obs,later,addr,prefixTrace,action,physical,suffixTrace,?_⟩
  intro i hi bound
  have atPort := run.post.before i hi e (by rw [eq]; simp)
  exact (action.request.ram _ bound).trans (atPort.trans (run.start _ bound).symm)

/-- The kernel operation's return code on the reached logical branch. -/
def status : Action → Nat
  | .meta _ r | .io _ _ _ r => r.rc
  | _ => 0

omit run in
private theorem recorded_status {e : Event} (obs : Recorded e op) (k : Kernel op) :
    e.after 9987 = status op := by
  cases obs with
  | «meta» | io => rfl
  | pack | unpack => contradiction

/-- No artificial page-hit hypotheses. The syscall and result store are
those of this action, and every subsequent operation starts from its RET. -/
theorem Native.kernel (hit : HostedFile.actions m rd wr = front ++ op :: back)
    (kernel : Kernel op) :
    ∃ t r pre rest pc ip caller u reply v post,
      es = pre ++ HostedFile.sys t r :: rest ∧ Records pre front ∧
      Recorded (HostedFile.sys t r) op ∧ Records rest back ∧
      address seed 20 = some (imageBase+pc) ∧
      HostPort.Realized seed w service (impl seed w) [] pc x (ip+31) caller pre ∧
      HostPort.Action seed w service pre (HostedFile.sys t r) ip caller u 0x2ef v post ∧
      HostPort.Raw.Run seed w t r ip u reply v ∧
      (reply.reg .rax).toNat = status op ∧ mem w v 9987 = status op ∧
      HostPort.Realized seed w service (impl seed w) (pre ++ [HostedFile.sys t r])
        (ip+40) post returnIP y rest := by
  obtain ⟨pre,e,rest,pc,ip,caller,u,exit,v,post,eq,prior,obs,later,addr,before,act,ran,after,_⟩ :=
    run.operation hit
  cases ran with
  | transfer cmd => have := fourth obs kernel; omega
  | syscall raw =>
    have value := recorded_status obs kernel
    exact ⟨_,_,_,_,_,_,_,_,_,_,_,eq,prior,obs,later,addr,before,act,raw,
      raw.packet.rc.trans value,raw.result.2.1.trans value,after⟩

/-- Including the empty-prefix and partial-word cases, commands five and
six use actual byte transfers, never an opaque syscall response. -/
theorem Native.transfer (hit : HostedFile.actions m rd wr = front ++ op :: back)
    (copy : ¬Kernel op) :
    ∃ pre e rest pc ip caller u exit v post,
      es = pre ++ e :: rest ∧ Records pre front ∧ Recorded e op ∧ Records rest back ∧
      address seed 20 = some (imageBase+pc) ∧
      HostPort.Realized seed w service (impl seed w) [] pc x (ip+31) caller pre ∧
      HostPort.Action seed w service pre e ip caller u exit v post ∧
      HostPort.Pack.Run seed w e ip u exit v ∧
      HostPort.Realized seed w service (impl seed w) (pre ++ [e]) (ip+40) post returnIP y rest := by
  obtain ⟨pre,e,rest,pc,ip,caller,u,exit,v,post,eq,prior,obs,later,addr,before,act,ran,after,_⟩ :=
    run.operation hit
  have cmd : e.command = 5 ∨ e.command = 6 := by
    cases obs with
    | «meta» | io => exact (copy trivial).elim
    | pack => exact .inl rfl
    | unpack => exact .inr rfl
  cases ran with
  | syscall => change 4 = 5 ∨ 4 = 6 at cmd; omega
  | transfer _ body => exact ⟨_,_,_,_,_,_,_,_,_,_,eq,prior,obs,later,addr,before,act,body,after⟩

/-- Identify a metadata or data syscall by its logical occurrence. The
arguments are built from the actual pre-command words, including unused
Linux arguments, not reconstructed from a successful high-level outcome. -/
theorem Native.syscall {f g : Nat} {before : X86.MSt} {os : XSt}
    (hit : HostedFile.actions m rd wr = front ++ op :: back)
    (kernel : Kernel op)
    (cached : LinuxPort.Hit f false before) (reply : LinuxPort.Hit g true os.m) :
    ∃ t r pre rest pc ip caller u v post z,
      es = pre ++ HostedFile.sys t r :: rest ∧ Records pre front ∧
      Recorded (HostedFile.sys t r) op ∧ Records rest back ∧
      address seed 20 = some (imageBase+pc) ∧
      Steps seed w service [] pc x (ip+31) caller pre ∧
      HostPort.Action seed w service pre (HostedFile.sys t r) ip caller u 0x2ef v post ∧
      LinuxPort.Steps 0x180 (HostPort.Syscall.entry w u f before) 0x2ef z
        [(HostedFile.call t.mem,HostPort.Syscall.reply t r g os)] 16 ∧
      LinuxPort.word g z 9987 = r.rc ∧ Agrees w v g z ∧
      Steps seed w service (pre ++ [HostedFile.sys t r]) (ip+40) post returnIP y rest := by
  obtain ⟨pre,e,rest,eq,prior,obs,later⟩ := split run.post.records hit
  have sys : ∃ t r, e = HostedFile.sys t r := by
    have cmd := fourth obs kernel
    cases obs.allowed with
    | sys t r => exact ⟨t,r,rfl⟩
    | pack | unpack => cases cmd
  obtain ⟨t,r,rfl⟩ := sys
  obtain ⟨pc,addr,trace⟩ := run.trace
  rw [eq] at trace
  obtain ⟨_,_,_,_,_,_,p,a,body,value,agree,q⟩ := trace.file_call run.checked cached reply
  exact ⟨_,_,_,_,_,_,_,_,_,_,_,eq,prior,obs,later,addr,p,a,body,value,agree,q⟩

end FormLang.Stage2.ProofGate.FileSlot
