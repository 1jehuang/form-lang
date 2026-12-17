import FormLang.Stage2.ProofFileBodies
import FormLang.Stage2.HostPortSyscall
import FormLang.Stage2.HostedFileInput
import FormLang.Stage2.HostedFileService

/-! Physical observables of the shipped slot-20 file service. All four
report cells are read from the actual translated RAM after the outer RET.
The physical caller can have arbitrary register homes and scratch. Service
bodies run on this very caller state. Only the raw system-call packet
remains external. -/
namespace FormLang.Stage2.ProofGate.FileSlot
open Artifact (Bytes)
open HostPort (Window Stack Mapped Steps Entry Event)
open HostedFile (Mem St ReadReplies WriteReplies Post Caller)
open LinuxSeed (address imageBase)
open LinuxExec (State returnIP)
open HostPath (Parts)

variable {seed file : Bytes} {w : Window} {x y : State} {m : Mem} {s : St} {a : Parts}
  {rd : ReadReplies} {wr : WriteReplies} {es : List Event}

abbrev mem (w : Window) (x : State) := (HostPort.view w x).mem
abbrev service : HostPort.Service := fun _ => HostedFile.Allowed
abbrev beginState (w : Window) (x : State) (m : Mem) : St :=
  ⟨(NamedScalar.view 21 (HostPort.view w x)).regs,m⟩

structure Native (seed : Bytes) (w : Window) (x : State) (m : Mem) (rd : ReadReplies) (wr : WriteReplies)
    (s : St) (es : List Event) (y : State) : Prop where
  checked : LinuxSeed.verify seed = true
  start : Mapped w x.mem m
  program : HostedFile.Run HostedFile.B.entry (beginState w x m) HostedFile.B.halt s es
  post : Post m rd wr s es
  implemented : ∃ pc, address seed 20 = some (imageBase + pc) ∧
    HostPort.Realized seed w service (impl seed w) [] pc x returnIP y es
  ret : HostPort.Returned w x s y

theorem fits (entry : Entry w x) (input : Mapped w x.mem m) : HostPort.Fits (beginState w x m) :=
  ⟨((HostPort.initial_rel entry).fits (n := 21) (by decide)).regs,input.bounded⟩

theorem lift (ok : LinuxSeed.verify seed = true) (stack : Stack w) (entry : Entry w x)
    (input : Mapped w x.mem m)
    (prog : HostedFile.Run HostedFile.B.entry (beginState w x m) HostedFile.B.halt s es)
    (post : Post m rd wr s es) : ∃ y, Native seed w x m rd wr s es y := by
  obtain ⟨pc,y,slot,path,ret⟩ := HostPort.verified_realized ok (by decide : 20 ≤ 20)
    (HostedFile.verified_code ok) stack entry input prog post.contract (provide ok stack post.returned)
  exact ⟨y,ok,input,prog,post,⟨pc,slot,path⟩,ret⟩

variable (r : Native seed w x m rd wr s es y)
include r

theorem Native.trace : ∃ pc, address seed 20 = some (imageBase + pc) ∧
    Steps seed w service [] pc x returnIP y es := by
  obtain ⟨pc,slot,path⟩ := r.implemented
  exact ⟨pc,slot,path.steps⟩

theorem Native.pass : mem w y 50005 = s.mem 50005 := r.ret.ram _ (by decide)

theorem Native.report : HostedFile.report (mem w y) = HostedFile.result m rd wr := by
  refine Eq.trans ?_ r.post.status
  unfold HostedFile.report
  congr 1 <;> exact r.ret.ram _ (by decide)

theorem Native.frame {i : Nat} (region : Caller i) (bound : i < LinuxSeed.hostWords)
    (off : 2 < m 50000 ∨ mem w y 50005 ≠ 1 ∨ i < m 50002 ∨
      m 50002 + HostedFile.Read.count (HostedFile.input m) rd ≤ i) :
    mem w y i = mem w x i := by
  rw [r.pass] at off
  exact (r.ret.ram i bound).trans ((r.post.frame _ region off).trans (r.start i bound).symm)

theorem Native.write_pass (prep : HostPath.prepare m = some (a,file)) :
    mem w y 50005 = 1 ↔ HostedFile.Write.Admit (m 50000) file wr := by
  rw [r.pass,r.post.write_pass prep]

theorem Native.unprepared (writing : 2 < m 50000) (no : HostPath.prepare m = none) :
    mem w y 50005 ≠ 1 := by
  rw [r.pass]
  intro ok
  obtain ⟨_,_,yes,_⟩ := r.post.write_success writing ok
  cases no.symm.trans yes


open HostedFile (input)

def data (w : Window) (y : State) (m : Mem) :=
  HostPath.cells (mem w y) (m 50002) (mem w y 50006 / m 50004)

def received (w : Window) (y : State) (m : Mem) :=
  if mem w y 50005 = 1 then some (data w y m) else none

theorem Native.read_data (reading : m 50000 ≤ 2) (yes : mem w y 50005 = 1) :
    data w y m = HostPath.cells s.mem (m 50002) (s.mem 50006 / m 50004) := by
  rw [r.pass] at yes
  obtain ⟨a,req,_⟩ := r.post.read_success reading yes
  obtain ⟨t,u,_,_,rfl,_,entry,_,_,cut⟩ := r.post.readCut _ req reading
  have accepted := HostedFile.Read.ok_accepted (cut.pass_iff.mp yes)
  obtain ⟨_,_,_,bound,_⟩ := HostedFile.Read.bounds accepted
  rw [← cut.count_eq yes,entry.width,entry.data] at bound
  have actual : mem w y 50006 = s.mem 50006 := r.ret.ram _ (by decide)
  rw [data,actual]
  apply HostedFile.cells_eq
  intro i hi
  exact r.ret.ram _ (by unfold LinuxSeed.hostWords; omega)

variable {f : HostFile.Read} {err : Option (Fin 4095)}

theorem Native.read (req : HostPath.request m = some a) (reading : m 50000 ≤ 2)
    (os : HostedFile.Read.OS (input m) rd f err) :
    received w y m = if HostedFile.Read.observed (input m) rd ∧ err = none then
      HostFile.read (m 50002) (m 50003) (m 50004) f else none := by
  rw [← r.post.read_refines req reading os,received,HostedFile.Read.result,← r.pass]
  split
  · rename_i yes
    exact congrArg some (r.read_data reading yes)
  rfl

theorem Native.read_exact (reading : m 50000 ≤ 2) (os : HostedFile.Read.OS (input m) rd f err)
    (yes : mem w y 50005 = 1) :
    err = none ∧ f.descriptor = f.entry ∧ f.contents.length = f.size ∧ f.size ≤ m 50003 ∧
      f.size ≤ f.limit ∧ f.closed ∧ HostPacking.pack (m 50004) (data w y m) = some f.contents := by
  rw [r.read_data reading yes]
  exact r.post.read_exact reading os (r.pass.symm.trans yes)

end FormLang.Stage2.ProofGate.FileSlot
