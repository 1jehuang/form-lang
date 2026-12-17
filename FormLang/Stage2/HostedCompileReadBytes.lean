import FormLang.Stage2.HostedCompileEarlyFiles
import FormLang.Stage2.ProofFileReadTrace

/-!
# Mounted source from the actual read syscall at a compiler occurrence

The source is not copied from an abstract observation into a second
machine. The kernel reply, the physical file service's RET, and the words
read by the compiler belong to the same nested invocation. Even an empty
or NUL-containing input can have succeeded at the file service.
-/
namespace FormLang.Stage2.HostedCompile
open Artifact (Bytes codes)
open LinuxExec (State)
open HostPort (Window Deep)
open HostedFile
open HostedFile.Ingress (canonical Request Result)
open ProofGate.FileSlot (service impl mem ReadTrace ReadAt Native)
open ProofInbox (Directory Path observations ReadCall)
open ProofInbox.Metadata (Inputs)

variable {seed : Bytes} {w : Window} {d : Deep w 256} {e : Inputs} {world : Directory}
  {start ip stop pc fuel dst cap : Nat} {x y a b u v : State} {es fs packets : List Event} {ev : Event}
  {q : Path} {g : ProofGate.Ingress.Page} {wr : HostedFile.WriteReplies} {t : HostedFile.St}
  {src : ProofJobs.Cells}

/-- A well-formed slot-20 invocation. This includes failed reads. -/
structure InputTrace (seed : Bytes) (w : Window) (e : Inputs) (world : Directory) (q : Path)
    (ev : Event) (u v : State) (packets : List Event) : Prop where
  raw : ReadTrace seed w u ev.before (canonical (e.packet q)) packets v (HostPath.parts q)
  width : ev.before 50004 = 1
  result : ∃ cap, Result e world q (ev.before 50002) cap ev.after
  same : ∀ i, i < LinuxSeed.hostWords → ev.after i = mem w v i

namespace InputTrace
variable (h : InputTrace seed w e world q ev u v packets)
include h

theorem lookup : ∃ x y, ReadAt seed w u packets v (HostPath.parts q) 0
      (Read.lookup ev.before (canonical (e.packet q))) x y ∧
    bytes (mem w x) 51000 (q.length+1) = q ++ [0] ∧
    (ev.after 50008 = 1 ↔ (y.reg .rax).toNat = HostedFile.Stat.enoent) ∧
    (ev.after 50008 = 1 → ev.after 50005 = 0 ∧ ev.after 50006 = 0 ∧ ev.after 50007 = 4) := by
  obtain ⟨x,y,atCall,_⟩ := h.raw.lookup
  obtain ⟨_,res⟩ := h.result
  have path : (HostPath.parts q).raw = q := (HostPath.parts_exact.mp rfl).1
  exact ⟨x,y,atCall,by simpa only [path] using atCall.name,
    by rw [h.same _ (by decide),h.raw.missing,atCall.rc]; rfl,res.absent⟩

theorem pass : ev.after 50005 = 1 ↔
    Read.ok (HostedFile.input ev.before) (canonical (e.packet q)) = true := by
  rw [h.same _ (by decide)]; exact h.raw.pass

private theorem bound (ok : ev.after 50005 = 1) : ev.before 50002 + ev.after 50006 ≤ 10000000 := by
  have yes := h.pass.mp ok
  have count := h.raw.actual.trans (ite_eq_left yes)
  obtain ⟨reach,_⟩ := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp yes).1
  obtain ⟨_,_,_,span,size⟩ := HostedFile.Read.bounds (HostedFile.Read.reached_iff.mp reach).1
  change _ = ev.before 50004 * _ at size
  rw [h.width,Nat.one_mul] at size
  rw [h.same _ (by decide),count,size]
  exact span

/-- An actual kernel return, with exact RAX, requested count, raw buffer,
returned words and bytewise physical store sites. The mount assumption
was used to relate those observations to the directory, not for the
existence, control flow or contents of this syscall trace. -/
theorem bytes_at (ok : ev.after 50005 = 1) :
    ∃ x y, ReadAt seed w u packets v (HostPath.parts q) 3
        (Read.probe (canonical (e.packet q))) x y ∧
      (y.reg .rax).toNat = ev.after 50006 ∧
      (HostPort.Raw.args x).arg3 = ev.after 50006 + 1 ∧
      bytes (mem w y) 10000000 (ev.after 50006) = (e.packet q).body ∧
      world q = some (e.packet q).body ∧
      ProofDriver.read ev.after (ev.before 50002) (ev.after 50006) = codes (e.packet q).body ∧
      ∀ j < ev.after 50006, ∃ z,
        Hardware.MemoryAccess.check w.env .write (LinuxPort.addr 10000000+j) = .ok z ∧
        ev.after (ev.before 50002+j) = (y.mem z).toNat := by
  obtain ⟨_,res⟩ := h.result
  obtain ⟨_,data,pack,world⟩ := res.success ok
  obtain ⟨x,y,call,size,rc,_,payload,physical⟩ := h.raw.transfer h.width ((h.same _ (by decide)).symm.trans ok)
  have span := h.bound ok
  have len := h.same 50006 (by decide)
  have transported : HostPath.cells ev.after (ev.before 50002) (ev.after 50006) =
      ProofGate.FileSlot.data w v ev.before := by
    rw [ProofGate.FileSlot.data,h.width,Nat.div_one,←len]
    apply List.map_congr_left
    intro i hi
    exact h.same _ (by have := List.mem_range.mp hi; unfold LinuxSeed.hostWords; omega)
  rw [transported,payload,HostPath.pack_codes,← len] at pack
  refine ⟨x,y,call,rc.trans len.symm,?_,Option.some.inj pack,world,data,?_⟩
  · rw [call.probe_args.2.2.2.1,len,size]
  intro i hi
  obtain ⟨z,addr,byte⟩ := physical i (by rwa [← len])
  exact ⟨z,addr,(h.same _ (by unfold LinuxSeed.hostWords; omega)).trans byte⟩

/-- The same read and close callers decide success even on the rejection
path. The extra requested byte also detects growth, including at size 0. -/
theorem probed (reached : Read.reached (input ev.before) (canonical (e.packet q)) = true) :
    let rd := canonical (e.packet q)
    ∃ x y z r, ReadAt seed w u packets v (HostPath.parts q) 3 (Read.probe rd) x y ∧
      ReadAt seed w u packets v (HostPath.parts q) 4 (Read.release rd) z r ∧
      (HostPort.Raw.args z).arg1 = (HostPort.Raw.args x).arg1 ∧
      (ev.after 50005 = 1 ↔ (y.reg .rax).toNat + 1 = (HostPort.Raw.args x).arg3 ∧
        (r.reg .rax).toNat = 0) := by
  obtain ⟨accepted,fd,checked⟩ := Read.reached_iff.mp reached
  obtain ⟨x,y,probe⟩ := h.raw.probe reached
  obtain ⟨z,r,close⟩ := h.raw.release accepted fd
  rw [ite_eq_left checked] at close
  refine ⟨x,y,z,r,probe,close,?_,?_⟩
  · have args := close.args
    have nr : (HostPort.Raw.args z).number = 3 := close.number
    rw [probe.probe_args.2.1]
    simp only [Read.used,nr,Read.release,List.cons.injEq,and_true] at args
    exact args
  · rw [h.pass,probe.probe_args.2.2.2.2,probe.probe_args.2.2.2.1,close.rc]
    simp only [Read.ok,reached,Bool.true_and,Bool.and_eq_true,decide_eq_true_eq,
      Nat.add_right_cancel_iff,Read.release]

end InputTrace

/-- The read belongs to a particular prefix/suffix of the compiler. -/
structure InputSite (seed : Bytes) {w : Window} (d : Deep w 256) (fuel : Nat) (e : Inputs)
    (world : Directory) (start : Nat) (a : State) (stop : Nat) (b : State) (es : List Event)
    (ev : Event) (fs : List Event) (q : Path) : Prop where
  ran : ∃ ip x y pc u v packets wr t,
    FileSite seed w fuel e world start a stop b es ev fs ip x y ∧
    HostPort.Nested.Run seed d ev ip x y service (impl seed d.host) packets pc u v ∧
    Native seed d.host u ev.before (canonical (e.packet q)) wr t packets v ∧
    InputTrace seed d.host e world q ev u v packets

theorem FileSite.input_site (site : FileSite seed w fuel e world start a stop b es ev fs ip x y)
    (run : FileRun seed d ev ip x y (canonical (e.packet q)) wr t packets)
    (req : Request g e q dst cap ev.before) (res : Result e world q dst cap ev.after) :
    InputSite seed d fuel e world start a stop b es ev fs q := by
  obtain ⟨pc,u,v,nested,native⟩ := run.ran
  exact ⟨ip,x,y,pc,u,v,packets,wr,t,site,nested,native,native.readTrace req.accepted req.reading,
    req.width,⟨cap,by rw [req.data]; exact res⟩,
    fun i hi => (nested.matches native.ret i hi).trans (native.ret.ram i hi).symm⟩

theorem MountedAt.input_site (atCall : MountedAt seed d fuel e world start a stop b es ev fs q dst cap)
    {i n : Nat} (req : Request g e q i n ev.before) (res : Result e world q i n ev.after) :
    InputSite seed d fuel e world start a stop b es ev fs q := by
  obtain ⟨_,_,_,_,_,_,_,wr,t,_,site,nested,native,_⟩ := atCall.ran
  exact site.input_site (wr := wr) (t := t) ⟨_,_,_,nested,native⟩ req res

end FormLang.Stage2.HostedCompile
