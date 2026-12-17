import FormLang.Stage2.HostedCompileReadBytes

/-!
# Raw reads in acquisition order, through the first unusable source

Read failure, a successful empty or NUL-containing body, and a malformed
path have different physical evidence. The last case has no syscall at
all within the file service. Earlier successful files use their own
callers even when two path or source values coincide.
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

structure SourceAt (seed : Bytes) {w : Window} (d : Deep w 256) (fuel : Nat) (e : Inputs)
    (world : Directory) (start : Nat) (a : State) (stop : Nat) (b : State) (es : List Event)
    (ev : Event) (fs : List Event) (q : Path) (src : ProofJobs.Cells) : Prop where
  site : InputSite seed d fuel e world start a stop b es ev fs q
  read : Resolve.Read e world q src ev

/-- Read the source directly from the mapped byte window of the kernel
response at the third zero-based syscall index. The outer event, not
just a standalone file-service exit, consumes precisely these bytes. -/
theorem SourceAt.body (h : SourceAt seed d fuel e world start a stop b es ev fs q src) :
    fetch ev = some (q,src) ∧ ev.after 50005 = 1 ∧
    ∃ ip sender post pc u v packets x y,
      FileSite seed w fuel e world start a stop b es ev fs ip sender post ∧
      HostPort.Nested.Run seed d ev ip sender post service (impl seed d.host) packets pc u v ∧
      InputTrace seed d.host e world q ev u v packets ∧
      ReadAt seed d.host u packets v (HostPath.parts q) 3 (Read.probe (canonical (e.packet q))) x y ∧
      (HostPort.Raw.args x).arg3 = (y.reg .rax).toNat + 1 ∧
      (y.reg .rax).toNat = src.length ∧
      let raw := bytes (mem d.host y) 10000000 (y.reg .rax).toNat
      world q = some raw ∧ src = codes raw ∧
      ProofDriver.read ev.after (ev.before 50002) src.length = src ∧
      ∀ j < src.length, ∃ z, Hardware.MemoryAccess.check d.host.env .write
        (LinuxPort.addr 10000000+j) = .ok z ∧ ev.after (ev.before 50002+j) = (y.mem z).toNat := by
  obtain ⟨ip,sender,post,pc,u,v,packets,_,_,site,nested,_,trace⟩ := h.site.ran
  obtain ⟨_,body,ok,len,_⟩ := h.read.exact
  obtain ⟨x,y,call,rc,probe,buf,look,read,byte⟩ := trace.bytes_at ok
  refine ⟨h.read.fetch_eq,ok,ip,sender,post,pc,u,v,packets,x,y,site,nested,trace,call,
    by rw [rc,probe],rc.trans len,?_⟩
  dsimp only
  rw [rc,buf,←len]
  exact ⟨look,body,read.trans body.symm,byte⟩

/-- A slot-20 call on an unusable mounted source still has a genuine
lookup. The other case rejects an invalid path before the first syscall. -/
inductive LastInput (seed : Bytes) {w : Window} (d : Deep w 256) (fuel : Nat) (e : Inputs)
    (world : Directory) (start : Nat) (a : State) (stop : Nat) (b : State) (es : List Event) :
    List Event → Prop where
  | none : LastInput seed d fuel e world start a stop b es []
  | failed {q : Path} {ev : Event} :
      InputSite seed d fuel e world start a stop b es ev [] q →
      ProofInbox.load (observations e.env) e.path = .none →
      ((ev.after 50005 = 0 ∧ ev.after 50006 = 0 ∧ ev.after 50007 ≠ 0) ∨
       (ev.after 50005 = 1 ∧ world q = some (e.packet q).body ∧
        (ev.after 50006 = 0 ∨ 0 ∈ codes (e.packet q).body))) →
      LastInput seed d fuel e world start a stop b es [ev]
  | invalid {ev : Event} {ip : Nat} {x y : State} {rd : ReadReplies} {wr : WriteReplies} {t : HostedFile.St} :
      Resolve.LongRead ev → FileSite seed w fuel e world start a stop b es ev [] ip x y →
      FileRun seed d ev ip x y rd wr t [] → ev.after 50005 = 0 →
      LastInput seed d fuel e world start a stop b es [ev]

theorem LastRead.trace (h : LastRead seed d fuel e world start a stop b es fs) :
    LastInput seed d fuel e world start a stop b es fs := by
  cases h with
  | none => exact .none
  | malformed bad site run no _ => exact .invalid bad site run no
  | mounted bad actual failed =>
    obtain ⟨_,_,_,call,req,res,rejected⟩ := bad.request
    refine .failed (actual.input_site req res) (res.reject call ?_) (actual.unusable failed)
    rw [res.source] at rejected
    split at rejected
    · split at rejected
      · exact .inr (by assumption)
      · contradiction
    exact .inl (by assumption)

theorem EarlyFiles.traces (h : EarlyFiles seed d fuel e world start a stop b es) :
    ∃ jobs prior tail, es = prior ++ tail ∧ Resolve.Schedule seed e world jobs prior ∧
      prior.filterMap fetch = jobs ∧ LastInput seed d fuel e world start a stop b prior tail ∧
      ∀ pre ev after, prior = pre ++ ev :: after → ev.command = 20 →
        ∃ q src, SourceAt seed d fuel e world start a stop b pre ev (after ++ tail) q src := by
  obtain ⟨jobs,prior,tail,layout,schedule,order,last,_⟩ := h.order
  refine ⟨jobs,prior,tail,layout,schedule,order,last.trace,?_⟩
  intro pre ev after pos cmd
  obtain ⟨q,src,read⟩ := schedule.sources ev (List.mem_iff_append.mpr ⟨_,_,pos⟩) cmd
  rw [pos,List.append_assoc,List.cons_append] at layout
  obtain ⟨_,_,mounted,_⟩ := h.all.read layout read
  obtain ⟨_,_,_,_,req,res,_⟩ := read.request
  exact ⟨q,src,mounted.input_site req res,read⟩

end FormLang.Stage2.HostedCompile
