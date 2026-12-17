import FormLang.Stage2.HostedFileIngressResult
import FormLang.Stage2.ProofFileRun

/-!
# Native slot 20 at every reached mounted input

Use the very page and packet in the survey, even on a lookup or close
failure. The native arena is a realization of the bounded request image,
not an assumption that distinct commands shared physical mappings. The
caller between invocations and the Linux effects in `Honest` remain cuts.
-/
namespace FormLang.Stage2.HostedFile.Ingress
open Artifact (Bytes)
open ProofInbox (Path ReadCall observations Directory)
open ProofInbox.Metadata (Inputs)
open ProofGate.Ingress (Page Packed)
open ProofGate.FileSlot (Native mem)
open LinuxExec (State)
open HostPort (Window Event)

variable {seed : Bytes} {e : Inputs} {world : Directory} {q : Path} {d m : Nat} {g : Page}
  {w : Window} {x y : State} {s : St} {es : List Event} {wr : WriteReplies}

/-- The five request words and every pathname word through NUL are in
the mapped arena. No claim about addresses outside that arena is used. -/
theorem Request.mapped {a : Mem} (r : Request g e q d m a) (start : HostPort.Mapped w x.mem a) :
    Request g e q d m (mem w x) := by
  have path := (HostPath.request_exact.mp r.accepted).2
  have hi := path.window.2.2
  obtain ⟨clean,words⟩ := HostPath.through_exact.mp path.words
  refine r.transfer (start _ (by decide)) (start _ (by decide)) (start _ (by decide))
    (start _ (by decide)) (start _ (by decide)) (HostPath.through_exact.mpr ⟨clean,?_⟩)
  exact (cells_eq fun _ _ => start _ (by unfold LinuxSeed.hostWords; omega)).trans words

/-- The four physical report cells and the transfer at the returned
count. The path and destination may overlap in the caller's RAM. -/
theorem Packets.native {a : Mem} {o : ReadReplies} (p : Packets (e.packet q) m o)
    (call : ReadCall (observations e.env) e.path q d m) (h : e.Honest world)
    (req : Request g e q d m a) (run : Native seed w x a o wr s es y) :
    Result e world q d m (mem w y) := by
  have r := p.result call h req run.post
  have size : mem w y 50006 = s.mem 50006 := run.ret.ram _ (by decide)
  have diag : mem w y 50007 = s.mem 50007 := run.ret.ram _ (by decide)
  have missing : mem w y 50008 = s.mem 50008 := run.ret.ram _ (by decide)
  refine ⟨run.pass.trans r.pass,size.trans r.actual,?_,missing.trans r.missing,?_,?_⟩
  · rw [diag,run.pass,r.diagnostic]
  · rw [missing,run.pass,size,diag]; exact r.absent
  · intro src got
    obtain ⟨cells,bytes,entry⟩ := r.data got
    have ok : mem w y 50005 = 1 := by rw [run.pass,r.pass,got]; rfl
    have count : s.mem 50006 = src.length := by rw [r.actual,got]; rfl
    have physical := run.read_data req.reading ok
    rw [ProofGate.FileSlot.data,req.data,req.width,size,Nat.div_one,count] at physical
    exact ⟨physical.trans cells,bytes,entry⟩

theorem native (call : ReadCall (observations e.env) e.path q d m) (h : e.Honest world)
    (packed : Packed seed e q d m g) (fits : Fits (e.packet q) m)
    (run : Native seed w x (raw g e q d m) (canonical (e.packet q)) wr s es y) :
    Result e world q d m (mem w y) :=
  (fits.packets call h).native call h (request call packed) run

theorem possible (verified : LinuxSeed.verify seed = true)
    (call : ReadCall (observations e.env) e.path q d m) (h : e.Honest world)
    (packed : Packed seed e q d m g) (fits : Fits (e.packet q) m) (wr : WriteReplies) :
    ∃ w x s es y, Native seed w x (raw g e q d m) (canonical (e.packet q)) wr s es y ∧
      Result e world q d m (mem w y) := by
  obtain ⟨_,_,_,_,_,run⟩ := (ProofGate.FileSlot.possible verified (canonical (e.packet q)) wr).mpr
    (bounded g e q d m)
  exact ⟨_,_,_,_,_,run,native call h packed fits run⟩

theorem Result.physical {a : Mem} (r : Result e world q d m (mem w y)) (req : Request g e q d m a) :
    ProofGate.FileSlot.received w y a = out e q d m := by
  rw [ProofGate.FileSlot.received,ProofGate.FileSlot.data,req.data,req.width,Nat.div_one]
  exact r.received

/-- The Linux trace returns the cells read back from the native RET.
The absent bit has a witness at the initial path stat, not at open or
any subsequent syscall. The actual read guard passes exactly when the
survey carries a reader and a post-read state. -/
def Linked (e : Inputs) (q : Path) (d m : Nat) (g : Page) (w : Window) (y : State) : Prop :=
  let p := e.packet q
  let a := raw g e q d m
  let xs := ProofGate.FileSlot.received w y a
  ∃ missing reached,
    LinuxMetadata.InputTrace p.x p.input (e.request q d m) missing reached xs ∧
    LinuxPath.InputSites g.l p.x p.input (e.request q d m) q missing (reached.map Prod.fst) ∧
    (mem w y 50008 = 1 ↔ missing = true) ∧
    (mem w y 50008 = 1 ↔ reached = none ∧ xs = none ∧ ∃ t,
      LinuxPath.PathCall g.l p.x (.input (e.follow q)) p.input.path.reply t 51000 q ∧
        t.value = Stat.enoent) ∧
    (Read.reached (input a) (canonical p) = true ↔ reached.isSome = true)

def Runs (seed : Bytes) (e : Inputs) (world : Directory) (wr : WriteReplies) : Prop :=
  ∀ ⦃q d m⦄, ReadCall (observations e.env) e.path q d m →
    ∃ g w x s es y, Packed seed e q d m g ∧
      Native seed w x (raw g e q d m) (canonical (e.packet q)) wr s es y ∧
      Result e world q d m (mem w y) ∧ Linked e q d m g w y

/-- Neither an externally chosen terminal state nor an agreement of
status bits is needed. The unused write packets are arbitrary. -/
theorem survey (verified : LinuxSeed.verify seed = true) (h : e.Honest world)
    (paths : ProofGate.Survey seed e) (ready : Ready e) (wr : WriteReplies) : Runs seed e world wr := by
  intro q d m call
  obtain ⟨g,missing,reached,packed,trace,sites,absent,guard⟩ := paths call
  obtain ⟨w,x,s,es,y,run,res⟩ := possible verified call h packed (ready call) wr
  have req := request call packed
  have valid : (e.request q d m).valid = true := decide_eq_true ⟨call.bounds.2.2.2,.inl rfl⟩
  have bit := res.missing_iff.trans (trace.missing_iff.1.trans (and_iff_right valid)).symm
  have gate := ((ready call).packets call h).reached call req
  refine ⟨g,w,x,s,es,y,packed,run,res,missing,reached,?_⟩
  rw [res.physical req]
  exact ⟨trace,sites,bit,bit.trans absent,gate.trans guard.symm⟩

theorem mounted {fs : ProofGate.Egress.Store} {root : NativeFileProtocol.Identity × Bytes}
    (h : ProofGate.Mounted seed e fs root) (ready : Ready e) (wr : WriteReplies) :
    Runs seed e (fs.world e root) wr :=
  survey h.verified h.honest h.survey ready wr

end FormLang.Stage2.HostedFile.Ingress
