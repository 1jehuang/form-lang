import FormLang.Stage2.LinuxPathControls
import FormLang.Stage2.LinuxPathData

/-! Physical pathname interface to the production `bootstrap/files.form`.
`input` and `publication` construct traces from raw ABI words, mappings
and local kernel frames. `ReadPack.calls` and `WritePack.trace` also work
on independently obtained metadata traces. `PathCall.exact` and
`RenameCall.exact` characterize the strings on *any* matching SYSCALL
prefix. `openFrame` discharges the private-name gap in the payload proof.

The proof executes the checked command fragments from dispatch to RET,
not the Form interpreter, CALL/RET themselves, instruction fetch, or the
kernel. It assumes unsigned host words, faithful, permitted source stores
and register handoffs, immutable verified code and stable non-aliasing
physical names as specified by `Layout`, `Bank`, `Launch` and the kernel
frames. It neither infers what filesystem object a path identifies nor
claims randomness quality, absence, cleanup success or crash durability. -/
namespace FormLang.Stage2.LinuxPath
open Artifact (Bytes)
open Backend.X64 (XSt)
open LinuxPack (Layout)
open LinuxMetadata (Cursor Plan Opened Input InputTrace Trace)
open HostPath (Memory Parts)

variable {file src : Bytes} {l : Layout} {f : Nat} {x : XSt} {s : Parts} {p : Plan}
  {v : Cursor} {reached : Option (Opened p × Cursor)} {success : Bool}

/-- All input lookup outcomes, with [50008] tied to the reached lookup
of the supplied bytes. `InputFrame` contains no assumption about file
contents or successful lookup. -/
theorem input {q : Input} (seed : LinuxSeed.verify file = true)
    (ok : HostPath.request (ram l x) = some s) (read : ram l x 50000 ≤ 2)
    (launch : Launch l f x) (maps : PackAccess l x 51000 (ram l x 50001) (s.raw.length+1))
    (os : ∀ z (h : ReadPack file l f x s z), InputFrame l h.cursor q (readRequest (ram l x))) :
    ∃ (z : XSt) (h : ReadPack file l f x s z), ∃ missing next out,
      InputTrace h.cursor q (readRequest (ram l x)) missing next out ∧
      InputSites l h.cursor q (readRequest (ram l x)) s.raw missing (next.map Prod.fst) ∧
      (missing = true ↔ next = none ∧ out = none ∧
        ∃ t, PathCall l h.cursor (.input (readRequest (ram l x)).follow) q.path.reply t 51000 s.raw ∧
          t.value = 18446744073709551614) := by
  obtain ⟨z,h⟩ := read_run seed ok read launch maps
  obtain ⟨bit,next,out,run⟩ := LinuxMetadata.input_run h.cursor q (readRequest (ram l x))
  exact ⟨z,h,bit,next,out,run,h.calls (os z h) run.1,h.missing (os z h) run⟩

structure WriteAccess (l : Layout) (f : Nat) (x : XSt) (s : Parts) : Prop where
  launch : Launch l f x
  target : PackAccess l x 52000 (name (ram l x) s) (s.name.length+1)
  parent : PackAccess l x 51000 60000 (s.parent.length+1)
  data : DataAccess l x (ram l x)

def Prepared (file : Bytes) (l : Layout) (f : Nat) (x : XSt) (s : Parts) (src : Bytes)
    (v : Cursor) : Prop :=
  ∃ y z, WritePack file l f x s y z ∧ DataRun file l f z (ram l x) src v

/-- Two-way agreement at the actual directory entry cut. The backward
implication does not require a seed or mapping premise. -/
theorem prepare_iff (seed : LinuxSeed.verify file = true)
    (access : HostPath.prepare (ram l x) = some (s,src) → WriteAccess l f x s) :
    HostPath.prepare (ram l x) = some (s,src) ↔ ∃ v, Prepared file l f x s src v := by
  constructor
  · intro ready
    have ok := HostPath.prepare_exact.mp ready
    have maps := access ready
    obtain ⟨y,z,h⟩ := write_run seed (HostPath.request_exact.mpr ⟨ok.header,ok.path⟩)
      ok.write maps.launch maps.target maps.parent
    obtain ⟨v,data⟩ := h.data_run seed ok maps.data
    exact ⟨v,y,z,h,data⟩
  · rintro ⟨_,_,_,h,data⟩; exact h.prepared data

/-- Install the unique RET projection without changing any OS reply. -/
noncomputable def install (file : Bytes) (l : Layout) (ptr : Nat) (p : Plan) : Plan :=
  { p with packName := stageGap file l ptr p.random }

/-- The frame here is local to the reached calls. The preceding data
preparation and packName effects are not kernel assumptions. -/
def Effects (file : Bytes) (l : Layout) (f : Nat) (x : XSt) (s : Parts) (src : Bytes) (p : Plan) : Prop :=
  let m := ram l x
  ∀ v reached success, Prepared file l f x s src v →
    Trace v p (HostPath.mode m) src.length (src.length/8) reached success →
    PublishFrame l v p (HostPath.mode m) src.length (src.length/8) (name m s) reached

theorem Prepared.sites (h : Prepared file l f x s src v) (seed : LinuxSeed.verify file = true)
    (installed : p.packName = stageGap file l (name (ram l x) s) p.random)
    (os : Effects file l f x s src p)
    (run : Trace v p (HostPath.mode (ram l x)) src.length (src.length/8) reached success) :
    PublishSites file l v p (HostPath.mode (ram l x)) src.length (src.length/8)
      (name (ram l x) s) s reached success := by
  have frame := os v reached success h run
  obtain ⟨_,_,pack,data⟩ := h
  exact pack.trace seed (pack.toDirectory data) installed frame run

/-- From the admitted raw caller to every reached path-bearing syscall,
including any late failed rename or cleanup. Use `p := install ...` and
`installed := rfl` to supply only raw packets. The actual measured size,
mode, committed status and their links to the packets are conclusions. -/
theorem publication (seed : LinuxSeed.verify file = true)
    (ready : HostPath.prepare (ram l x) = some (s,src)) (access : WriteAccess l f x s)
    (installed : p.packName = stageGap file l (name (ram l x) s) p.random)
    (os : Effects file l f x s src p) :
    let m := ram l x
    let mode := HostPath.mode m
    src.length = m 50003 ∧ LinuxMetadata.number mode = m 50000 ∧
    ∃ v reached success, Prepared file l f x s src v ∧
      Trace v p mode src.length (src.length/8) reached success ∧
      PublishSites file l v p mode src.length (src.length/8) (name m s) s reached success ∧
      (success = true ↔ ∃ d, p.handles mode = some d ∧ p.transport d mode src.length (src.length/8)) := by
  have ok := HostPath.prepare_exact.mp ready
  have cap := ok.header.2.2.1
  have room : src.length/8 < 2000000 := by rw [ok.length]; omega
  obtain ⟨v,h⟩ := (prepare_iff seed (fun _ => access)).mp ready
  obtain ⟨reached,success,run⟩ := LinuxMetadata.trace_run v p (HostPath.mode (ram l x))
    src.length (src.length/8)
  refine ⟨ok.length,?_,v,reached,success,h,run,h.sites seed installed os run,run.raw room⟩
  obtain ⟨_,_,pack,_⟩ := h
  exact pack.mode_number

end FormLang.Stage2.LinuxPath
