import FormLang.Stage2.LinuxPathOpening
import FormLang.Stage2.LinuxPathTrace

/-! Complete publication-site path evidence for an existing metadata trace.
These are byte-string and pointer results only. The OS's interpretation of
those bytes, the pinned parent and other `LinuxMetadata.Pinned` assumptions
are not derived here. In particular a distinct sibling need not be fresh. -/
namespace FormLang.Stage2.LinuxPath
open Artifact (Bytes)
open Backend.X64 (XSt)
open LinuxPack (Layout)
open LinuxPort (addr)
open LinuxMetadata (Cursor Plan Opened Trace Returned Release)
open HostPath (Parts)
open HostFile (Mode)

variable {file : Bytes} {l : Layout} {f ptr size last : Nat} {x y z : XSt} {s : Parts}
  {v : Cursor} {p : Plan} {mode : Mode} {a : Opened p} {success : Bool}
  {reached : Option (Opened p × Cursor)}

/-- On a reached write, project the four earlier syscalls and intervening
pack commands with the actual saved descriptors and getrandom response. -/
theorem OpeningSites.issued (h : OpeningSites file l v p mode (some a) ptr s) :
    ∃ d t r g y, PathCall l v .directory p.directory d 51000 s.parent ∧
      PathCall l d.next (.target d.value) p.prior.reply t 52000 s.name ∧
      RandomCall (p.prior.next t) p.random r ∧ r.value = 16 ∧
      StagePack file l p.random.frame r.x ptr s.name y (p.packName.next r).x ∧
      PathCall l (p.packName.next r) (.create d.value) p.create g 53000
        (HostPath.stageName s.name (random l p.random.x)) ∧ d.value = a.parent ∧ g.value = a.fd := by
  obtain ⟨d,dir,rest⟩ := h
  split at rest
  case isTrue => cases rest
  obtain ⟨t,stat,tail⟩ := rest
  split at tail
  · cases tail.2
  obtain ⟨r,rand,rest⟩ := tail
  split at rest
  case isFalse => cases rest.2
  rename_i full
  obtain ⟨⟨u,pack⟩,g,create,tail⟩ := rest
  split at tail
  case isTrue => cases tail.2
  obtain ⟨_,_,endStep⟩ := tail
  split at endStep
  · cases Option.some.inj endStep
    exact ⟨d,t,r,g,u,dir,stat,rand,full,pack,create,rfl,rfl⟩
  · cases endStep.2

/-- Kernel frames concern only reached calls. Even an opening failure
carries the path evidence for the prefix that actually ran. -/
structure PublishFrame (l : Layout) (v : Cursor) (p : Plan) (mode : Mode) (size last ptr : Nat)
    (reached : Option (Opened p × Cursor)) : Prop where
  early : OpeningFrame l v p mode ptr
  late : ∀ a u, reached = some (a,u) → StageFrame l a u mode size last

structure PublishSites (file : Bytes) (l : Layout) (v : Cursor) (p : Plan) (mode : Mode)
    (size last ptr : Nat) (s : Parts) (reached : Option (Opened p × Cursor)) (success : Bool) : Prop where
  early : OpeningSites file l v p mode (reached.map Prod.fst) ptr s
  late : match reached with
    | none => success = false
    | some (a,u) => Live l a.start s.name (random l p.random.x) ∧
        StageSites l a u mode size last success s.name

/-- No relation between initial packed bytes and requested bytes, or
between the random suffix and a preselected name, is a premise. -/
theorem WritePack.trace (h : WritePack file l f x s y z) (seed : LinuxSeed.verify file = true)
    (gap : ToDirectory l z v (name (ram l x) s))
    (installed : p.packName = stageGap file l (name (ram l x) s) p.random)
    (os : PublishFrame l v p mode size last (name (ram l x) s) reached)
    (run : Trace v p mode size last reached success) :
    PublishSites file l v p mode size last (name (ram l x) s) s reached success := by
  obtain ⟨sites,after⟩ := h.opening seed gap installed os.early run.1
  refine ⟨sites,?_⟩
  cases reached with
  | none => exact run.2
  | some pair =>
    obtain ⟨a,u⟩ := pair
    have live := after a rfl
    exact ⟨live,live.stage (os.late a u rfl) run.2⟩

/-- The exact commit point of any reported success, with the parent
from the directory reply. Both stat calls and rename use the two paths
proved from the split and the actual random packet. -/
theorem PublishSites.committed (h : PublishSites file l v p mode size last ptr s reached true)
    (run : Trace v p mode size last reached true) :
    let parent := p.directory.x.r 0
    ∃ c : Returned p.c, ∃ t d r,
      PathCall l c.next (.sibling parent) p.sibling.reply t 53000
        (HostPath.stageName s.name (random l p.random.x)) ∧
      PathCall l (p.sibling.next t) (.target parent) p.target.reply d 52000 s.name ∧
      RenameCall l (p.target.next d) parent mode p.rename r s.name (random l p.random.x) ∧
      r.value = 0 ∧ Release p r.next parent := by
  cases reached with
  | none => exact absurd (show true = false from run.2) (by decide)
  | some pair =>
    obtain ⟨a,u⟩ := pair
    have opened : LinuxMetadata.Opening v p mode (some a) := run.1
    have late : StageSites l a u mode size last true s.name := h.late.2
    obtain ⟨c,commit⟩ := late.committed
    dsimp only
    rw [← opened.saved.1]
    exact ⟨c,commit.issued⟩

end FormLang.Stage2.LinuxPath
