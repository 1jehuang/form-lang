import FormLang.Stage2.HostedCompileMounted
import FormLang.Stage2.HostedCompileSiblingName

/-!
# Consume one terminated name and its mounted source

The two writes of the name go to distinct destinations. Only the copy
in the record arena survives the next sibling. The remaining request
words must survive both the caller and the nested file service.
-/
namespace FormLang.Stage2.HostedCompile
open SelfHost SelfHost.Stage1 ProofDriver
open LinuxExec.Staging (window)
open LinuxExec (view)
open LinuxSeed (guestWords)
open ProofImports (File Snapshot)
open ProofInbox (cursor records)

variable {files : List File} {xs : List Nat} {a : Nat} {m g : RAM} {s : St}

namespace Resolve
open HostedProof (reply Reset Guest Dispatch guest_reply reply_low)
open Assemble (counter)

variable {i : Nat} {t : St}
open ProofInbox (Path Root suffix cursor records wire Batch ReadCall ReadRounds observations)
open SiblingName (Apart)
open ProofJobs (Cells)
open Artifact (Bytes)

variable {seed : Bytes} {q : Path} {r : Root} {u : St} {more : List File}
open ProofImports (stems)

variable {src imp root : Cells} {e : ProofInbox.Metadata.Inputs} {world : ProofInbox.Directory}
  {es fs : List Event} {obs : ProofInbox.Observations}
open ProofGate (From)
open ProofSource (Plan Planned)
open ProofImports (Resolved)
variable {p : Plan}
open ProofInbox (Directory sibling data limit source)
open ProofInbox.Metadata (Inputs)
open ProofGate.Ingress (Page)
open HostedFile (WriteReplies)
variable {page : Page} {wr : WriteReplies} {ev : Event} {d n : Nat}

variable {name : Cells} {f : HostedFile.St} {regs0 : Fin 21 → Nat}
  {before after prior : List File}

theorem wire_cons (name src : Cells) (more : List File) :
    wire (stems ((name,src) :: more)) = (name ++ [0]) ++ wire (stems more) := by
  simp only [ProofInbox.wire,stems,List.map_cons,List.flatMap_cons]

namespace Queue
variable (h : Queue s q r files ((name,src)::more))
include h

theorem split : At s.mem (s.regs R.start) (name ++ [0]) ∧
    At s.mem (s.regs R.start + name.length + 1) (wire (stems more)) ∧
    s.regs R.start + name.length + 1 + (wire (stems more)).length = s.regs R.last := by
  have data := h.unread
  have sizes := h.last
  rw [wire_cons,At_append,List.length_append,List.length_singleton,← Nat.add_assoc] at data
  simp only [wire_cons,List.length_append,List.length_singleton,← Nat.add_assoc] at sizes
  exact ⟨data.1,data.2,sizes⟩

theorem pre (fit : ProofInbox.Fits files) (guard : ProofInbox.guards r.dir (cursor files) name = true) :
    SiblingName.Input s q r files name :=
  ⟨h.valid,(ProofInbox.guards_iff.mp guard).1,guard,fit,h.split.1,h.low,
    Nat.le.intro h.split.2.2,h.high,h.free,h.left,h.bound,h.name,h.root,h.literal,h.rootApart,h.literalApart⟩

variable (prepared : SiblingName.Prepared s t r files name)
include prepared

theorem header (fit : ProofInbox.Fits files) (guard : ProofInbox.guards r.dir (cursor files) name = true) :
    SiblingFile.Input t name r.dir files := by
  have path := h.valid.raw
  have clean := h.valid.clean
  rw [path] at clean
  have dir : 0 ∉ r.dir := fun hit => clean (List.mem_append_left _ hit)
  have order := h.split.2.2
  have last : t.regs R.last = s.regs R.last := prepared.regs _ (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  exact ⟨(ProofInbox.guards_iff.mp guard).1,dir,fit,guard,prepared.free,
    (prepared.regs _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)).trans h.left,by rw [last,prepared.start]; omega,prepared.words,prepared.mode,
    prepared.path,prepared.dest,prepared.limit,prepared.width⟩

private theorem preserve (room : data (cursor files) name < 2497152 - 1) : Fixed t q r := by
  refine h.toFixed.keep ?_ ?_
  · intro j hj
    apply prepared.regs <;> rintro rfl <;> revert hj <;> unfold live <;> decide
  · intro i cell
    have lo : 400000 ≤ (cursor files).free := Nat.le_add_right _ _
    unfold protectedCell at cell
    apply prepared.frame <;> omega

private theorem old : At t.mem 400000 ((cursor files).image ++ name ++ [0]) := by
  rw [List.append_assoc,At_append]
  refine ⟨At_frame h.data ?_,prepared.record⟩
  intro i lo hi
  exact prepared.frame i (by omega) (by omega) (by omega) (.inl hi)

variable (read : SiblingFile.Served t e name r.dir files world src regs0 wr u f es)
include read

theorem placed : Fixed u q r ∧ Arguments s u := by
  have lo := read.input.low
  have hi : u.regs R.free < 2497152 := read.cursor_eq.1.symm ▸ read.fits.room
  have above := read.input.high
  refine ⟨(h.preserve prepared above).keep ?_ ?_,?_⟩
  · intro j hj
    apply read.regs <;> rintro rfl <;> revert hj <;> unfold live <;> decide
  · intro i cell
    unfold protectedCell at cell
    refine read.frame i ⟨?_,?_,?_,?_,?_⟩ ?_ ?_ <;> omega
  · intro i cell
    unfold DriverWord at cell
    have caller : HostedFile.Caller i := by constructor <;> omega
    have lower : 400000 ≤ (cursor files).free := Nat.le_add_right _ _
    exact (read.frame i caller (by omega) (.inl (by omega))).trans
      (prepared.frame i (by omega) (by omega) (by omega) (.inl (by omega)))

theorem next : Queue u q r (files ++ [(name,src)]) more := by
  have inc := prepared.start
  have pos := h.low
  have hi := read.input.high
  have last : t.regs R.last = s.regs R.last := prepared.regs _ (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  refine ⟨⟨(h.placed prepared read).1,read.record (h.old prepared),read.cursor_eq.1,read.cursor_eq.2⟩,
    ?_,?_,?_,read.unread (by omega) ?_⟩
  · rw [read.start]; omega
  · rw [read.start,inc,read.last,last]; exact h.split.2.2
  · rw [read.last,last]; exact h.high
  · rw [inc]
    refine At_frame h.split.2.1 ?_
    intro i lo _
    exact prepared.frame i (by omega) (by omega) (by omega) (.inr (by omega))

end Queue

end Resolve
end FormLang.Stage2.HostedCompile
