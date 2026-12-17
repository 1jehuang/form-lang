import FormLang.Stage2.LinuxStartPublisher

/-!
# What the command installed under local synchronous storage

All storage conditions are on the concrete syscall trace, after the
trace has been derived. In particular no inputs prescribe a successful
transfer or that the candidate and the on-disk bytes agree. The private
stage is not identified with the public-only install projection.
-/
namespace FormLang.Stage2.LinuxStart
open Artifact (Bytes)
open LinuxExec (State returnIP)
open HostPort (Deep Window Event Action)
open HostedDriver (Build Transfer Thread Conclusion service implementation)
open HostedFile.Journal
open HostedFile.Install (Device)
open HostFile (Directory)
open ProofGate (receiptAny)
open ProofInbox (regular)

universe v
variable {j : Build} {w : Window} {prog file : Bytes} {x final : State} {k : Transfer}
  {logs pre : List Event} {ev : Event} {snap : TermQuote.Snapshot} {rs : List Row}
  {d : Deep w 256} {e : Deep d.host 256}

variable {dir : Directory} {device : Device} {xs : List Exchange}

namespace Issued
variable (h : Issued.{v} j d e prog x final k logs pre ev snap file rs)
include h

/-- The public name is constant until the successful rename. Every raw
prefix, including one inside the cleanup sequence, has an exact private
entry and preserves unrelated names. -/
theorem at_prefix (os : Storage e.host dir device (exchanges rs))
    (hp : List.IsPrefix xs (exchanges rs)) :
    let actual := observe e.host dir device xs
    let tmp := stage j.target j.wr
    actual.entries (target j.target) =
      (if renamed xs then some file else dir (target j.target)) ∧
    actual.entries tmp = (xs.filterMap Exchange.change).foldl (staged device) (dir tmp) ∧
    ∀ k, k ≠ target j.target → k ≠ tmp → actual.entries k = dir k := by
  obtain ⟨_,_,pub⟩ := h.publication.2
  obtain ⟨entry,frame⟩ := pub.at_prefix (d := dir) (f := device) hp
  refine ⟨entry.trans ?_,pub.stage_at hp,frame⟩
  split
  · rename_i yes
    have commit : renamed (exchanges rs) = true := by
      obtain ⟨s,atS,succeeded⟩ := List.any_eq_true.mp yes
      exact List.any_eq_true.mpr ⟨s,hp.subset atS,succeeded⟩
    rw [(pub.contents os commit).2.2]
  rfl

/-- Agree with HostFile.install on every public key, even on a failed
publish. A stage can remain after failure. A failed directory close
cannot undo a successful rename. -/
theorem final_state (os : Storage e.host dir device (exchanges rs)) :
    let actual := observe e.host dir device (exchanges rs)
    let result := HostedDriver.publicResult dir j.target file j.wr device
    actual.binding = none ∧
    actual.entries (target j.target) =
      (if (final.reg .rdi).toNat = 0 then some file else dir (target j.target)) ∧
    (result.1 = true ↔ (final.reg .rdi).toNat = 0) ∧
    (∀ k, k ≠ stage j.target j.wr → actual.entries k = result.2 k) ∧
    ((final.reg .rdi).toNat = 0 → actual.entries (stage j.target j.wr) = none ∧
      device.writeError = none ∧ device.readError = none ∧ device.contents = file) := by
  obtain ⟨_,_,pub⟩ := h.publication.2
  obtain ⟨ok,entry,other,_⟩ := h.submission.projection h.command (pub.storage os)
  obtain ⟨actual,_,frame⟩ := h.at_prefix os (List.prefix_refl _)
  have agree : (observe e.host dir device (exchanges rs)).entries (target j.target) =
      (if (final.reg .rdi).toNat = 0 then some file else dir (target j.target)) := by
    simpa only [h.success] using actual
  refine ⟨pub.released,agree,ok,?_,?_⟩
  · intro name fresh
    by_cases same : name = target j.target
    · subst name; exact agree.trans entry.symm
    exact (frame name same fresh).trans (other name same fresh).symm
  intro yes
  have move := h.success.mp yes
  have renamedOk := (renamed_iff pub.schedule).mp ((pub.renamed_at (List.prefix_refl _)).mp move)
  have opened := renamedOk.1
  simp only [moving,HostedFile.Write.started,Bool.and_eq_true] at opened
  exact ⟨by rw [pub.private_entry,ite_eq_left opened.1.1.1.1,ite_eq_left (Or.inl renamedOk)],
    pub.contents os move⟩

/-- Consume the entry obtained by replay, not a separately assumed
candidate. This proves the same mounted receipt and cold-consumer
relation as the abstract projection, now on the syscall interpretation. -/
theorem consume (os : Storage e.host dir device (exchanges rs)) (exit : (final.reg .rdi).toNat = 0)
    {bytes : Bytes} (lookup : (observe e.host dir device (exchanges rs)).entries (target j.target) =
      some bytes) : bytes = file ∧ device.contents = bytes ∧ Cold j ev bytes ∧
      receiptAny j.seed (regular j.world) j.input.path (transcript j ev) bytes = true := by
  obtain ⟨_,entry,_,_,clear⟩ := h.final_state os
  rw [ite_eq_left exit] at entry
  cases Option.some.inj (entry.symm.trans lookup)
  exact ⟨rfl,(clear exit).2.2.2,h.submission.cold,h.submission.mounted⟩

end Issued

/-- No plan decision, candidate, journal, OS success or successful exit
is required. On a compiler refusal there is no output slot invocation,
not just a failed attempt at installation. -/
theorem Completed.journal (run : Completed.{v} j w prog x final k logs) :
    (k.result 75 ≠ 0 ∧ (final.reg .rdi).toNat = 1 ∧ k.packets = [] ∧
      ∀ ev ∈ k.issued ++ logs, ev.command ≠ 20) ∨
    ∃ d : Deep w 256, ∃ e : Deep d.host 256, ∃ pre ev snap file rs,
      Issued.{v} j d e prog x final k logs pre ev snap file rs := by
  cases run.decision with
  | refused bad one empty no => exact .inl ⟨bad,one,empty,no⟩
  | submitted sub =>
    obtain ⟨d,e,rs,h⟩ := run.issued sub
    exact .inr ⟨d,e,_,_,_,_,rs,h⟩

end FormLang.Stage2.LinuxStart
