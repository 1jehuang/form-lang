import FormLang.Stage2.LinuxPathStage
import FormLang.Stage2.LinuxMetadataFrame

/-! Realizing `LinuxMetadata.Gap` between getrandom and the exclusive
open. `Commands` refers only to two decoded runs and the intervening
caller stores. It says nothing about path contents or preserved words.
`stageGap` selects the unique terminal state on its proved domain. Its
identity extension elsewhere is for totality of `Gap`, *not* an assertion
about execution with missing mappings or a corrupt caller. A short reply
branches to `close_parent`, so does not need this extension or any hits. -/
namespace FormLang.Stage2.LinuxPath
open Artifact (Bytes)
open Backend.X64 (XSt)
open LinuxPack (Layout Returns image)
open LinuxMetadata (Gap Cursor Returned Plan Opened Ran OpenPath OpenFrame Passive)
open LinuxFile (Reply)
open LinuxPort (addr word)
open HostPath (Memory Parts)

def Commands (file : Bytes) (l : Layout) (f ptr : Nat) (x z : XSt) : Prop :=
  ∃ y, Returns (image file) (issue f x unpackRandom) y ∧
    Returns (image file) (issue f (stageBuf l y) (stageRequest l y ptr)) z

variable {file target : Bytes} {l : Layout} {f ptr i : Nat} {x y z w : XSt}
  {m : Memory} {s : Parts} {r : Reply} {t : Returned r} {p : Plan} {u : Cursor} {a : Opened p}

theorem StagePack.commands (h : StagePack file l f x ptr target y z) : Commands file l f ptr x z :=
  ⟨_,h.expanded.command.run,h.packed.run⟩

theorem Commands.unique (h : Commands file l f ptr x z) (g : Commands file l f ptr x w) : z = w := by
  obtain ⟨_,first,second⟩ := h
  obtain ⟨_,other,last⟩ := g
  obtain rfl := first.unique other
  exact second.unique last

/-- Applies equally to a separately supplied trace if it runs exactly the
same commands, without assuming any postcondition about its destination. -/
theorem Commands.exact (h : Commands file l f (name m s) x z) (seed : LinuxSeed.verify file = true)
    (valid : HostPath.Valid m (m 50001) (m 50000) s)
    (first : ram l x (name m s) = m (name m s)) (maps : StageAccess l f x (name m s)) :
    ∃ y, StagePack file l f x (name m s) s.name y z := by
  obtain ⟨v,w,ran⟩ := stage_run seed valid first maps
  rw [h.unique ran.commands]
  exact ⟨v,ran⟩

private structure Domain (file : Bytes) (l : Layout) (ptr : Nat) {r : Reply} (t : Returned r) : Prop where
  seed : LinuxSeed.verify file = true
  full : t.value = 16
  maps : StageAccess l r.frame t.x ptr
  caller : ∃ m s, ptr = name m s ∧ HostPath.Valid m (m 50001) (m 50000) s ∧ ram l t.x ptr = m ptr

private theorem Domain.exists (d : Domain file l ptr t) : ∃ z, Commands file l r.frame ptr t.x z := by
  obtain ⟨m,s,rfl,valid,first⟩ := d.caller
  obtain ⟨_,z,h⟩ := stage_run d.seed valid first d.maps
  exact ⟨z,h.commands⟩

-- This choice projects a deterministic RET state, not an oracle for a
-- desired name or return status. `Commands.unique` rules out substitutes.
private noncomputable def finish (file : Bytes) (l : Layout) (ptr : Nat) {r : Reply}
    (t : Returned r) : XSt := by
  classical
  exact if d : Domain file l ptr t then Classical.choose d.exists else t.x

private theorem Domain.ran (d : Domain file l ptr t) :
    Commands file l r.frame ptr t.x (finish file l ptr t) := by
  rw [finish,dite_eq_left d]
  exact Classical.choose_spec d.exists

private theorem finish_spec (file l ptr) (t : Returned r) :
    finish file l ptr t = t.x ∨ ∃ target y,
      StagePack file l r.frame t.x ptr target y (finish file l ptr t) := by
  by_cases d : Domain file l ptr t
  · obtain ⟨m,s,rfl,valid,first⟩ := d.caller
    exact .inr ⟨s.name,d.ran.exact d.seed valid first d.maps⟩
  · exact .inl (by rw [finish,dite_eq_right d])

/-- Install as `Plan.packName` at the saved `name` register. The
arguments and status at 9980..9987 are preserved by proof. -/
noncomputable def stageGap (file : Bytes) (l : Layout) (ptr : Nat) (r : Reply) : Gap r where
  resume := finish file l ptr
  ready t := by
    rcases finish_spec file l ptr t with eq | ⟨_,_,run⟩
    · rw [eq]; exact t.hit.read
    · exact run.packed.launch.page.read
  kept t i lo hi := by
    rcases finish_spec file l ptr t with eq | ⟨_,_,run⟩
    · rw [eq]
    · have frame := run.frame (i := i) (by unfold Untouched; omega)
      unfold ram at frame
      rw [run.packed.start.bank i lo (by omega)] at frame
      exact frame

theorem stageGap_run (seed : LinuxSeed.verify file = true)
    (valid : HostPath.Valid m (m 50001) (m 50000) s) (full : t.value = 16)
    (first : ram l t.x (name m s) = m (name m s)) (maps : StageAccess l r.frame t.x (name m s)) :
    ∃ y, StagePack file l r.frame t.x (name m s) s.name y ((stageGap file l (name m s) r).next t).x := by
  have d : Domain file l (name m s) t := ⟨seed,full,maps,m,s,rfl,valid,first⟩
  exact d.ran.exact seed valid first maps

/-- On the actual full reply, the payload determines every byte of the
name, with no assumption about a preexisting stage slot. -/
theorem stageGap_reply (seed : LinuxSeed.verify file = true)
    (valid : HostPath.Valid m (m 50001) (m 50000) s) (ran : Ran u .random r t)
    (full : t.value = 16) (first : ram l t.x (name m s) = m (name m s))
    (maps : StageAccess l r.frame t.x (name m s)) :
    CString l ((stageGap file l (name m s) r).next t).x (addr 53000)
      (HostPath.stageName s.name (random l r.x)) := by
  obtain ⟨_,done⟩ := stageGap_run seed valid full first maps
  rw [← random_reply ran maps.unpack.launch.bank]
  exact done.sibling

theorem stageGap_frame (file l ptr) (t : Returned r) (off : Untouched i) :
    ram l ((stageGap file l ptr r).next t).x i = ram l t.x i := by
  change ram l (finish file l ptr t) i = _
  rcases finish_spec file l ptr t with eq | ⟨_,_,run⟩
  · rw [eq]
  · exact run.frame off

theorem stageGap_keeps (file l ptr) (t : Returned r) :
    Keeps l t.x ((stageGap file l ptr r).next t).x 10000000 14000000 := by
  intro j lo _
  exact stageGap_frame _ _ _ t (by unfold Untouched; omega)

/-- A pointwise frame premise suitable for a caller's larger scratch
proof. Only the actual syscalls and two stat-mode destinations remain. -/
def OpenOS (aWord : Nat) (u : Cursor) {p : Plan} (a : Opened p) : Prop :=
  ∀ d v t g, OpenPath u a d v t g →
    Passive aWord u .directory p.directory ∧
    Passive aWord d.next (.target d.value) p.prior.reply ∧ aWord ≠ p.prior.phys (addr 55000) ∧
    Passive aWord (p.prior.next v) .random p.random ∧
    Passive aWord (p.packName.next t) (.create d.value) p.create ∧
    Passive aWord g.next (.descriptor g.value) p.first.reply ∧ aWord ≠ p.first.phys (addr 55000)

theorem openFrame (installed : p.packName = stageGap file l ptr p.random)
    (lo : 10000000 ≤ i) (hi : i < 14000000) (os : OpenOS (l.phys (addr i)) u a) :
    OpenFrame (l.phys (addr i)) u a := by
  intro d v t g path
  obtain ⟨dir,old,one,rand,create,stat,two⟩ := os d v t g path
  refine ⟨dir,old,one,rand,?_,create,stat,two⟩
  rw [installed]
  exact stageGap_keeps file l ptr t i lo hi

end FormLang.Stage2.LinuxPath
