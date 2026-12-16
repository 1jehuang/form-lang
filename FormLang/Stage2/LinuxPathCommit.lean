import FormLang.Stage2.LinuxPathLive

/-! Late path events. State 6 inspects the private name, state 7 the
original target, and state 8 inspects the private name again on cleanup.
Every conditional uses that particular call's response. An unlink is
neither required nor permitted as a replacement for a failed rename. -/
namespace FormLang.Stage2.LinuxPath
open Artifact (Bytes)
open LinuxPack (Layout)
open LinuxMetadata (Cursor Plan Opened Ran Cleanup Rename Recheck Commit Release regular identical unchanged)
open HostFile (Mode)

variable {p : Plan}

def CleanupFrame (l : Layout) (a : Opened p) (v : Cursor) : Prop :=
  p.cleanup.entry = some (some a.created) → StatFrame l v (.sibling a.parent) p.cleanup

def RenameFrame (l : Layout) (a : Opened p) (v : Cursor) (mode : Mode) : Prop :=
  ∀ r, Ran v (.rename a.parent mode) p.rename r → r.value ≠ 0 →
    MetaFrame l v (.rename a.parent mode) p.rename ∧ CleanupFrame l a r.next

def RecheckFrame (l : Layout) (a : Opened p) (v : Cursor) (mode : Mode) : Prop :=
  StatFrame l v (.target a.parent) p.target ∧
  ∀ t, Ran v (.target a.parent) p.target.reply t →
    if unchanged a.prior t.value (p.target.fields t) then RenameFrame l a (p.target.next t) mode
    else CleanupFrame l a (p.target.next t)

def CommitFrame (l : Layout) (a : Opened p) (v : Cursor) (mode : Mode) : Prop :=
  ∀ s, Ran v (.sibling a.parent) p.sibling.reply s →
    if regular s.value (p.sibling.fields s) then
      identical (p.sibling.fields s).id a.created →
        StatFrame l v (.sibling a.parent) p.sibling ∧ RecheckFrame l a (p.sibling.next s) mode
    else StatFrame l v (.sibling a.parent) p.sibling ∧ CleanupFrame l a (p.sibling.next s)

def CleanupSites (l : Layout) (a : Opened p) (v : Cursor) (target : Bytes) : Prop :=
  ∃ s, PathCall l v (.sibling a.parent) p.cleanup.reply s 53000
      (HostPath.stageName target (random l p.random.x)) ∧
    if p.cleanup.entry = some (some a.created) then Removal l p (p.cleanup.next s) a.parent target
    else Release p (p.cleanup.next s) a.parent

def RenameSites (l : Layout) (a : Opened p) (v : Cursor) (mode : Mode) (success : Bool)
    (target : Bytes) : Prop :=
  ∃ r, RenameCall l v a.parent mode p.rename r target (random l p.random.x) ∧
    if r.value = 0 then Release p r.next a.parent ∧ success = true
    else CleanupSites l a r.next target ∧ success = false

def RecheckSites (l : Layout) (a : Opened p) (v : Cursor) (mode : Mode) (success : Bool)
    (target : Bytes) : Prop :=
  ∃ t, PathCall l v (.target a.parent) p.target.reply t 52000 target ∧
    if unchanged a.prior t.value (p.target.fields t) then
      RenameSites l a (p.target.next t) mode success target
    else CleanupSites l a (p.target.next t) target ∧ success = false

def CommitSites (l : Layout) (a : Opened p) (v : Cursor) (mode : Mode) (success : Bool)
    (target : Bytes) : Prop :=
  ∃ s, PathCall l v (.sibling a.parent) p.sibling.reply s 53000
      (HostPath.stageName target (random l p.random.x)) ∧
    if regular s.value (p.sibling.fields s) then
      if identical (p.sibling.fields s).id a.created then
        RecheckSites l a (p.sibling.next s) mode success target
      else Release p (p.sibling.next s) a.parent ∧ success = false
    else CleanupSites l a (p.sibling.next s) target ∧ success = false

variable {l : Layout} {a : Opened p} {v : Cursor} {target : Bytes} {mode : Mode} {success : Bool}

theorem Live.cleanup (h : Live l v target (random l p.random.x))
    (os : CleanupFrame l a v) (ran : Cleanup a v) : CleanupSites l a v target := by
  obtain ⟨s,stat,tail⟩ := ran.branch
  refine ⟨s,h.pair.stageCall h.apart stat rfl,?_⟩
  split at tail
  · rename_i same
    rw [ite_eq_left same]; exact (h.stat stat (os same)).remove tail
  · rename_i changed
    rw [ite_eq_right changed]; exact tail

theorem Live.rename (h : Live l v target (random l p.random.x))
    (os : RenameFrame l a v mode) (ran : Rename a v mode success) :
    RenameSites l a v mode success target := by
  obtain ⟨r,move,tail⟩ := ran
  refine ⟨r,h.pair.renameCall h.apart move,?_⟩
  split at tail
  · rename_i pass; rw [ite_eq_left pass]; exact tail
  · rename_i fail
    obtain ⟨frame,cleanup⟩ := os r move fail
    rw [ite_eq_right fail]
    exact ⟨(h.next move frame).cleanup cleanup tail.1,tail.2⟩

theorem Live.recheck (h : Live l v target (random l p.random.x))
    (os : RecheckFrame l a v mode) (ran : Recheck a v mode success) :
    RecheckSites l a v mode success target := by
  obtain ⟨t,stat,tail⟩ := ran
  have frame := os.2 t stat
  have next := h.stat stat os.1
  refine ⟨t,h.pair.targetCall h.apart stat,?_⟩
  split at tail
  · rename_i pass
    rw [ite_eq_left pass] at frame ⊢
    exact next.rename frame tail
  · rename_i fail
    rw [ite_eq_right fail] at frame ⊢
    exact ⟨next.cleanup frame tail.1,tail.2⟩

theorem Live.commit (h : Live l v target (random l p.random.x))
    (os : CommitFrame l a v mode) (ran : Commit a v mode success) :
    CommitSites l a v mode success target := by
  obtain ⟨s,stat,tail⟩ := ran
  have frame := os s stat
  refine ⟨s,h.pair.stageCall h.apart stat rfl,?_⟩
  split at tail
  · rename_i pass
    rw [ite_eq_left pass] at frame ⊢
    split at tail
    · rename_i same
      rw [ite_eq_left same]
      exact (h.stat stat (frame same).1).recheck (frame same).2 tail
    · rename_i changed; rw [ite_eq_right changed]; exact tail
  · rename_i fail
    rw [ite_eq_right fail] at frame ⊢
    exact ⟨(h.stat stat frame.1).cleanup frame.2 tail.1,tail.2⟩

/-- The same two pointers at both no-follow rechecks and the actual
rename, irrespective of the unused contents of the command slots. -/
theorem CommitSites.issued (h : CommitSites l a v mode true target) :
    ∃ s t r, PathCall l v (.sibling a.parent) p.sibling.reply s 53000
        (HostPath.stageName target (random l p.random.x)) ∧
      PathCall l (p.sibling.next s) (.target a.parent) p.target.reply t 52000 target ∧
      RenameCall l (p.target.next t) a.parent mode p.rename r target (random l p.random.x) ∧
      r.value = 0 ∧ Release p r.next a.parent := by
  obtain ⟨s,stage,rest⟩ := h
  split at rest
  case isFalse => exact absurd rest.2 (by decide)
  split at rest
  case isFalse => exact absurd rest.2 (by decide)
  obtain ⟨t,stat,rest⟩ := rest
  split at rest
  case isFalse => exact absurd rest.2 (by decide)
  obtain ⟨r,move,rest⟩ := rest
  split at rest
  · exact ⟨s,t,r,stage,stat,move,by assumption,rest.1⟩
  · exact absurd rest.2 (by decide)

end FormLang.Stage2.LinuxPath
