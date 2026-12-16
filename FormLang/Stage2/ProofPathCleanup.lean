import FormLang.Stage2.ProofPathService

/-! Raw packet classification of the private-name effect. In particular
state 6 may skip state 8. A failed first descriptor stat after exclusive
creation goes directly to unlink. Reading just the unlink return, the
state-6 packet or a generic cleanupOK flag would be unsound. -/
namespace FormLang.Stage2.ProofGate.Egress
open LinuxMetadata (Plan Cursor Opened Returned Release regular identical)
open LinuxPath
open LinuxPack (Layout)
open HostPath (Parts stageName)
open Artifact (Bytes)

variable {p : Plan} {a : Opened p} {l : Layout} {v y : Cursor} {seed target : Bytes}
  {ptr size last : Nat} {s : Parts} {reached : Option (Opened p × Cursor)}

instance (p : Plan) : Decidable (Created p) := by unfold Created; infer_instance

/-- Full transfer through state 6 followed by a *different* regular
sibling. A dirty packet for an unreached state 6 cannot cause a skip. -/
def Skip {p : Plan} (a : Opened p) (size last : Nat) :=
  p.w.x.r 0 = size ∧ p.attributes a.toHandles .regular size ∧ p.compared size last ∧
  regular (p.sibling.reply.x.r 0) p.sibling.raw ∧ ¬identical p.sibling.raw.id a.created

instance (a : Opened p) (size last) : Decidable (Skip a size last) := by
  unfold Skip LinuxMetadata.Plan.attributes LinuxMetadata.Plan.compared
  infer_instance

def Unlink {p : Plan} (reached : Option (Opened p × Cursor)) (size last : Nat) : Prop :=
  Created p ∧ match reached with
  | none => True
  | some (a,_) => ¬ Skip a size last ∧ p.cleanup.entry = some (some a.created)

instance (r : Option (Opened p × Cursor)) (size last) : Decidable (Unlink r size last) := by
  unfold Unlink
  cases r <;> infer_instance

/-- The original close and the exact reached unlink pointer, even if
unlinkat subsequently fails. -/
theorem early (sites : OpeningSites seed l v p .regular none ptr s) (made : Created p) :
    ∃ z c, LinuxMetadata.Transfer (p.first.next z) .close (p.create.x.r 0) 0 p.c c ∧
      Removal l p c.next (p.directory.x.r 0) s.name := by
  obtain ⟨dir,prev,full,fd⟩ := made
  obtain ⟨d,call,rest⟩ := sites
  rw [call.ran.value,ite_eq_right (Nat.not_lt.mpr dir)] at rest
  obtain ⟨t,old,rest⟩ := rest
  rw [old.ran.value,old.ran.fields] at rest
  split at rest
  · rename_i no; rw [no] at prev; contradiction
  obtain ⟨r,⟨u,sys,_⟩,rest⟩ := rest
  rw [sys.ran.value,ite_eq_left full] at rest
  obtain ⟨_,f,create,rest⟩ := rest
  rw [create.ran.value,ite_eq_right (Nat.not_lt.mpr fd)] at rest
  obtain ⟨z,_,tail⟩ := rest
  split at tail
  · contradiction
  obtain ⟨⟨c,close,unlink⟩,_⟩ := tail
  exact ⟨z,c,close,unlink⟩

private theorem rechecked (sites : RecheckSites l a v .regular false target) :
    ∃ x, CleanupSites l a x target := by
  obtain ⟨t,_,rest⟩ := sites
  split at rest
  · obtain ⟨r,_,tail⟩ := rest
    split at tail
    · cases tail.2
    exact ⟨_,tail.1⟩
  exact ⟨_,rest.1⟩

/-- The two fail-stop continuations of a write. Skip releases the parent
without a state-8 lookup. Otherwise that lookup selects unlink or release. -/
def Last (l : Layout) {p : Plan} (a : Opened p) (size last : Nat) (target : Bytes) : Prop :=
  if Skip a size last then
    ∃ x t, PathCall l x (.sibling a.parent) p.sibling.reply t 53000
        (stageName target (random l p.random.x)) ∧ Release p (p.sibling.next t) a.parent
  else ∃ x, CleanupSites l a x target

private theorem committed (sites : CommitSites l a v .regular false target)
    (full : p.w.x.r 0 = size) (attr : p.attributes a.toHandles .regular size)
    (cmp : p.compared size last) : Last l a size last target := by
  obtain ⟨t,stat,rest⟩ := sites
  rw [stat.ran.value,stat.ran.fields] at rest
  unfold Last
  split at rest
  · rename_i reg
    split at rest
    · rename_i same
      rw [ite_eq_right (fun h : Skip a size last => h.2.2.2.2 same)]
      exact rechecked rest
    · rename_i diff
      rw [ite_eq_left (show Skip a size last from ⟨full,attr,cmp,reg,diff⟩)]
      exact ⟨v,t,stat,rest.1⟩
  · rename_i bad
    rw [ite_eq_right (fun h : Skip a size last => bad h.2.2.2.1)]
    exact ⟨_,rest.1⟩

private theorem abort (sites : AbortSites l a v size false target) (go : ¬Skip a size last) :
    Last l a size last target := by
  rw [Last,ite_eq_right go]
  obtain ⟨c,_,cleanup,_⟩ := sites
  exact ⟨_,cleanup⟩

theorem late (sites : StageSites l a y .regular size last false target) (room : last < 2000000) :
    Last l a size last target := by
  obtain ⟨w,wr,rest⟩ := sites
  have count : LinuxFile.passes p.w.frame w.x .write a.fd size = true ↔ p.w.x.r 0 = size :=
    (LinuxFile.Ran.outcome wr a.start.hit p.w.hit).passes_iff .write a.fd size
  split at rest
  case isFalse bad => exact abort rest.2 fun h => bad (count.mpr h.1)
  rename_i wrote
  obtain ⟨b,check,tail⟩ := rest
  split at tail
  case isFalse bad => exact abort tail fun h => bad (check.attributes.mpr h.2.1)
  rename_i valid
  obtain ⟨u,c,pair,tail⟩ := tail
  have eq := LinuxMetadata.compared_iff (a := a) (y := y) room pair
  split at tail
  · rename_i pass
    exact committed tail (count.mp wrote) (check.attributes.mp valid) (eq.mp pass)
  · rename_i fail
    rw [Last,ite_eq_right (fun h : Skip a size last => fail (eq.mpr h.2.2.1))]
    exact ⟨_,tail.1⟩

/-- If the failed branch counts an unlink, produce its actual pointer,
reply and release. No syscall is inferred just from a packet value. -/
theorem removal (sites : PublishSites seed l v p .regular size last ptr s reached false)
    (trace : LinuxMetadata.Trace v p .regular size last reached false) (room : last < 2000000)
    (h : Unlink reached size last) :
    ∃ x, Removal l p x (p.directory.x.r 0) s.name := by
  cases reached with
  | none =>
    obtain ⟨_,_,_,unlink⟩ := early sites.early h.1
    exact ⟨_,unlink⟩
  | some pair =>
    obtain ⟨a,y⟩ := pair
    have opening : LinuxMetadata.Opening v p .regular (some a) := trace.1
    have seen : StageSites l a y .regular size last false s.name := sites.late.2
    have lastCall := late seen room
    have ok : ¬Skip a size last ∧ p.cleanup.entry = some (some a.created) := h.2
    rw [Last,ite_eq_right ok.1] at lastCall
    obtain ⟨x,t,_,tail⟩ := lastCall
    rw [ite_eq_left ok.2,opening.saved.1] at tail
    exact ⟨_,tail⟩

end FormLang.Stage2.ProofGate.Egress
