import FormLang.Stage2.LinuxPathSites

/-! Retention from create to commit or cleanup. The kernel obligations
are noninterference at actual SYSCALL boundaries, not statements about
what the strings contain. The status store, stat-mode destination and
all launcher stores have separate alias checks. -/
namespace FormLang.Stage2.LinuxPath
open Artifact (Bytes)
open LinuxPack (Layout)
open LinuxPort (addr)
open LinuxFile (Reply)
open LinuxMetadata (Cursor Returned Ran Transfer Site Stat Passive Quiet Plan Remove Release)

structure Live (l : Layout) (v : Cursor) (target noise : Bytes) : Prop where
  pair : Pair l v.x target noise
  apart : Apart l v.frame 52000 54000

def MetaFrame (l : Layout) (v : Cursor) (k : Site) (r : Reply) : Prop :=
  ∀ i, 52000 ≤ i → i < 54000 → Passive (l.phys (addr i)) v k r

def StatFrame (l : Layout) (v : Cursor) (k : Site) (s : Stat) : Prop :=
  ∀ i, 52000 ≤ i → i < 54000 → StatQuiet (l.phys (addr i)) v k s

def IOFrame (l : Layout) (v : Cursor) (k : LinuxFile.Site) (fd size : Nat) (r : Reply) : Prop :=
  ∀ i, 52000 ≤ i → i < 54000 → Quiet (l.phys (addr i)) v.frame
    (LinuxFile.prepare v.frame v.x k fd size) r

variable {l : Layout} {v : Cursor} {k : Site} {r : Reply} {t : Returned r} {s : Stat}
  {z : Returned s.reply} {target noise : Bytes} {fd size parent : Nat} {p : Plan}

theorem Live.next (h : Live l v target noise) (ran : Ran v k r t) (os : MetaFrame l v k r) :
    Live l t.next target noise :=
  ⟨h.pair.keep (fun _ lo hi => ran.keeps (os _ lo hi)),fun _ lo hi => (os _ lo hi).after⟩

theorem Live.stat (h : Live l v target noise) (ran : Ran v k s.reply z) (os : StatFrame l v k s) :
    Live l (s.next z) target noise := by
  refine ⟨h.pair.keep (fun _ lo hi => stat_keeps ran (os _ lo hi)),?_⟩
  rw [stat_frame]
  exact fun _ lo hi => (os _ lo hi).1.after

theorem Live.io {site : LinuxFile.Site} (h : Live l v target noise)
    (ran : Transfer v site fd size r t) (os : IOFrame l v site fd size r) :
    Live l t.next target noise :=
  ⟨h.pair.keep (fun _ lo hi => ran.keeps (os _ lo hi)),fun _ lo hi => (os _ lo hi).after⟩

/-- Even an unsuccessful unlink receives precisely the private name. -/
def Removal (l : Layout) (p : Plan) (v : Cursor) (parent : Nat) (target : Bytes) : Prop :=
  ∃ z, PathCall l v (.unlink parent) p.unlink z 53000
    (HostPath.stageName target (random l p.random.x)) ∧ Release p z.next parent

theorem Live.remove (h : Live l v target (random l p.random.x)) (ran : Remove p v parent) :
    Removal l p v parent target := by
  obtain ⟨z,unlink,release⟩ := ran
  exact ⟨z,h.pair.stageCall h.apart unlink rfl,release⟩

/-- `create` and the first descriptor query. Before a stage identity
exists a failed descriptor check closes and unlinks without another stat. -/
def CreateFrame (l : Layout) (p : Plan) (v : Cursor) (parent : Nat) : Prop :=
  ∀ g, Ran v (.create parent) p.create g → g.value ≤ 2147483647 →
    MetaFrame l v (.create parent) p.create ∧
    StatFrame l g.next (.descriptor g.value) p.first ∧
    ∀ z, Ran g.next (.descriptor g.value) p.first.reply z →
      LinuxMetadata.regular z.value (p.first.fields z) ≠ true →
      IOFrame l (p.first.next z) .close g.value 0 p.c

def CreateSites (l : Layout) (p : Plan) (v : Cursor) (parent : Nat)
    (prior : Option NativeFileProtocol.Identity) (out : Option (LinuxMetadata.Opened p))
    (target : Bytes) : Prop :=
  ∃ g, PathCall l v (.create parent) p.create g 53000
      (HostPath.stageName target (random l p.random.x)) ∧
    if g.value > 2147483647 then Release p g.next parent ∧ out = none
    else ∃ z, Ran g.next (.descriptor g.value) p.first.reply z ∧
      if LinuxMetadata.regular z.value (p.first.fields z) then
        out = some ⟨⟨parent,prior,g.value,(p.first.fields z).id⟩,z⟩
      else (∃ c, Transfer (p.first.next z) .close g.value 0 p.c c ∧ Removal l p c.next parent target) ∧
        out = none

theorem Live.create {prior out} (h : Live l v target (random l p.random.x))
    (os : CreateFrame l p v parent) (ran : LinuxMetadata.Create p v parent prior out) :
    CreateSites l p v parent prior out target ∧
      ∀ a, out = some a → Live l a.start target (random l p.random.x) := by
  obtain ⟨g,opened,rest⟩ := ran
  have event := h.pair.stageCall h.apart opened rfl
  split at rest
  · rename_i bad
    exact ⟨⟨g,event,by rw [ite_eq_left bad]; exact rest⟩,fun _ eq => by rw [rest.2] at eq; contradiction⟩
  rename_i good
  obtain ⟨openOS,statOS,closeOS⟩ := os g opened (Nat.le_of_not_gt good)
  obtain ⟨z,stat,tail⟩ := rest
  have after := (h.next opened openOS).stat stat statOS
  split at tail
  · rename_i pass
    refine ⟨⟨g,event,?_⟩,?_⟩
    · rw [ite_eq_right good]; exact ⟨z,stat,by rw [ite_eq_left pass]; exact tail⟩
    · intro a eq
      rw [tail] at eq
      cases Option.some.inj eq
      rw [Stat.next,ite_eq_left ((LinuxMetadata.regular_iff ..).mp pass).1] at after
      exact after
  · rename_i fail
    obtain ⟨⟨c,close,remove⟩,none⟩ := tail
    refine ⟨⟨g,event,?_⟩,fun _ eq => by rw [none] at eq; contradiction⟩
    rw [ite_eq_right good]
    refine ⟨z,stat,?_⟩
    rw [ite_eq_right fail]
    exact ⟨⟨c,close,(after.io close (closeOS z stat fail)).remove remove⟩,none⟩

end FormLang.Stage2.LinuxPath
