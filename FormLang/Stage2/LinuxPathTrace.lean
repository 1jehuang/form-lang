import FormLang.Stage2.LinuxPathCommit

/-! Retain the two path slots on the write-to-close portion of the actual
publication trace. On a short write, metadata failure, comparison failure
or failed close we follow cleanup, not an invented rename. No assumption
about transferred data, status, permissions or identity is needed. -/
namespace FormLang.Stage2.LinuxPath
open Artifact (Bytes)
open LinuxPack (Layout)
open LinuxPort (addr)
open LinuxFile (WithClose preadResult passes)
open LinuxMetadata (Cursor Plan Opened Ran Transfer Check Quiet Returned Abort Finish StageTrace)
open HostFile (Mode)

variable {p : Plan}

def CheckFrame (l : Layout) (a : Opened p) (v : Cursor) (mode : Mode) : Prop :=
  MetaFrame l v (.chmod a.fd mode) p.chmod ∧
  ∀ c, Ran v (.chmod a.fd mode) p.chmod c → c.value = 0 →
    MetaFrame l c.next (.sync a.fd) p.sync ∧
    ∀ s, Ran c.next (.sync a.fd) p.sync s → s.value = 0 →
      StatFrame l s.next (.descriptor a.fd) p.after

def AbortFrame (l : Layout) (a : Opened p) (v : Cursor) (size : Nat) : Prop :=
  IOFrame l v .close a.fd size p.c ∧
  ∀ c, Transfer v .close a.fd size p.c c → CleanupFrame l a c.next

def FinishFrame (l : Layout) (a : Opened p) (v : Cursor) (mode : Mode) (size last : Nat) : Prop :=
  IOFrame l v .pread a.fd size p.r ∧
  ∀ u (c : Returned p.c), WithClose v.frame v.x .pread a.fd size p.r p.c u c.x →
    (∀ i, 52000 ≤ i → i < 54000 → Quiet (l.phys (addr i)) p.r.frame
      (LinuxFile.prepare p.r.frame u .close a.fd size) p.c) ∧
    if preadResult p.c.frame a.fd size last u c.x p.left p.right then CommitFrame l a c.next mode
    else CleanupFrame l a c.next

def StageFrame (l : Layout) (a : Opened p) (y : Cursor) (mode : Mode) (size last : Nat) : Prop :=
  IOFrame l a.start .write a.fd size p.w ∧
  ∀ w, Transfer a.start .write a.fd size p.w w →
    if passes p.w.frame w.x .write a.fd size then
      CheckFrame l a w.next mode ∧
      ∀ ok, Check a w.next y mode size ok →
        if ok then FinishFrame l a y mode size last else AbortFrame l a y size
    else AbortFrame l a w.next size

def AbortSites (l : Layout) (a : Opened p) (v : Cursor) (size : Nat) (success : Bool)
    (target : Bytes) : Prop :=
  ∃ c, Transfer v .close a.fd size p.c c ∧ CleanupSites l a c.next target ∧ success = false

def FinishSites (l : Layout) (a : Opened p) (v : Cursor) (mode : Mode) (size last : Nat)
    (success : Bool) (target : Bytes) : Prop :=
  ∃ u, ∃ c : Returned p.c, WithClose v.frame v.x .pread a.fd size p.r p.c u c.x ∧
    if preadResult p.c.frame a.fd size last u c.x p.left p.right then CommitSites l a c.next mode success target
    else CleanupSites l a c.next target ∧ success = false

def StageSites (l : Layout) (a : Opened p) (y : Cursor) (mode : Mode) (size last : Nat)
    (success : Bool) (target : Bytes) : Prop :=
  ∃ w, Transfer a.start .write a.fd size p.w w ∧
    if passes p.w.frame w.x .write a.fd size then
      ∃ ok, Check a w.next y mode size ok ∧
        if ok then FinishSites l a y mode size last success target else AbortSites l a y size success target
    else y = w.next ∧ AbortSites l a w.next size success target

variable {l : Layout} {a : Opened p} {v y : Cursor} {target noise : Bytes}
  {mode : Mode} {size last : Nat} {success ok : Bool}

theorem Live.check (h : Live l v target noise) (os : CheckFrame l a v mode)
    (ran : Check a v y mode size ok) : Live l y target noise := by
  obtain ⟨c,chmod,rest⟩ := ran
  have perm := h.next chmod os.1
  split at rest
  case isFalse => rw [rest.1]; exact perm
  rename_i pass
  obtain ⟨syncOS,statOS⟩ := os.2 c chmod pass
  obtain ⟨s,sync,rest⟩ := rest
  have flushed := perm.next sync syncOS
  split at rest
  case isFalse => rw [rest.1]; exact flushed
  rename_i full
  obtain ⟨t,stat,eq,_⟩ := rest
  rw [eq]; exact flushed.stat stat (statOS s sync full)

theorem Live.abort (h : Live l v target (random l p.random.x)) (os : AbortFrame l a v size)
    (ran : Abort a v size success) : AbortSites l a v size success target := by
  obtain ⟨c,cl,tail,failed⟩ := ran
  exact ⟨c,cl,(h.io cl os.1).cleanup (os.2 c cl) tail,failed⟩

theorem Live.finish (h : Live l v target (random l p.random.x))
    (os : FinishFrame l a v mode size last) (ran : Finish a v mode size last success) :
    FinishSites l a v mode size last success target := by
  obtain ⟨u,c,pair,rest⟩ := ran
  obtain ⟨cl,tail⟩ := os.2 u c pair
  let t : Returned p.r := ⟨u,(pair.outcomes v.hit).1.ready⟩
  have rd := h.io (t := t) pair.1 os.1
  have closed := rd.io (t := c) pair.2 (show IOFrame l t.next .close a.fd size p.c from cl)
  refine ⟨u,c,pair,?_⟩
  split at rest
  · rename_i pass
    rw [ite_eq_left pass] at tail ⊢
    exact closed.commit tail rest
  · rename_i fail
    rw [ite_eq_right fail] at tail ⊢
    exact ⟨closed.cleanup tail rest.1,rest.2⟩

theorem Live.stage (h : Live l a.start target (random l p.random.x))
    (os : StageFrame l a y mode size last) (ran : StageTrace a y mode size last success) :
    StageSites l a y mode size last success target := by
  obtain ⟨w,wr,rest⟩ := ran
  have after := h.io wr os.1
  have frame := os.2 w wr
  refine ⟨w,wr,?_⟩
  split at rest
  case isFalse =>
    rename_i fail
    rw [ite_eq_right fail] at frame ⊢
    exact ⟨rest.1,after.abort frame rest.2⟩
  rename_i pass
  rw [ite_eq_left pass] at frame ⊢
  obtain ⟨b,check,tail⟩ := rest
  have live := after.check frame.1 check
  have late := frame.2 b check
  refine ⟨b,check,?_⟩
  split at tail
  · rename_i valid
    rw [ite_eq_left valid] at late ⊢
    exact live.finish late tail
  · rename_i invalid
    rw [ite_eq_right invalid] at late ⊢
    exact live.abort late tail

theorem StageSites.committed (h : StageSites l a y mode size last true target) :
    ∃ c : Returned p.c, CommitSites l a c.next mode true target := by
  obtain ⟨_,_,rest⟩ := h
  split at rest
  case isFalse => obtain ⟨_,_,_,_,fail⟩ := rest; exact absurd fail (by decide)
  obtain ⟨_,_,tail⟩ := rest
  split at tail
  case isFalse => obtain ⟨_,_,_,fail⟩ := tail; exact absurd fail (by decide)
  obtain ⟨_,c,_,commit⟩ := tail
  split at commit
  · exact ⟨c,commit⟩
  · exact absurd commit.2 (by decide)

end FormLang.Stage2.LinuxPath
