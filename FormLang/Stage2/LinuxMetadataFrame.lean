import FormLang.Stage2.LinuxMetadataControls

/-! Physical preservation through reached calls only. A protected qword is
pinned, outside the command bank and mode-unpack destination. At the kernel
boundary we ask for noninterference at that one qword from the *actual*
SYSCALL state. At the private-name caller gap the corresponding frame is
explicit. No initial value, write count, readback or packed bytes are fixed. -/
namespace FormLang.Stage2.LinuxMetadata
open Backend.X64 (XSt)
open LinuxFile (Outside Reply)
open LinuxPort (addr Steps)

variable {i : Nat} {x y : Cursor} {p : Plan} {a : Opened p} {mode : HostFile.Mode}
  {size last : Nat} {success : Bool}

structure Quiet (i f : Nat) (prepared : XSt) (r : Reply) : Prop where
  before : Outside f i
  after : Outside r.frame i
  kernel : ∀ u, Steps 0x180 prepared 0x2e9 u [] 14 → r.x.m.mem i = u.m.mem i

abbrev Passive (i : Nat) (x : Cursor) (s : Site) (r : Reply) :=
  Quiet i x.frame (prepare x.frame x.x s) r

theorem Ran.keeps {s r z} (run : Ran x s r z) (q : Passive i x s r) :
    z.x.m.mem i = x.x.m.mem i := by
  obtain ⟨u, steps, _, _, _, frame⟩ := enter x s
  rw [run.outcome.frame _ (q.after 9987 (by decide) (by decide)), q.kernel u steps, frame _ q.before]

theorem Transfer.keeps {k fd r z} (run : Transfer x k fd size r z)
    (q : Quiet i x.frame (LinuxFile.prepare x.frame x.x k fd size) r) :
    z.x.m.mem i = x.x.m.mem i := by
  obtain ⟨u, steps, _, _, _, frame⟩ := LinuxFile.enter x.hit k fd size
  have out := LinuxFile.Ran.outcome run x.hit r.hit
  rw [out.frame _ (q.after 9987 (by decide) (by decide)), q.kernel u steps, frame _ q.before]

/-- Actual command endpoints on the path reaching the write. -/
structure OpenPath (x : Cursor) {p : Plan} (a : Opened p) (d : Returned p.directory)
    (t : Returned p.prior.reply) (r : Returned p.random) (f : Returned p.create) : Prop where
  directory : Ran x .directory p.directory d
  prior : Ran d.next (.target d.value) p.prior.reply t
  random : Ran (p.prior.next t) .random p.random r
  create : Ran (p.packName.next r) (.create d.value) p.create f
  first : Ran f.next (.descriptor f.value) p.first.reply a.initial

theorem Opening.path (run : Opening x p mode (some a)) : ∃ d t r f, OpenPath x a d t r f := by
  obtain ⟨d, dir, tail⟩ := run
  split at tail
  · contradiction
  obtain ⟨t, old, rest⟩ := tail
  split at rest
  · exact absurd rest.2 (by simp)
  obtain ⟨r, random, chosen⟩ := rest
  split at chosen
  case isFalse => exact absurd chosen.2 (by simp)
  obtain ⟨f, create, more⟩ := chosen
  split at more
  · exact absurd more.2 (by simp)
  obtain ⟨z, first, final⟩ := more
  split at final
  · cases Option.some.inj final
    exact ⟨d,t,r,f,dir,old,random,create,first⟩
  · exact absurd final.2 (by simp)

/-- The packName gap here is not a promise that the caller chose the
right path. It must preserve the private data while packing that path. -/
def OpenFrame (i : Nat) (x : Cursor) {p : Plan} (a : Opened p) : Prop :=
  ∀ d t r f, OpenPath x a d t r f →
    Passive i x .directory p.directory ∧
    Passive i d.next (.target d.value) p.prior.reply ∧ i ≠ p.prior.phys (addr 55000) ∧
    Passive i (p.prior.next t) .random p.random ∧ (p.packName.next r).x.m.mem i = r.x.m.mem i ∧
    Passive i (p.packName.next r) (.create d.value) p.create ∧
    Passive i f.next (.descriptor f.value) p.first.reply ∧ i ≠ p.first.phys (addr 55000)

theorem Opening.keeps (run : Opening x p mode (some a)) (frame : OpenFrame i x a) :
    a.start.x.m.mem i = x.x.m.mem i := by
  obtain ⟨d,t,r,f,h⟩ := run.path
  obtain ⟨dir,old,first,random,gap,create,fd,second⟩ := frame d t r f h
  exact (p.first.unpack_frame a.initial fd.after second).trans <| (h.first.keeps fd).trans <|
    (h.create.keeps create).trans <| gap.trans <| (h.random.keeps random).trans <|
    (p.prior.next_frame t old.after first).trans <| (h.prior.keeps old).trans <|
    h.directory.keeps dir

/-- Precisely the successful prefix that reaches pread, including a write
and the subsequent descriptor check, regardless of what pread returns. -/
structure PrePath {p : Plan} (a : Opened p) (y : Cursor) (mode : HostFile.Mode) (size : Nat)
    (w : Returned p.w) (c : Returned p.chmod) (s : Returned p.sync) (t : Returned p.after.reply) : Prop where
  wrote : Transfer a.start .write a.fd size p.w w
  chmod : Ran w.next (.chmod a.fd mode) p.chmod c
  sync : Ran c.next (.sync a.fd) p.sync s
  stat : Ran s.next (.descriptor a.fd) p.after.reply t
  next : y = p.after.next t

def Reached {p : Plan} (a : Opened p) (y : Cursor) (mode : HostFile.Mode) (size : Nat) : Prop :=
  ∃ w c s t, PrePath a y mode size w c s t

theorem StageTrace.reached (run : StageTrace a y mode size last success) {o : HostFile.Write}
    (obs : Observed a o) (full : p.w.x.r 0 = size) (valid : LinuxFile.metadata o mode size = true) :
    Reached a y mode size ∧ Finish a y mode size last success := by
  obtain ⟨w,wr,rest⟩ := run
  have passed : LinuxFile.passes p.w.frame w.x .write a.fd size :=
    ((LinuxFile.Ran.outcome wr a.start.hit p.w.hit).passes_iff .write a.fd size).mpr full
  rw [ite_eq_left passed] at rest
  obtain ⟨ok,steps,tail⟩ := rest
  have yes := (steps.exact obs).trans valid
  subst ok
  refine ⟨?_,tail⟩
  obtain ⟨c,perm,rest⟩ := steps
  split at rest
  case isFalse => exact absurd rest.2 (by decide)
  obtain ⟨s,flush,rest⟩ := rest
  split at rest
  case isFalse => exact absurd rest.2 (by decide)
  obtain ⟨t,read,next,_⟩ := rest
  exact ⟨w,c,s,t,wr,perm,flush,read,next⟩

def PreFrame (i : Nat) {p : Plan} (a : Opened p) (y : Cursor) (mode : HostFile.Mode) (size : Nat) :=
  ∀ w c s t, PrePath a y mode size w c s t →
    Quiet i a.start.frame (LinuxFile.prepare a.start.frame a.start.x .write a.fd size) p.w ∧
    Passive i w.next (.chmod a.fd mode) p.chmod ∧ Passive i c.next (.sync a.fd) p.sync ∧
    Passive i s.next (.descriptor a.fd) p.after.reply ∧ i ≠ p.after.phys (addr 55000)

theorem Reached.keeps (run : Reached a y mode size) (frame : PreFrame i a y mode size) :
    y.x.m.mem i = a.start.x.m.mem i := by
  obtain ⟨w,c,s,t,h⟩ := run
  obtain ⟨wr,perm,flush,check,sep⟩ := frame w c s t h
  rw [h.next]
  exact (p.after.next_frame t check.after sep).trans <| (h.stat.keeps check).trans <|
    (h.sync.keeps flush).trans <| (h.chmod.keeps perm).trans <| h.wrote.keeps wr

end FormLang.Stage2.LinuxMetadata
