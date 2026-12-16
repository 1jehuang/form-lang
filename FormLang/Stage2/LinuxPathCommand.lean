import FormLang.Stage2.LinuxPathMemory

/-! The five stores at the path transfer sites, from the pre-store
machine to RET. As for LinuxMetadata, the source caller, CALL and RET
are cuts. RDX is the last stored value. All other arguments come from
RAM via the decoded launcher. No destination bytes are required. -/
namespace FormLang.Stage2.LinuxPath
open Backend.X64 (XSt)
open Artifact (Bytes)
open LinuxPack (Layout Mapped Request Entry Returns image Stable Cursor Patch ramWords)
open LinuxPort (addr word slot)

structure Launch (l : Layout) (f : Nat) (x : XSt) : Prop where
  bank : Bank l f
  page : LinuxPort.Hit f true x.m
  df : x.df = false
  limit : x.r 14 = LinuxSeed.hostWords
  base : x.r 15 = LinuxSeed.hostBase

def issue (f : Nat) (x : XSt) (q : Request) : XSt :=
  let slots := [(9995,q.dst),(9996,q.src),(9997,q.count),(9998,q.width),(9999,q.dir.id)]
  let mem := slots.foldl (fun m (i,v) => X86.upd m (slot f i) v) x.m.mem
  let y := { x with m := { x.m with mem } }
  y.set 2 (word f y 9999)

variable {file bs : Bytes} {l : Layout} {x y z : XSt} {f i n dst src : Nat} {q : Request}

theorem issue_frame (bank : Bank l f) (away : i < 9995 ∨ 9999 < i) :
    ram l (issue f x q) i = ram l x i := by
  have ne (j) (lo : 9995 ≤ j) (hi : j ≤ 9999) : l.phys (addr i) ≠ slot f j := by
    rw [← bank j (by omega) hi]; exact distinct (by omega)
  simp [ram,issue,XSt.set,X86.upd,ne]

theorem Launch.entry_width (h : Launch l f x) (bounds : q.Bounds) (width : HostPacking.Width q.width) :
    Entry f q (issue f x q) ∧ word f (issue f x q) 9999 = q.dir.id := by
  have cmd : word f (issue f x q) 9999 = q.dir.id := by simp [word,issue,XSt.set,X86.upd]
  refine ⟨⟨h.page.read,h.df,?_,h.limit,h.base,?_,?_,?_,?_,?_⟩,cmd⟩
  · simp [issue,word,X86.upd]
  · simp [word,issue,XSt.set,X86.upd,slot,addr]
  · simp [word,issue,XSt.set,X86.upd,slot,addr]
  · simp [word,issue,XSt.set,X86.upd,slot,addr]
  · simp [word,issue,XSt.set,X86.upd,slot,addr]
  · unfold Request.Bounds LinuxSeed.hostWords at bounds
    unfold HostPacking.Width at width
    omega

theorem Launch.entry (h : Launch l f x) (bounds : q.Bounds) (width : q.width = 1) :
    Entry f q (issue f x q) ∧ word f (issue f x q) 9999 = q.dir.id :=
  h.entry_width bounds (.inl width)

/-- Output evidence from the launcher, not the caller's predicted writes.
The byte frame of `patch` also covers the unused lanes of the last word. -/
structure Sent (file : Bytes) (l : Layout) (f : Nat) (x : XSt) (q : Request)
    (z : XSt) (out : Bytes) : Prop where
  start : Launch l f x
  entry : Entry f q (issue f x q)
  cmd : word f (issue f x q) 9999 = q.dir.id
  run : Returns (image file) (issue f x q) z
  stable : Stable (issue f x q) z
  cursor : Cursor z (addr q.src+q.loop.input*q.count) (addr q.dst+q.loop.output*q.count) 0
  patch : Patch l (issue f x q) z (addr q.dst) out

theorem Sent.unique {cs} (h : Sent file l f x q y bs) (g : Sent file l f x q z cs) : y = z :=
  h.run.unique g.run

theorem Sent.launch (h : Sent file l f x q z bs) : Launch l f z :=
  ⟨h.start.bank,h.stable.port h.start.page,h.stable.df.trans h.entry.df,
    h.stable.limit.trans h.entry.limit,h.stable.base.trans h.entry.base⟩

theorem Sent.mapped {a k wr} (h : Sent file l f x q z bs) (m : Mapped l x a k wr) :
    Mapped l z a k wr := fun j lt => h.stable.hit (m j lt)

theorem Sent.frame (h : Sent file l f x q z bs) (slotFree : i < 9995 ∨ 9999 < i)
    (apart : addr i + 8 ≤ addr q.dst ∨ addr q.dst + bs.length ≤ addr i) :
    ram l z i = ram l x i :=
  (patch_frame h.patch apart).trans (issue_frame h.start.bank slotFree)

/-- Only these translated spans, measured in bytes, need launcher hits. -/
structure PackAccess (l : Layout) (x : XSt) (dst src n : Nat) : Prop where
  srcMap : Mapped l x (addr src) (8*n) false
  dstMap : Mapped l x (addr dst) n true

theorem PackAccess.after (m : PackAccess l x dst src n) (h : Sent file l f x q z bs) :
    PackAccess l z dst src n := ⟨h.mapped m.srcMap,h.mapped m.dstMap⟩

def pack (dst src n : Nat) : Request := ⟨.pack,dst,src,n,1⟩

/-- The three path destinations and both source classes (original caller
cells or private construction buffers) imply all guard and separation
checks. The only contents premise is packing the *source* observation. -/
theorem pack_run (seed : LinuxSeed.verify file = true) (launch : Launch l f x)
    (maps : PackAccess l x dst src n) (dest : 51000 ≤ dst ∧ dst ≤ 53000)
    (source : 56000 ≤ src ∧ src+n ≤ 10000000) (size : n ≤ 4096)
    (ok : HostPacking.pack 1 (ramWords l x src n) = some bs) :
    ∃ z, Sent file l f x (pack dst src n) z bs := by
  let q := pack dst src n
  have bounds : q.Bounds := by simp only [Request.Bounds,q,pack,LinuxSeed.hostWords]; omega
  obtain ⟨entry,cmd⟩ := launch.entry bounds rfl
  have args : ramWords l (issue f x q) src n = ramWords l x src n :=
    words_eq fun _ _ => issue_frame launch.bank (.inr (by omega))
  have atEntry : HostPacking.pack q.width (ramWords l (issue f x q) q.src q.count) = some bs := by
    change HostPacking.pack 1 (ramWords l (issue f x q) src n) = some bs
    rw [args]; exact ok
  have buffers : LinuxPack.Buffers l (issue f x q) (addr src) (addr dst) (8*n) (1*n) :=
    ⟨fun j hj => maps.srcMap j hj,fun j hj => maps.dstMap j (by omega),.inr (by unfold addr; omega)⟩
  obtain ⟨z,run,stable,cursor,patch⟩ := LinuxPack.pack seed entry rfl bounds buffers atEntry
  rw [HostPacking.pack_length ok,LinuxPack.ramWords_length] at cursor
  exact ⟨z,launch,entry,cmd,run,stable,cursor,patch⟩

end FormLang.Stage2.LinuxPath
