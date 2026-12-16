import FormLang.Stage2.LinuxPathGap

/-! Actual command-four SYSCALL boundaries. Each witness decomposes a
reached trace, including its own reply and RET state. The path is read
from the *live* RSI or R10, at the SYSCALL instruction, not from a desired
argument list. As elsewhere Linux must interpret these virtual addresses
with the supplied pinned layout. -/
namespace FormLang.Stage2.LinuxPath
open Backend.X64 (XSt)
open Artifact (Bytes)
open LinuxPack (Layout)
open LinuxPort (addr word args Steps)
open LinuxFile (Reply Outside)
open LinuxMetadata (Cursor Returned Ran Site Passive Stat call)

/-- Command slots need not retain their original frame over a syscall.
Only non-aliasing on the indicated word range is used. -/
def Apart (l : Layout) (f lo hi : Nat) : Prop :=
  ∀ i, lo ≤ i → i < hi → Outside f (l.phys (addr i))

structure AtSys (v : Cursor) (k : Site) (r : Reply) (t : Returned r) (u : XSt) : Prop where
  before : Steps 0x180 (LinuxMetadata.prepare v.frame v.x k) 0x2e9 u [] 14
  syscall : LinuxPort.fetch 0x2e9 = some (.syscall,2)
  registers : args u = call (word v.frame v.x) k
  frame : ∀ i, Outside v.frame i → u.m.mem i = v.x.m.mem i
  after : Steps 0x2e9 u 0x2ef t.x [(args u,r.x)] 2
  ret : LinuxPort.fetch 0x2ef = some (.ret,1)

def PathCall (l : Layout) (v : Cursor) (k : Site) (r : Reply) (t : Returned r)
    (base : Nat) (bs : Bytes) : Prop :=
  ∃ u, AtSys v k r t u ∧ u.r 6 = addr base ∧ CString l u (u.r 6) bs

def RandomCall (v : Cursor) (r : Reply) (t : Returned r) : Prop :=
  ∃ u, AtSys v .random r t u ∧ u.r 0 = 318 ∧ u.r 7 = addr 55000 ∧ u.r 6 = 16 ∧ u.r 2 = 0

/-- The saved target and sibling remain available simultaneously. -/
structure Pair (l : Layout) (x : XSt) (target noise : Bytes) : Prop where
  targetLen : target.length ≤ 255
  full : noise.length = 16
  destination : CString l x (addr 52000) target
  sibling : CString l x (addr 53000) (HostPath.stageName target noise)

/-- renameat/renameat2: Linux argument four is in R10, not RCX. -/
def RenameCall (l : Layout) (v : Cursor) (parent : Nat) (mode : HostFile.Mode)
    (r : Reply) (t : Returned r) (target noise : Bytes) : Prop :=
  ∃ u, AtSys v (.rename parent mode) r t u ∧
    u.r 7 = parent ∧ u.r 2 = parent ∧ u.r 6 = addr 53000 ∧ u.r 10 = addr 52000 ∧
    CString l u (u.r 6) (HostPath.stageName target noise) ∧ CString l u (u.r 10) target ∧
    (if mode = .exclusive then u.r 0 = 316 ∧ u.r 8 = 1 else u.r 0 = 264)

variable {l : Layout} {f i lo hi base parent : Nat} {bs target noise : Bytes}
  {v : Cursor} {k : Site} {r : Reply} {t : Returned r} {u x y : XSt} {mode : HostFile.Mode}

theorem Bank.apart (h : Bank l f) (high : 9999 < lo) : Apart l f lo hi :=
  fun _ above _ => h.outside (.inr (by omega))

theorem syscall (ran : Ran v k r t) : ∃ u, AtSys v k r t u := by
  obtain ⟨u,pre,sys,regs,ptr,frame⟩ := LinuxMetadata.enter v k
  obtain ⟨z,post,ret,_⟩ := LinuxPort.return_store ptr r.hit
  have issued := pre.trans post
  rw [regs] at issued
  have same : t.x = z := (ran.1.unique issued).2
  exact ⟨u,pre,sys,regs,frame,by rw [same]; exact post,ret⟩

theorem AtSys.keeps (h : AtSys v k r t u) (off : Apart l v.frame lo hi) : Keeps l v.x u lo hi :=
  fun _ a b => h.frame _ (off _ a b)

theorem path_call (ran : Ran v k r t) (arg : (call (word v.frame v.x) k).arg2 = addr base)
    (off : Apart l v.frame lo hi) (low : lo ≤ base) (last : addr base + bs.length < addr hi)
    (atEntry : CString l v.x (addr base) bs) : PathCall l v k r t base bs := by
  obtain ⟨u,h⟩ := syscall ran
  have eq : u.r 6 = addr base := (congrArg LinuxPort.Call.arg2 h.registers).trans arg
  refine ⟨u,h,eq,?_⟩
  rw [eq]
  exact atEntry.keep (h.keeps off) (by unfold addr; omega) last

theorem random_call (ran : Ran v .random r t) : RandomCall v r t := by
  obtain ⟨u,h⟩ := syscall ran
  exact ⟨u,h,congrArg LinuxPort.Call.number h.registers,congrArg LinuxPort.Call.arg1 h.registers,
    congrArg LinuxPort.Call.arg2 h.registers,congrArg LinuxPort.Call.arg3 h.registers⟩

theorem Pair.limit (h : Pair l x target noise) : (HostPath.stageName target noise).length ≤ 42 := by
  rw [(HostPath.stageName_safe _ h.full).1]; split <;> decide

theorem Pair.keep (h : Pair l x target noise) (frame : Keeps l x y 52000 54000) :
    Pair l y target noise := by
  have short := h.targetLen
  have limit := h.limit
  exact ⟨short,h.full,h.destination.keep frame (by decide) (by unfold addr; omega),
    h.sibling.keep frame (by decide) (by unfold addr; omega)⟩

theorem Pair.targetCall (h : Pair l v.x target noise) (off : Apart l v.frame 52000 54000)
    (ran : Ran v (.target parent) r t) : PathCall l v (.target parent) r t 52000 target := by
  have len := h.targetLen
  exact path_call ran rfl off (by decide) (by unfold addr; omega) h.destination

theorem Pair.stageCall (h : Pair l v.x target noise) (off : Apart l v.frame 52000 54000)
    (ran : Ran v k r t) (arg : (call (word v.frame v.x) k).arg2 = addr 53000) :
    PathCall l v k r t 53000 (HostPath.stageName target noise) := by
  have len := h.limit
  exact path_call ran arg off (by decide) (by unfold addr; omega) h.sibling

theorem Pair.renameCall (h : Pair l v.x target noise) (off : Apart l v.frame 52000 54000)
    (ran : Ran v (.rename parent mode) r t) : RenameCall l v parent mode r t target noise := by
  obtain ⟨u,call⟩ := syscall ran
  have live := h.keep (call.keeps off)
  refine ⟨u,call,?_⟩
  have args := call.registers
  cases mode <;> simp only [LinuxPort.args,LinuxMetadata.call,LinuxPort.Call.mk.injEq,
    reduceCtorEq,ite_false,ite_true] at args ⊢
  all_goals
    obtain ⟨sys,dir,stage,dir',dest,flag,_⟩ := args
    simp only [sys,dir,stage,dir',dest,flag,live.sibling,live.destination,true_and]

/-- A local frame at the kernel boundary, plus the stat-unpack
destination separation. The result and mode stores are discharged here. -/
def StatQuiet (a : Nat) (v : Cursor) (k : Site) (s : Stat) :=
  Passive a v k s.reply ∧ a ≠ s.phys (addr 55000)

theorem stat_keeps {s : Stat} {z : Returned s.reply} (ran : Ran v k s.reply z)
    (h : StatQuiet (l.phys (addr i)) v k s) : ram l (s.next z).x i = ram l v.x i :=
  (s.next_frame z h.1.after h.2).trans (ran.keeps h.1)

@[simp] theorem stat_frame (s : Stat) (z : Returned s.reply) : (s.next z).frame = s.reply.frame := by
  unfold Stat.next; split <;> rfl

end FormLang.Stage2.LinuxPath
