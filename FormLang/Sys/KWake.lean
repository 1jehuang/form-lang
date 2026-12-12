import FormLang.Sys.KPipe
import FormLang.Sys.KReady

/-!
# Serialized IPC for one designated reader

Use the Kernel table, then N shadow records (KReady displacement 4*N),
then a disjoint KPipe. Initialize links and CUR as in Kernel, the three pipe
header words to zero and capacity positive. Stage the reader's flag address into the code.
The supervisor supplies KPipe arguments r0=base, r1=capacity, r2=payload,
or KReady arguments r0=N, r1=4*N for scheduling. r3 reports transfer,
r4 is valid only on successful receive. Reserve r16..25 and r5 as scratch.

Only the designated reader calls `receive`. On failure it must yield and
retry when scheduled, not continue with stale r4. Sends are nonblocking.
Serialize each whole operation including the flag store against all other
operations and scheduling. No interrupts inside calls, other flag owners,
concurrent cores, wait queues, sender backpressure beyond failure, context
switch, or runtime validation of arguments/layout. Proofs are for Form Nat
words and the Form ISA, not hardware atomicity, timing or eventual dispatch.
-/
namespace FormLang.Sys.KWake
open Isa Kernel

structure Channel where
  n : Nat
  reader : Nat
  base : Nat
  cap : Nat
  valid : reader < n
  separate : TT + 8*n ≤ base

def addr (d : Channel) := rec d.reader + 4*d.n

private def mark (d : Channel) (v : Nat) : Sys Unit := do
  store (← imm (addr d)) (← imm v)

def send (d : Channel) : Sys Unit := do
  KPipe.send
  ifZero (arg 3) (pure ()) (emit (gen (mark d 1)))

def receive (d : Channel) : Sys Unit := do
  KPipe.receive
  ifZero (arg 3) (emit (gen (mark d 0))) (pure ())

def Ran (p : Sys Unit) (s t : MSt) : Prop :=
  ∃ c, Eval (gen p) s t c ∧ Steps (compile (gen p)) 0 s (compile (gen p)).length t c


def Args (d : Channel) (s : MSt) := s.regs 0 = d.base ∧ s.regs 1 = d.cap

/-- A runnable reader may still have work after draining the pipe. Only the
converse implication is required: sleeping implies empty. -/
structure Safe (d : Channel) (m : Nat → Nat) (xs : List Nat) : Prop where
  fifo : ∃ h, KPipe.Ring m d.base d.cap h xs
  links : Kernel.Ring d.n m
  current : ∃ i, i < d.n ∧ m CUR = rec i
  awake : xs ≠ [] → m (addr d) ≠ 0

/-- Below the pipe only the designated flag can change. -/
def Frame (d : Channel) (s t : MSt) :=
  ∀ j, (j < d.base ∨ d.base + 3 + d.cap ≤ j) → j ≠ addr d → t.mem j = s.mem j

variable {d : Channel} {s t : MSt} {xs : List Nat}

private theorem layout (d : Channel) : CUR < addr d ∧ addr d < d.base := by
  have := d.valid
  have := d.separate
  unfold addr rec CUR TT at *
  omega

private theorem preserve {u : MSt} {ys : List Nat} {h : Nat}
    (inv : Safe d s.mem xs) (fifo : KPipe.Ring u.mem d.base d.cap h ys)
    (iso : KPipe.Isolated s u d.base d.cap)
    (same : ∀ j, j ≠ addr d → t.mem j = u.mem j)
    (awake : ys ≠ [] → t.mem (addr d) ≠ 0) : Safe d t.mem ys ∧ Frame d s t := by
  obtain ⟨lo,hi⟩ := layout d
  have fr : Frame d s t := fun j hj ne => (same j ne).trans (iso j hj)
  refine ⟨⟨⟨h, fifo.head_lt, fifo.size_le, ?_, ?_, ?_, ?_⟩, ?_, ?_, awake⟩,fr⟩
  · rw [same _ (by omega), fifo.count]
  · rw [same _ (by omega), fifo.head]
  · rw [same _ (by omega), fifo.tail]
  · intro k hk; rw [same _ (by omega), fifo.data k hk]
  · intro i hi'
    unfold addr rec at hi
    unfold rec
    rw [fr _ (.inl (by omega)) (by unfold addr rec; omega)]
    exact inv.links i hi'
  · obtain ⟨i,lt,cur⟩ := inv.current
    exact ⟨i,lt,(fr _ (.inl (by omega)) (by omega)).trans cur⟩

private def marked (d : Channel) (v : Nat) (u : MSt) := srun (gen (mark d v)) u

private theorem marked_mem (d : Channel) (v : Nat) (u : MSt) :
    (marked d v u).mem = upd u.mem (addr d) v := rfl

private theorem send_code (d : Channel) : gen (send d) =
    .seq (gen KPipe.send) (.ifz 3 (.asm []) (gen (mark d 1))) := rfl
private theorem recv_code (d : Channel) : gen (receive d) =
    .seq (gen KPipe.receive) (.ifz 3 (gen (mark d 0)) (.asm [])) := rfl

/-- Successful enqueue publishes readiness, including when the reader was asleep. -/
theorem enqueue (a : Args d s) (inv : Safe d s.mem xs) (space : xs.length < d.cap) :
    ∃ t, Ran (send d) s t ∧ t.regs 3 = 1 ∧ t.mem (addr d) = 1 ∧
      Safe d t.mem (xs ++ [s.regs 2]) ∧ Frame d s t := by
  obtain ⟨h,r⟩ := inv.fifo
  rw [← a.1, ← a.2] at r
  obtain ⟨u,e,ok,_,_,fifo,iso⟩ := KPipe.send_fifo r (by rw [a.2]; exact space)
  rw [a.1,a.2] at fifo iso
  have set : (marked d 1 u).mem (addr d) = 1 := by simp [marked_mem, upd]
  refine ⟨marked d 1 u, ?_, ok, set, preserve inv fifo iso ?_ (by intro; rw [set]; decide)⟩
  · unfold Ran; rw [send_code]
    have ev := Eval.seq e (Eval.ifz_nz (s := .asm []) (show u.regs 3 ≠ 0 by omega)
      (straight_eval (gen (mark d 1)) rfl u))
    exact ⟨_,ev,compile_run ev⟩
  · intro j ne; simp [marked_mem, upd, ne]

/-- Full sends cannot spuriously change any flag. -/
theorem full (a : Args d s) (inv : Safe d s.mem xs) (no : d.cap ≤ xs.length) :
    ∃ t, Ran (send d) s t ∧ t.regs 3 = 0 ∧ t.mem = s.mem := by
  obtain ⟨_,r⟩ := inv.fifo
  obtain ⟨u,e,z,m,_⟩ := KPipe.send_full s (by rw [a.1,a.2,r.count]; exact no)
  refine ⟨u,?_,z,m⟩
  unfold Ran; rw [send_code]
  exact ⟨_,.seq e (.ifz_z z (.asm .refl)),compile_run (.seq e (.ifz_z z (.asm .refl)))⟩

/-- Empty check and sleep belong to one syscall. No other word changes. -/
theorem block (a : Args d s) (inv : Safe d s.mem []) :
    ∃ t, Ran (receive d) s t ∧ t.regs 3 = 0 ∧ t.regs 4 = s.regs 4 ∧
      t.mem = upd s.mem (addr d) 0 ∧ Safe d t.mem [] := by
  obtain ⟨_,r⟩ := inv.fifo
  obtain ⟨u,e,z,m,_,_,old⟩ := KPipe.receive_empty s (by rw [a.1,r.count]; rfl)
  refine ⟨marked d 0 u,?_,z,old,by rw [marked_mem,m],?_⟩
  · unfold Ran; rw [recv_code]
    exact ⟨_,.seq e (.ifz_z z (straight_eval _ rfl u)),
      compile_run (.seq e (.ifz_z z (straight_eval _ rfl u)))⟩
  · rw [← m] at r
    exact (preserve inv r (by intro j _; rw [m])
      (by intro j ne; simp [marked_mem, upd, ne]) (by simp)).1

/-- In particular a send before the check cannot be followed by stale sleep. -/
theorem dequeue {x : Nat} (a : Args d s) (inv : Safe d s.mem (x :: xs)) :
    ∃ t, Ran (receive d) s t ∧ t.regs 3 = 1 ∧ t.regs 4 = x ∧
      t.mem (addr d) = s.mem (addr d) ∧ Safe d t.mem xs ∧ Frame d s t := by
  obtain ⟨_,r⟩ := inv.fifo
  rw [← a.1, ← a.2] at r
  obtain ⟨u,e,ok,out,_,_,fifo,iso⟩ := KPipe.receive_fifo r
  rw [a.1,a.2] at fifo iso
  have same := iso _ (.inl (layout d).2)
  have nz : u.regs 3 ≠ 0 := by omega
  refine ⟨u,?_,ok,out,same,preserve inv fifo iso (fun _ _ => rfl) ?_⟩
  · unfold Ran; rw [recv_code]
    exact ⟨_,.seq e (.ifz_nz nz (.asm .refl)),compile_run (.seq e (.ifz_nz nz (.asm .refl)))⟩
  · intro _; rw [same]; exact inv.awake (by simp)

def SchedArgs (d : Channel) (s : MSt) := s.regs 0 = d.n ∧ s.regs 1 = 4*d.n

/-- On a miss the FIFO must be empty. On a hit the selected task was
runnable, so a still-blocked reader cannot be selected. -/
theorem dispatch (a : SchedArgs d s) (inv : Safe d s.mem xs) :
    ∃ t c, KReady.Ran s t c ∧ Safe d t.mem xs ∧
      ((∃ j, j < d.n ∧ KReady.flag s.mem (4*d.n) j ≠ 0 ∧ KReady.Selected s t j) ∨
       (xs = [] ∧ KReady.Idle s t)) := by
  obtain ⟨i,lt,cur⟩ := inv.current
  rcases KReady.schedule_spec s a.1 inv.links lt cur with
    ⟨k,u,_,first,run,sel⟩ | ⟨all,u,run,idle⟩
  · let j := KReady.candidate d.n i k
    have hj : j < d.n := Nat.mod_lt _ (by omega)
    have ready := first.1
    rw [a.2] at ready
    refine ⟨u,_,run,?_,.inl ⟨j,hj,ready,sel⟩⟩
    obtain ⟨fr,ring,flags⟩ := KReady.isolated inv.links (.inl ⟨j,sel⟩)
    obtain ⟨h,r⟩ := inv.fifo
    have low := Nat.lt_trans (layout d).1 (layout d).2
    refine ⟨⟨h,r.head_lt,r.size_le,?_,?_,?_,?_⟩,ring,
      ⟨j,hj,by simp [sel.2.2,upd,j]⟩,?_⟩
    · rw [fr _ (by omega),r.count]
    · rw [fr _ (by omega),r.head]
    · rw [fr _ (by omega),r.tail]
    · intro l hl; rw [fr _ (by omega),r.data l hl]
    · rw [fr _ (Nat.ne_of_gt (layout d).1)]; exact inv.awake
  · refine ⟨u,_,run,by rw [idle.2.2]; exact inv,.inr ⟨?_,idle⟩⟩
    have z := all _ d.valid
    rw [a.2] at z
    exact Classical.byContradiction fun nz => inv.awake nz z

/-- Complete calls only. Registers may be reloaded between calls, but the
next call starts with precisely the previous memory. Scheduling is optional. -/
inductive Trace (d : Channel) (initial : Nat → Nat) : (Nat → Nat) → Prop where
  | start : Trace d initial initial
  | put {s t : MSt} {c} : Trace d initial s.mem → Args d s →
      Eval (gen (send d)) s t c → Trace d initial t.mem
  | get {s t : MSt} {c} : Trace d initial s.mem → Args d s →
      Eval (gen (receive d)) s t c → Trace d initial t.mem
  | pick {s t : MSt} {c} : Trace d initial s.mem → SchedArgs d s →
      Eval (gen KReady.schedule) s t c → Trace d initial t.mem

private theorem agrees {p : Sys Unit} {u : MSt} {c} (e : Eval (gen p) s t c)
    (run : Ran p s u) : t = u := by
  obtain ⟨_,ev,_⟩ := run
  exact (Eval.det e ev).1

theorem invariant {m m' : Nat → Nat} (init : Safe d m xs) (tr : Trace d m m') :
    ∃ ys, Safe d m' ys := by
  induction tr with
  | start => exact ⟨_,init⟩
  | @put s t _ _ a e ih =>
    obtain ⟨ys,inv⟩ := ih
    by_cases space : ys.length < d.cap
    · obtain ⟨u,run,_,_,post,_⟩ := enqueue a inv space
      rw [agrees e run]; exact ⟨_,post⟩
    · obtain ⟨u,run,_,same⟩ := full a inv (by omega)
      rw [agrees e run,same]; exact ⟨_,inv⟩
  | get _ a e ih =>
    obtain ⟨ys,inv⟩ := ih
    cases ys with
    | nil =>
      obtain ⟨u,run,_,_,_,post⟩ := block a inv
      rw [agrees e run]; exact ⟨_,post⟩
    | cons x ys =>
      obtain ⟨u,run,_,_,_,post,_⟩ := dequeue a inv
      rw [agrees e run]; exact ⟨_,post⟩
  | pick _ a e ih =>
    obtain ⟨ys,inv⟩ := ih
    obtain ⟨u,_,run,post,_⟩ := dispatch a inv
    rw [(Eval.det e run.1).1]; exact ⟨_,post⟩

/-- No reachable syscall boundary with pending data and a sleeping reader. -/
theorem no_lost_wakeup {m m' : Nat → Nat} (init : Safe d m xs) (tr : Trace d m m')
    (pending : m' d.base ≠ 0) : KReady.flag m' (4*d.n) d.reader ≠ 0 := by
  obtain ⟨ys,inv⟩ := invariant init tr
  obtain ⟨_,r⟩ := inv.fifo
  apply inv.awake
  intro empty
  exact pending (by rw [r.count,empty]; rfl)

/-! Runnable example: 1 blocks, 2 is also asleep, 0 sends, 1 consumes.
The monitor would normally reload arguments at each syscall boundary. -/
namespace Sample

def channel : Channel := ⟨3,1,100,2,by decide,by decide⟩

def initial : MSt := KReady.sample 1 1 0

theorem initial_safe : Safe channel initial.mem [] := by
  refine ⟨⟨0,KPipe.init (by decide) rfl rfl rfl⟩,?_,⟨1,by decide,rfl⟩,by simp⟩
  intro i hi
  change i < 3 at hi
  have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases this with rfl | rfl | rfl <;> rfl

def pipeArgs : Sys Unit := do
  setImm (arg 0) channel.base
  setImm (arg 1) channel.cap

def pick : Sys Unit := do
  setImm (arg 0) channel.n
  setImm (arg 1) (4*channel.n)
  emit (gen KReady.schedule)

def program : Sys Unit := do
  pipeArgs
  receive channel
  pick
  setImm (arg 6) CUR
  emit (.basic (.ld 6 6)) -- save CUR after scheduling away from the reader
  pipeArgs
  setImm (arg 2) 42
  send channel
  pick
  pipeArgs
  receive channel

#guard ((run program initial 128).map fun (u,_) =>
  (u.regs 6,u.mem CUR,u.regs 3,u.regs 4,u.mem 100,u.mem 80)) == some (64,68,1,42,0,1)

end Sample
end FormLang.Sys.KWake
