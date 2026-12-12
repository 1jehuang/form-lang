import FormLang.Sys.TsoControl
import FormLang.Sys.TsoPrefix

/-! A deliberately small static native CFG: polling readers and publishing
writers. Each TEST, JZ, JMP, load, store and FIFO flush is separately scheduled.
Addresses are shared byte-cell addresses, not the `GP + 8*a` lowering interface.
The numeric `Safe` premise excludes 64-bit truncation, not any scheduling. -/
namespace FormLang.Backend.X64.TsoControl
open Isa Sys.Tso

inductive Role where
  | poll | writer
  deriving DecidableEq

def sourceImage : Role → List Control.Instr
  | .poll => [.effect (.basic (.ld 0 1)), .branchZero 0 0, .jump 2]
  | .writer => [.effect (.basic (.st 1 0)), .jump 0]

def nativeImage : Role → List XInstr
  | .poll => [.ld 0 1, .test 0, .jz (-2), .jmp 0]
  | .writer => [.st 1 0, .jmp (-1)]

structure Cpu where
  role : Role
  pc : Int
  regs : Nat → Nat
  buf : List (Nat × Nat) := []
  zf : Bool := false

structure Machine where
  cpus : List Cpu
  mem : Nat → Nat

/-- The existing x64 PC/flag semantics, with irrelevant sequential machine
fields filled arbitrarily. Memory operations below use TSO instead. -/
def flags (r : Nat → Nat) (zf : Bool) : XSt :=
  { m := { reg := r, mem := fun _ => 0, cr3 := 0, tlb := fun _ _ => none, btb := fun _ => none, specCtrl := 0 }, zf := zf }

def fetch (u : Cpu) := fetchX (nativeImage u.role) u.pc

inductive Retire : Cpu → (Nat → Nat) → Cpu → Prop where
  | load {u m} : fetch u = some (.ld 0 1) →
      Retire u m {u with pc := u.pc+1, regs := upd u.regs 0 (readB u.buf m (u.regs 1) % W64)}
  | store {u m} : fetch u = some (.st 1 0) →
      Retire u m {u with pc := u.pc+1, buf := u.buf ++ [(u.regs 1,u.regs 0 % W64)]}
  | test {u m} : fetch u = some (.test 0) →
      Retire u m {u with pc := u.pc+1, zf := (X64.exec1 (.test 0) (flags u.regs u.zf)).zf}
  | branch {u m o pc} : fetch u = some (.jz o) →
      next (.jz o) u.pc (flags u.regs u.zf) = some pc →
      Retire u m {u with pc := pc}
  | jump {u m o pc} : fetch u = some (.jmp o) →
      next (.jmp o) u.pc (flags u.regs u.zf) = some pc →
      Retire u m {u with pc := pc}

inductive Local : Cpu → (Nat → Nat) → Cpu → (Nat → Nat) → Prop where
  | issue {u m v} : Retire u m v → Local u m v m
  | flush {role pc r a v b z m} :
      Local ⟨role,pc,r,(a,v)::b,z⟩ m ⟨role,pc,r,b,z⟩ (upd m a v)

/-- Pending TEST is a true stutter. Pending JZ remembers the actual flags
produced by that TEST. Neither competitors nor flushes change these registers. -/
inductive Match : Control.Cpu → Cpu → Prop where
  | pollLoad {r b z} : Match ⟨sourceImage .poll,0,r,b⟩ ⟨.poll,0,r,b,z⟩
  | pollTest {r b z} : Match ⟨sourceImage .poll,1,r,b⟩ ⟨.poll,1,r,b,z⟩
  | pollBranch {r b} : Match ⟨sourceImage .poll,1,r,b⟩ ⟨.poll,2,r,b,decide (r 0 = 0)⟩
  | pollExit {r b z} : Match ⟨sourceImage .poll,2,r,b⟩ ⟨.poll,3,r,b,z⟩
  | writerStore {r b z} : Match ⟨sourceImage .writer,0,r,b⟩ ⟨.writer,0,r,b,z⟩
  | writerJump {r b z} : Match ⟨sourceImage .writer,1,r,b⟩ ⟨.writer,1,r,b,z⟩

/-- Numeric fit checks only, directly analogous to `TsoRefine.fits`. -/
def Fits (t : Control.Cpu) (m : Nat → Nat) : Prop :=
  readB t.buf m (t.regs 1) < W64 ∧ t.regs 0 < W64

private theorem issue_sim {t u m v} (rel : Match t u) (ok : Fits t m)
    (act : Retire u m v) :
    ∃ s, (s = t ∨ Control.Local t m s m) ∧ Match s v := by
  cases rel <;> cases act <;>
    simp_all [fetch,fetchX,nativeImage,next,flags,X64.exec1,XSt.r]
  · rw [Nat.mod_eq_of_lt ok.1]
    exact .inr ⟨_,.effect rfl rfl,.pollTest⟩
  · exact .inl .pollBranch
  · rename_i r b o pc ho hp
    subst o
    by_cases e : r 0 = 0
    · simp [e] at hp
      subst pc
      exact .inr ⟨_,by simpa [e] using (Control.Local.branch (p := sourceImage .poll) (pc := 1) (r := r) (b := b) (m := m) (a := 0) (target := 0) rfl),.pollLoad⟩
    · simp [e] at hp
      subst pc
      exact .inr ⟨_,by simpa [e] using (Control.Local.branch (p := sourceImage .poll) (pc := 1) (r := r) (b := b) (m := m) (a := 0) (target := 0) rfl),.pollExit⟩
  · rename_i r b z o pc ho hp
    subst o
    simp at hp
    subst pc
    exact .inr ⟨_,.jump rfl,.pollExit⟩
  · rw [Nat.mod_eq_of_lt ok.2]
    exact .inr ⟨_,.effect rfl rfl,.writerJump⟩
  · rename_i r b z o pc ho hp
    subst o
    simp at hp
    subst pc
    exact .inr ⟨_,.jump rfl,.writerStore⟩

theorem local_sim {t u m v n} (rel : Match t u) (ok : Fits t m)
    (act : Local u m v n) :
    ∃ s, ((s = t ∧ n = m) ∨ Control.Local t m s n) ∧ Match s v := by
  cases act with
  | issue act =>
    obtain ⟨s,event,rel⟩ := issue_sim rel ok act
    exact ⟨s,event.imp_left (fun e => ⟨e,rfl⟩),rel⟩
  | flush =>
    cases rel <;> exact ⟨_,.inr .flush,by constructor⟩

structure Related (c : Control.Machine) (x : Machine) : Prop where
  mem : c.mem = x.mem
  len : c.cpus.length = x.cpus.length
  cpu : ∀ i (hc : i < c.cpus.length) (hx : i < x.cpus.length), Match c.cpus[i] x.cpus[i]

def Step (x y : Machine) : Prop := ∃ i, ∃ h : i < x.cpus.length, ∃ u n,
  Local x.cpus[i] x.mem u n ∧ y = ⟨x.cpus.set i u,n⟩

def SampleStep (c d : Control.Machine) : Prop := c = d ∨ Control.Step c d

def Safe (c : Control.Machine) : Prop :=
  ∀ d, Control.Run c d → ∀ t ∈ d.cpus, Fits t d.mem

/-- The data part is precisely the existing native TSO load retirement. -/
theorem load_tso (r b m) :
    TsoRefine.Retire ⟨[.ld 0 1],r,b⟩ m
      ⟨[],upd r 0 (readB b m (r 1) % W64),b⟩ := .load

/-- Likewise stores enqueue, rather than immediately publishing to memory. -/
theorem store_tso (r b m) :
    TsoRefine.Retire ⟨[.st 1 0],r,b⟩ m
      ⟨[],r,b ++ [(r 1,r 0 % W64)]⟩ := .store

private theorem read_bound {b m a} (hb : Control.QueueBounded b)
    (hm : Control.Bounded m) : readB b m a ≤ 1 := by
  have fold : ∀ (xs : List (Nat × Nat)) (acc : Option Nat),
      Control.QueueBounded xs → (∀ v, acc = some v → v ≤ 1) →
      ∀ v, xs.foldl (fun acc w => if w.1 = a then some w.2 else acc) acc = some v → v ≤ 1 := by
    intro xs
    induction xs with
    | nil => intro acc _ h; exact h
    | cons w ws ih =>
      intro acc h ha
      apply ih
      · intro v hv; exact h v (by simp [hv])
      · intro v hv
        dsimp only at hv
        split at hv
        · cases hv; exact h w (by simp)
        · exact ha v hv
  have h := fold b none hb (by simp)
  unfold readB
  cases e : b.foldl (fun acc w => if w.1 = a then some w.2 else acc) none with
  | none => simpa [e] using hm a
  | some v => simpa [e] using h v e

/-- A checkable initial invariant discharges all future numeric side conditions,
including arbitrarily many loop iterations and all competitor flush schedules. -/
theorem boolean_safe {c} (inv : Control.Inv c) : Safe c := by
  intro d run t ht
  have h := Control.run_invariant run inv
  obtain ⟨_,hr,hb⟩ := h.2 t ht
  have load := read_bound (a := t.regs 1) hb h.1
  have reg := hr 0
  constructor <;> dsimp only [W64] <;> omega

theorem step_sim {c x y} (rel : Related c x) (act : Step x y)
    (ok : ∀ t ∈ c.cpus, Fits t c.mem) :
    ∃ d, SampleStep c d ∧ Related d y := by
  obtain ⟨i,hi,u,n,act,rfl⟩ := act
  have hc : i < c.cpus.length := rel.len.symm ▸ hi
  have fit := ok _ (List.getElem_mem hc)
  rw [rel.mem] at fit
  obtain ⟨s,event,h⟩ := local_sim (rel.cpu i hc hi) fit act
  have next : Related ⟨c.cpus.set i s,n⟩ ⟨x.cpus.set i u,n⟩ := by
    refine ⟨rfl,by simp [rel.len],?_⟩
    intro j hj hk
    simp only [List.length_set] at hj hk
    by_cases e : i = j
    · subst j; simpa [hj,hk] using h
    · simp [List.getElem_set_ne e,rel.cpu j hj hk]
  rcases event with ⟨rfl,rfl⟩ | event
  · have eq : c = ⟨c.cpus.set i c.cpus[i],x.mem⟩ := by simp [← rel.mem]
    exact ⟨c,.inl rfl,eq.symm ▸ next⟩
  · rw [← rel.mem] at event
    exact ⟨_,.inr ⟨i,hc,s,n,event,rfl⟩,next⟩

/-- One coherent source trace, not separately chosen endpoint witnesses.
Every retired instruction or flush has its own sample, including TEST. -/
theorem trace_sim {x xs} (tr : Prefix.Trace Step x xs) {c}
    (rel : Related c x) (safe : Safe c) :
    ∃ cs, Prefix.Trace SampleStep c cs ∧ Prefix.Aligned Related cs xs := by
  induction tr generalizing c with
  | stop => exact ⟨_,.stop _,.cons rel .nil⟩
  | next act _ ih =>
    obtain ⟨d,event,rd⟩ := step_sim rel act (safe _ (.refl _))
    have sd : Safe d := by
      intro e run
      rcases event with rfl | st
      · exact safe e run
      · exact safe e (.step st run)
    obtain ⟨cs,ts,aligned⟩ := ih rd sd
    exact ⟨c::cs,.next event ts,.cons rel aligned⟩

end FormLang.Backend.X64.TsoControl
