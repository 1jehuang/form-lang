import FormLang.Machine.UserTables
import FormLang.Machine.Running

/-!
# Ordered user writes in a running session

Project a successful user-mode interval to the actual direct-map bytes
observed by the supervisor. Each byte is authorized by four fresh PTE reads
in the current memory. Failed walks return none, never a truncated write
list. Trap events and unsuccessful memory references themselves are external.
This is the 4 KiB profile of UserWalk; in particular stale TLB entries,
concurrent page-table edits, DMA and accessed/dirty-bit updates are excluded.
-/
namespace FormLang.Machine.PagedUser
open Proc Session EndToEnd SourceClock UserWalk UserWindow

/-- The ordered physical log. After each byte the next translation observes
    its direct-map effect, including when the virtual addresses alias. -/
def route (cr3 : Word) (m : RAM) : Bytes → Option Bytes
  | [] => some []
  | (va,b) :: ws => do
    let p ← walk m cr3 va
    let ps ← route cr3 (store (alias p,b) m) ws
    return (p,b) :: ps

/-- Snapshot evaluation, justified only when tables are owned. -/
def snapshot (cr3 : Word) (m : RAM) : Bytes → Option Bytes
  | [] => some []
  | (va,b) :: ws => do
    let p ← walk m cr3 va
    let ps ← snapshot cr3 m ws
    return (p,b) :: ps

variable {v p : Bytes} {m : RAM} {cr3 : Word} {tables : Nat → Prop}

theorem range (ok : route cr3 m v = some p) : Range p := by
  induction v generalizing m p with
  | nil => simp [route] at ok; simp [ok,Range]
  | cons w v ih =>
    obtain ⟨va,b⟩ := w
    simp [route, Option.bind_eq_some_iff] at ok
    obtain ⟨a,hit,ps,tail,rfl⟩ := ok
    intro z mem
    rcases List.mem_cons.mp mem with rfl | t
    · have h := bounds hit; exact ⟨h.1,h.2.1⟩
    · exact ih tail z t

private theorem agree (v : Bytes) {n : RAM} (eq : ∀ a, walk n cr3 a = walk m cr3 a) :
    snapshot cr3 n v = snapshot cr3 m v := by
  induction v with
  | nil => rfl
  | cons w v ih => simp only [snapshot,eq,ih]

/-- Ownership and separation of the paging hierarchy prevent both new
    unauthorized translations and disappearance of earlier mappings. -/
theorem fixed (own : UserTables.Owns tables m cr3) (v : Bytes) :
    route cr3 m v = snapshot cr3 m v ∧
    ∀ ps, route cr3 m v = some ps →
      UserTables.Owns tables (update (high ps) m) cr3 ∧
      ∀ va, walk (update (high ps) m) cr3 va = walk m cr3 va := by
  induction v generalizing m with
  | nil =>
    refine ⟨rfl, ?_⟩
    intro ps ok
    have : ps = [] := (Option.some.inj ok).symm
    subst ps; exact ⟨own,fun _ => rfl⟩
  | cons w v ih =>
    obtain ⟨va,b⟩ := w
    cases hit : walk m cr3 va with
    | none => simp [route,snapshot,hit]
    | some a =>
      obtain ⟨owns,eq⟩ := UserTables.preserve (ps := [(a,b)]) own (by
        intro w mem; simp at mem; subst w; exact ⟨va,hit⟩)
      have next := ih owns
      have same : route cr3 (store (alias a,b) m) v = snapshot cr3 m v :=
        next.1.trans (agree v eq)
      refine ⟨by simp [route,snapshot,hit,same], ?_⟩
      intro ps h
      simp [route,hit,Option.bind_eq_some_iff] at h
      obtain ⟨tail,ok,rfl⟩ := h
      have result := next.2 _ ok
      exact ⟨result.1,fun a => (result.2 a).trans (eq a)⟩

/-- The platform has to supply actual successful memory references for a
    delivered request. It need not assume any kernel-specific byte exclusions. -/
def Delivered (e : Input) (u : TrapReturn.User) (m : RAM) (b : Ports.Bank) :=
  ∀ r, e.user u m b = some r → ∃ v ps, route b.cr3 m v = some ps ∧ r.writes = high ps

def Internal (f : File) (k : Kernel.Image) (s : State Out) :=
  ∀ x, s.out.next = .inside x → Access.safe f (Access.span x s.top (Supervisor.locate k x.pc)) = true

def Users (s : State Out) (e : Input) :=
  ∀ u m, s.out.next = .outside (.user u) m → Delivered e u m s.out.bank

variable {i : Inputs} {f : File} {k : Kernel.Image} {w : World}

theorem separated {s : State Out} {e : Input} (ok : BootElf.accept f = true)
    (kernel : Internal f k s) (users : Users s e) : Access.Separated f k s e := by
  unfold Access.Separated
  cases h : s.out.next with
  | inside x => exact kernel x h
  | outside exit m =>
    cases exit <;> try trivial
    intro r hit
    obtain ⟨_,_,okp,e⟩ := users _ m h r hit
    rw [e]; exact apart ok (range okp)

/-- Whole-kernel execution with user writes justified by the live CR3 walk.
    The remaining write and depth conditions apply only inside the kernel. -/
theorem execution (file : Kernel.admit i f = .ok k)
    (depth : ∀ j, Access.Limited k (spec f k (sampled f k w) j))
    (kernel : ∀ j, Internal f k (spec f k (sampled f k w) j))
    (users : ∀ j, Users (spec f k (sampled f k w) j) ((sampled f k w).input j)) :
    Running.Faithful f k w :=
  Running.execution file depth (fun j => separated (Kernel.admitted file).elf (kernel j) (users j))

end FormLang.Machine.PagedUser
