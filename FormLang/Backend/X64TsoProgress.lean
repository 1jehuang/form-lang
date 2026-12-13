import FormLang.Backend.X64TsoControl

/-! Fair publication for the existing polling and writer machine. The writer
repeatedly publishes one to a fixed shared cell. It is the only writer and
its initial FIFO is empty or contains only the same publication. TEST and JZ are independently retired, so the
first branch after publication may still take the old zero back edge. -/
namespace FormLang.Backend.X64.TsoControl.Progress
open Isa Sys.Tso

structure Pair where
  reader : Cpu
  writer : Cpu
  mem : Nat → Nat

def machine (p : Pair) : Machine := ⟨[p.reader,p.writer],p.mem⟩

inductive Event where | poll | write | flush deriving DecidableEq

/-- Label actual retirements, not whole loop iterations. No idle flush. -/
inductive Tick : Event → Pair → Pair → Prop where
  | poll {r w m v} : Retire r m v → Tick .poll ⟨r,w,m⟩ ⟨v,w,m⟩
  | write {r w m v} : Retire w m v → Tick .write ⟨r,w,m⟩ ⟨r,v,m⟩
  | flush {r role pc regs a x b z m} :
      Tick .flush ⟨r,⟨role,pc,regs,(a,x)::b,z⟩,m⟩
        ⟨r,⟨role,pc,regs,b,z⟩,upd m a x⟩

theorem Tick.native {e p q} (h : Tick e p q) : Step (machine p) (machine q) := by
  cases h with
  | poll act => exact ⟨0,by simp [machine],_,_,.issue act,rfl⟩
  | write act => exact ⟨1,by simp [machine],_,_,.issue act,rfl⟩
  | flush => exact ⟨1,by simp [machine],_,_,.flush,rfl⟩

/-- Each pending publication eventually gets a FIFO flush opportunity, and
the reader continues to retire. Writer issuance is needed only once. -/
structure Fair (x : Nat → Pair) (e : Nat → Event) : Prop where
  steps : ∀ n, Tick (e n) (x n) (x (n+1))
  writer : ∃ n, e n = .write
  drain : ∀ n, (x n).writer.buf ≠ [] → ∃ k ≥ n, e k = .flush
  reader : ∀ n, ∃ k ≥ n, e k = .poll

inductive Poll (addr : Nat) : Cpu → Prop where
  | load {r z} : r 1 = addr → Poll addr ⟨.poll,0,r,[],z⟩
  | test {r z} : r 1 = addr → Poll addr ⟨.poll,1,r,[],z⟩
  | branch {r} : r 1 = addr → Poll addr ⟨.poll,2,r,[],decide (r 0 = 0)⟩
  | exit {r z} : r 1 = addr → r 0 ≠ 0 → Poll addr ⟨.poll,3,r,[],z⟩

inductive Writer (addr : Nat) : Cpu → Prop where
  | store {r b z} : r 1 = addr → r 0 = 1 → (∀ w ∈ b, w = (addr,1)) → Writer addr ⟨.writer,0,r,b,z⟩
  | jump {r b z} : r 1 = addr → r 0 = 1 → (∀ w ∈ b, w = (addr,1)) → Writer addr ⟨.writer,1,r,b,z⟩

private theorem Writer.preserve {addr u m v} (h : Writer addr u) (step : Retire u m v) :
    Writer addr v := by
  cases h with
  | store ha hv hb =>
    cases step with
    | store =>
      refine .jump ha hv ?_
      intro w hw
      rcases List.mem_append.mp hw with old | last
      · exact hb _ old
      · simp only [List.mem_singleton] at last
        rw [last,ha,hv]; rfl
    | _ => simp [fetch,fetchX,nativeImage] at *
  | jump ha hv hb =>
    cases step with
    | jump f next =>
      simp [fetch,fetchX,nativeImage] at f
      subst_vars; cases next; exact .store rfl hv hb
    | _ => simp [fetch,fetchX,nativeImage] at *

private theorem Poll.preserve {addr u m v} (h : Poll addr u) (step : Retire u m v) :
    Poll addr v := by
  cases h <;> cases step <;> simp_all [fetch,fetchX,nativeImage,next,flags,X64.exec1,XSt.r]
  · apply Poll.test; simp_all [upd]
  · exact .branch (by assumption)
  · rename_i r _ _ _ _ hp
    by_cases z : r 0 = 0
    · simp [z] at hp; subst_vars; exact .load rfl
    · simp [z] at hp; subst_vars; exact .exit rfl z
  · subst_vars; exact .exit rfl (by assumption)


private theorem Writer.flush {addr role pc r a x b z}
    (h : Writer addr ⟨role,pc,r,(a,x)::b,z⟩) :
    a = addr ∧ x = 1 ∧ Writer addr ⟨role,pc,r,b,z⟩ := by
  cases h with
  | store ha hv hb =>
    have eq := hb _ (.head _)
    exact ⟨(Prod.mk.inj eq).1,(Prod.mk.inj eq).2,.store ha hv fun w hw => hb w (.tail _ hw)⟩
  | jump ha hv hb =>
    have eq := hb _ (.head _)
    exact ⟨(Prod.mk.inj eq).1,(Prod.mk.inj eq).2,.jump ha hv fun w hw => hb w (.tail _ hw)⟩

variable {x : Nat → Pair} {e : Nat → Event} {addr : Nat}

theorem invariant (steps : ∀ n, Tick (e n) (x n) (x (n+1))) (r : Poll addr (x 0).reader) (w : Writer addr (x 0).writer)
    (n : Nat) : Poll addr (x n).reader ∧ Writer addr (x n).writer := by
  induction n with
  | zero => exact ⟨r,w⟩
  | succ n ih =>
    have step := steps n
    generalize x n = u at ih step
    generalize x (n+1) = v at step ⊢
    generalize e n = ev at step
    cases step with
    | poll a => exact ⟨ih.1.preserve a,ih.2⟩
    | write a => exact ⟨ih.1,ih.2.preserve a⟩
    | flush => exact ⟨ih.1,ih.2.flush.2.2⟩

/-- A pending flag survives arbitrary additional writer retirements until
the first drain. A jump cannot undo a successfully enqueued store. -/
private theorem issue {u m v} (w : Writer addr u) (act : Retire u m v) :
    (u.pc = 0 ∨ u.buf ≠ []) → v.buf ≠ [] := by
  cases w <;> cases act <;> simp [fetch,fetchX,nativeImage] at *

private theorem pending (fair : Fair x e) (writer : ∀ n, Writer addr (x n).writer)
    (pc : (x 0).writer.pc = 0) : ∃ n, (x n).writer.buf ≠ [] := by
  obtain ⟨k,writes⟩ := fair.writer
  by_cases found : ∃ n, (x n).writer.buf ≠ []
  · exact found
  have empty (j : Nat) : (x j).writer.buf = [] := Classical.byContradiction fun h => found ⟨j,h⟩
  have stays (n) : (x n).writer.pc = 0 := by
    induction n with
    | zero => exact pc
    | succ n ih =>
      have step := fair.steps n
      have en := empty (n+1)
      have w := writer n
      generalize x n = u at step ih w
      generalize x (n+1) = v at step en ⊢
      generalize e n = ev at step
      cases step with
      | poll => exact ih
      | flush => exact ih
      | write a => exact False.elim (issue w a (.inl ih) en)
  have step := fair.steps k
  rw [writes] at step
  have h := stays k
  have w := writer k
  refine ⟨k+1,?_⟩
  generalize x k = u at w step h
  generalize x (k+1) = v at step ⊢
  cases step with | write a => exact issue w a (.inl h)

private theorem publication (fair : Fair x e) (writer : ∀ n, Writer addr (x n).writer)
    (pc : (x 0).writer.pc = 0) : ∃ n, ∀ k ≥ n, (x k).mem addr = 1 := by
  obtain ⟨n,p⟩ := pending fair writer pc
  obtain ⟨j,_,fl⟩ := fair.drain n p
  have advance (k) (before : (x k).mem addr = 1 ∨ e k = .flush) : (x (k+1)).mem addr = 1 := by
    have step := fair.steps k
    have w := writer k
    generalize x k = u at step w before
    generalize x (k+1) = v at step ⊢
    generalize e k = a at before step
    cases step with
    | poll => exact before.resolve_right (by decide)
    | write => exact before.resolve_right (by decide)
    | flush =>
      obtain ⟨rfl,rfl,_⟩ := w.flush
      simp [upd]
  refine ⟨j+1,fun k hk => ?_⟩
  induction hk with
  | refl => exact advance j (.inr fl)
  | step _ ih => exact advance _ (.inl ih)


/-- Remaining poll retirements after publication. A stale TEST and JZ may
need to retire before the successful LD, TEST and JZ. -/
def rank (u : Cpu) : Nat :=
  if u.pc = 3 then 0 else if u.pc = 0 then 3 else if u.pc = 1 then
    (if u.regs 0 = 0 then 5 else 2) else (if u.regs 0 = 0 then 4 else 1)

private theorem decreases {u v m} (r : Poll addr u) (one : m addr = 1)
    (act : Retire u m v) : rank v = rank u - 1 := by
  cases r <;> cases act <;> simp_all [fetch,fetchX,nativeImage,next,flags,X64.exec1,XSt.r]
  · simp_all [rank,readB,upd,W64]
  · simp [rank]; split <;> rfl
  · subst_vars; simp [rank]; split <;> simp_all
  · subst_vars; rfl

private theorem rank_step (steps : ∀ n, Tick (e n) (x n) (x (n+1))) (reader : ∀ n, Poll addr (x n).reader)
    (k : Nat) (one : (x k).mem addr = 1) :
    rank (x (k+1)).reader = rank (x k).reader - (if e k = .poll then 1 else 0) := by
  have step := steps k
  have r := reader k
  generalize x k = u at step one r ⊢
  generalize x (k+1) = v at step ⊢
  generalize e k = a at step ⊢
  cases step with
  | poll act => exact decreases r one act
  | write => rfl
  | flush => rfl

/-- Count only reader retirements in a half-open interval. -/
def polls (e : Nat → Event) (n : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => polls e n k + (if e (n+k) = .poll then 1 else 0)

private theorem done {u : Cpu} (r : Poll addr u) (z : rank u = 0) :
    u.pc = 3 ∧ u.regs 0 ≠ 0 := by
  cases r <;> simp [rank] at z ⊢ <;> first | assumption | split at z <;> contradiction

/-- The only latency bound is on reader retirements after permanent
publication. Writer instructions and flushes can occur between any two. -/
theorem five_polls (steps : ∀ n, Tick (e n) (x n) (x (n+1))) (r : Poll addr (x 0).reader) (w : Writer addr (x 0).writer)
    (n : Nat) (pub : ∀ j ≥ n, (x j).mem addr = 1) (k : Nat) (enough : 5 ≤ polls e n k) :
    (x (n+k)).reader.pc = 3 ∧ (x (n+k)).reader.regs 0 ≠ 0 := by
  have reader := fun j => (invariant steps r w j).1
  have limit : rank (x n).reader ≤ 5 := by unfold rank; repeat' first | split | decide
  have eq (j : Nat) : rank (x (n+j)).reader = rank (x n).reader - polls e n j := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [← Nat.add_assoc,rank_step steps reader (n+j) (pub _ (by omega)),ih,polls]
      omega
  exact done (reader _) (by rw [eq]; omega)

/-- Every fair schedule reaches the exit PC and stays there. No bound on
elapsed time or on the number of competitor retirements is assumed. -/
theorem progress (fair : Fair x e) (r : Poll addr (x 0).reader) (w : Writer addr (x 0).writer)
    (pc : (x 0).writer.pc = 0) :
    ∃ n, ∀ j ≥ n, (x j).mem addr = 1 ∧ (x j).reader.pc = 3 ∧ (x j).reader.regs 0 ≠ 0 := by
  have reader := fun j => (invariant fair.steps r w j).1
  obtain ⟨n,pub⟩ := publication fair (fun j => (invariant fair.steps r w j).2) pc
  have le (k j : Nat) (hn : n ≤ k) (hk : k ≤ j) : rank (x j).reader ≤ rank (x k).reader := by
    induction hk with
    | refl => exact Nat.le_refl _
    | @step j hj ih => rw [rank_step fair.steps reader j (pub j (Nat.le_trans hn hj))]; omega
  have hit (b : Nat) : ∃ k ≥ n, rank (x k).reader ≤ rank (x n).reader - b := by
    induction b with
    | zero => exact ⟨n,Nat.le_refl _,Nat.le_refl _⟩
    | succ b ih =>
      obtain ⟨k,hk,rb⟩ := ih
      obtain ⟨j,hj,tick⟩ := fair.reader k
      have := le k j hk hj
      refine ⟨j+1,by omega,?_⟩
      rw [rank_step fair.steps reader j (pub j (by omega)),ite_eq_left tick]
      omega
  obtain ⟨k,hk,zero⟩ := hit (rank (x n).reader)
  refine ⟨k,fun j hj => ⟨pub j (by omega),?_⟩⟩
  have z : rank (x j).reader = 0 := by have := le k j hk hj; omega
  exact done (reader j) z

end FormLang.Backend.X64.TsoControl.Progress
