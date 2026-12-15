import FormLang.Architecture.ServiceKernel
import FormLang.Sys.KInvoke

/-! Serialized native call boundaries. The environment installs registers but
cannot replace memory between calls. Costs exclude those register handoffs. -/
namespace FormLang.Architecture.ServiceKernel
open Isa Sys KAdmission ServiceLane
variable {n : Nat} (cap : n ≤ 65536)

/-- An actual finite execution, with budgets computed from entry states. -/
inductive Calls : Mem → List (Action n) → Mem → Cost Res → Nat → Prop where
  | nil (m) : Calls m [] m 0 0
  | cons {s u : MSt} {a as m c d k} : enabled s a → Run (program cap) s a u c →
      Calls u.mem as m d k → Calls s.mem (a :: as) m (c+d) (budget s a + k)

theorem history {m as z c k} (h : Calls cap m as z c k) (v : Valid m) :
    Valid z ∧ c.get .instr ≤ k ∧ ∀ i : Fin n, (∀ a ∈ as, Other i a) →
      ∀ j, j < 7 → z (row (index cap i)+j) = m (row (index cap i)+j) := by
  induction h with
  | nil => exact ⟨v,Nat.le_refl _,fun _ _ _ _ => rfl⟩
  | cons en run _ ih =>
    obtain ⟨_,ok,cost⟩ := metered cap v en run
    obtain ⟨valid,tail,frame⟩ := ih ok
    refine ⟨valid,Nat.add_le_add cost tail,?_⟩
    intro i ne j hj
    exact (frame i (fun a ha => ne a (List.mem_cons_of_mem _ ha)) j hj).trans
      (peer cap v en run i (ne _ (List.mem_cons_self ..)) j hj)

/-- Arguments for one authenticated service request. The quota charge is a
positive reservation, not a claim that the runtime measures CPU consumption. -/
structure Job (n : Nat) where
  lane : Fin n
  q : KService.Request
  base : Nat
  charge : Nat

def Job.args (j : Job n) (m : Mem) : MSt :=
  ⟨fun r => if r = 0 then j.q.epoch else if r = 1 then j.charge else 0,m⟩

def Job.guest (j : Job n) (m : Mem) : MSt :=
  ⟨fun r => if r = 0 then j.q.input.toNat else if r = 1 then j.base else j.q.code.length,m⟩

def Job.plan (j : Job n) : List (Action n) :=
  [.account j.lane .reserve,.account j.lane .dispatch,.invoke,.reset,.account j.lane .finish]

structure Ready (j : Job n) (m : Mem) : Prop where
  valid : Valid m
  /-- Public SERVICE slots are one-based. Admission rows are zero-based. -/
  owner : j.q.owner = j.lane.val + 1
  live : j.q.cancel = false
  admit : Allowed (index cap j.lane) false .reserve (j.args m)
  loaded : KInvoke.Loaded j.q j.base (j.guest m)
  privateArena : ∀ a, j.base ≤ a → a < j.base+256 → Outside a ∧ a ≠ Kernel.CUR

private theorem success (j : Job n) {m : Mem} {op : Op} (v : Valid m)
    (allow : Allowed (index cap j.lane) false op (j.args m)) :
    ∃ u c, Run (program cap) (j.args m) (.account j.lane op) u c ∧
      Valid u.mem ∧ u.regs 16 = 1 ∧ u.mem = commit (index cap j.lane) false op (j.args m) := by
  obtain ⟨u,c,run⟩ := (implements cap).total (j.args m) (.account j.lane op) v trivial
  obtain ⟨post,ok,_⟩ := metered cap (s := j.args m) (a := .account j.lane op) v trivial run
  rcases post.1 with h|h
  · exact ⟨u,c,run,ok,h.2⟩
  · exact (h.1 allow).elim

private theorem advance (j : Job n) {m : Mem} {t : Tenant} {a b : Op}
    (allow : Allowed t false a (j.args m))
    (pair : (a = .reserve ∧ b = .dispatch) ∨ (a = .dispatch ∧ b = .finish)) :
    Allowed t false b (j.args (commit t false a (j.args m))) := by
  have low : Kernel.CUR < row t := by have := layout t false; omega
  rcases pair with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    simp [Allowed,commit,Job.args,slot,Op.before,Op.after,Isa.upd,
      show Kernel.CUR ≠ row t + 1 by omega,show Kernel.CUR ≠ row t + 1 + 1 by omega,
      show Kernel.CUR ≠ row t + 1 + 2 by omega] at allow ⊢ <;> grind

private theorem untouched (j : Job n) (t : Tenant) (op : Op) (m : Mem) (a : Nat)
    (h : Outside a) : commit t false op (j.args m) a = m a := by
  have d (k : Nat) (hk : k < 3) : a ≠ slot t false + k := by
    unfold slot; rw [Nat.add_assoc]; exact Ne.symm (h t _ (by simp; omega))
  have z : a ≠ slot t false := d 0 (by decide)
  simp [commit,Isa.upd,z,d 1 (by decide),d 2 (by decide),Job.args]

private theorem wipe_guard {j : Job n} {m z initial : Mem} (h : Ready cap j initial)
    (wipe : ∀ a, z a = if j.base ≤ a ∧ a < j.base+256 then 0 else m a) :
    Rows (j.args m) (j.args z) ∧ z Kernel.CUR = m Kernel.CUR := by
  constructor
  · intro t k hk
    apply (wipe _).trans
    exact ite_eq_right fun p => (h.privateArena _ p.1 p.2).1 t k hk rfl
  · apply (wipe _).trans
    exact ite_eq_right fun p => (h.privateArena _ p.1 p.2).2 rfl

private theorem after_wipe (j : Job n) {m z : Mem} (t : Tenant)
    (rows : Rows (j.args m) (j.args z)) (cur : z Kernel.CUR = m Kernel.CUR)
    (h : Allowed t false .finish (j.args m)) : Allowed t false .finish (j.args z) := by
  have r (k : Nat) (hk : k < 7) : z (row t+k) = m (row t+k) := rows t k hk
  have base : z (row t) = m (row t) := r 0 (by decide)
  simp only [Allowed,Job.args,slot,Bool.not_false,ite_true,Bool.false_eq_true,ite_false,
    Nat.add_assoc,Nat.reduceAdd,cur,base,r 1 (by decide),r 2 (by decide),r 3 (by decide),
    r 6 (by decide)] at h ⊢
  exact h

/-- Successful service bodies. ABI registers are fixed by the job at each
entry. No memory mutation, not even a restage, is allowed at handoffs. -/
structure Execution (j : Job n) (m : Mem) where
  reserve : MSt
  dispatch : MSt
  result : MSt
  clean : MSt
  final : MSt
  c₁ : Cost Res
  c₂ : Cost Res
  c₃ : Cost Res
  c₄ : Cost Res
  c₅ : Cost Res
  first : Run (program cap) (j.args m) (.account j.lane .reserve) reserve c₁
  second : Run (program cap) (j.args reserve.mem) (.account j.lane .dispatch) dispatch c₂
  body : KInvoke.Completed j.base (j.guest dispatch.mem) result clean c₃ c₄
  last : Run (program cap) (j.args clean.mem) (.account j.lane .finish) final c₅

variable {cap} {j : Job n} {m : Mem}

theorem total (h : Ready cap j m) : Nonempty (Execution cap j m) := by
  obtain ⟨a,c₁,e₁,va,_,_⟩ := success cap j h.valid h.admit
  obtain ⟨b,c₂,e₂⟩ := (implements cap).total (j.args a.mem) (.account j.lane .dispatch) va trivial
  obtain ⟨t,c₃,e₃⟩ := (implements cap).total (j.guest b.mem) .invoke
    ((implements cap).refines (s := j.args a.mem) (a := .account j.lane .dispatch) va trivial e₂).2
    (show j.q.input.toNat < 256 from j.q.input.toNat_lt)
  obtain ⟨u,e₄,_⟩ := KScrub.scrub_isa (KInvoke.prepareReset j.base t)
  obtain ⟨z,c₅,e₅,_⟩ := transition_spec (index cap j.lane) false .finish (j.args u.mem)
  exact ⟨⟨a,b,t,u,z,c₁,c₂,c₃,_,c₅,e₁,e₂,⟨e₃,e₄⟩,sys_correct _ e₅⟩⟩

def Execution.cost (e : Execution cap j m) := e.c₁ + (e.c₂ + (e.c₃ + (e.c₄ + (e.c₅ + 0))))

def Job.limit (j : Job n) := 54 + (54 + (19 * j.q.code.length + 12 + (1285 + (54 + 0))))

private theorem Job.limit_le (j : Job n) : j.limit ≤ 19*j.q.code.length + 1459 := by
  unfold Job.limit; omega

theorem Execution.calls (e : Execution cap j m) (h : Ready cap j m) :
    Calls cap m j.plan e.final.mem e.cost j.limit := by
  have arg : enabled (j.guest e.dispatch.mem) (Action.invoke (n := n)) := j.q.input.toNat_lt
  have reset : enabled (KInvoke.prepareReset j.base e.result) (Action.reset (n := n)) :=
    fun a lo hi => (h.privateArena a lo hi).1
  have b : budget (j.guest e.dispatch.mem) (Action.invoke (n := n)) = 19*j.q.code.length+12 := by
    change 19 * min j.q.code.length j.q.code.length + 12 = _
    rw [Nat.min_self]
  unfold Job.limit
  rw [← b]
  exact .cons (s := j.args m) trivial e.first <|
    .cons (s := j.args e.reserve.mem) trivial e.second <|
    .cons arg e.body.eval <| .cons reset e.body.reset <|
    .cons (s := j.args e.clean.mem) trivial e.last (.nil _)

private theorem committed {op : Op} {u c} (v : Valid m)
    (ok : Allowed (index cap j.lane) false op (j.args m))
    (run : Run (program cap) (j.args m) (.account j.lane op) u c) :
    Valid u.mem ∧ u.regs 16 = 1 ∧ u.mem = commit (index cap j.lane) false op (j.args m) := by
  obtain ⟨z,_,path,post⟩ := success cap j v ok
  obtain ⟨rfl,_⟩ := Steps.det (fetch_end _) run path
  exact post

structure Retired (e : Execution cap j m) : Prop where
  accepted : e.reserve.regs 16 = 1 ∧ e.dispatch.regs 16 = 1 ∧ e.final.regs 16 = 1
  output : KInvoke.receipt e.result = (KInvoke.engine j.q.input j.q.code).elim .invalid KService.Response.result
  erased : ∀ k, k < 256 → e.final.mem (j.base+k) = 0
  released : let p := slot (index cap j.lane) false
             e.final.mem p = 0 ∧ e.final.mem (p+1) = j.q.epoch+1 ∧ e.final.mem (p+2) = 0
  valid : Valid e.final.mem
  bounded : e.cost.get .instr ≤ 19*j.q.code.length + 1459
  isolated : ∀ i, i ≠ j.lane → ∀ k, k < 7 →
    e.final.mem (row (index cap i)+k) = m (row (index cap i)+k)

theorem retire (h : Ready cap j m) (e : Execution cap j m) : Retired e := by
  obtain ⟨va,ra,ma⟩ := committed h.valid h.admit e.first
  have second : Allowed (index cap j.lane) false .dispatch (j.args e.reserve.mem) := by
    rw [ma]; exact advance j h.admit (.inl ⟨rfl,rfl⟩)
  obtain ⟨vb,rb,mb⟩ := committed va second e.second
  have last : Allowed (index cap j.lane) false .finish (j.args e.dispatch.mem) := by
    rw [mb]; exact advance j second (.inr ⟨rfl,rfl⟩)
  have load : KInvoke.Loaded j.q j.base (j.guest e.dispatch.mem) := by
    refine ⟨h.loaded.capacity,rfl,rfl,rfl,rfl,?_⟩
    intro i hi
    have bound := h.loaded.capacity
    have out := (h.privateArena (j.base+i) (by omega) (by omega)).1
    change e.dispatch.mem _ = _
    rw [mb,untouched _ _ _ _ _ out,ma,untouched _ _ _ _ _ out]
    exact h.loaded.own i hi
  obtain ⟨result,_,_,_,wipe⟩ := KInvoke.contract load e.body
  obtain ⟨rows,cur⟩ := wipe_guard cap (m := e.dispatch.mem) h wipe
  have vc : Valid e.clean.mem := rows_valid (s := j.args e.dispatch.mem) vb rows
  obtain ⟨_,rc,mc⟩ := committed vc (after_wipe j _ rows cur last) e.last
  obtain ⟨v,cost,frame⟩ := history cap (e.calls h) h.valid
  refine ⟨⟨ra,rb,rc⟩,result,?_,?_,v,?_,?_⟩
  · intro k hk
    have out := (h.privateArena (j.base+k) (by omega) (by omega)).1
    rw [mc,untouched _ _ _ _ _ out,wipe,ite_eq_left (by omega)]
  · rw [mc]; simp [commit,Isa.upd,Op.after,Job.args]
  · exact Nat.le_trans cost j.limit_le
  · intro i ne
    apply frame i
    simp [Job.plan,Other,ne]

/-- A completed epoch cannot be reused even with different scratch registers,
charge, or choice of admission operation. -/
theorem no_replay (e : Execution cap j m) (r : Retired e) (s u : MSt) (op : Op) {c}
    (same : s.mem = e.final.mem) (stale : s.regs 0 = j.q.epoch)
    (run : Run (program cap) s (.account j.lane op) u c) :
    u.regs 16 = 0 ∧ u.mem = s.mem ∧ c.get .instr ≤ 54 := by
  have valid : Valid s.mem := same.symm ▸ r.valid
  obtain ⟨post,_,cost⟩ := metered cap (a := .account j.lane op) valid trivial run
  rcases post.1 with ⟨ok,_⟩ | ⟨_,bit,mem⟩
  · have epoch := ok.2.2.1
    rw [same,r.released.2.1,stale] at epoch
    exact (Nat.succ_ne_self _ epoch).elim
  · exact ⟨bit,mem,cost⟩

end FormLang.Architecture.ServiceKernel
