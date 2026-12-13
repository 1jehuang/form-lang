import FormLang.Backend.X64QuotaLow

/-! Accounting across finite interruptions. Only the two saved words and
fourteen row words are protected between quota calls. In particular neither
CUR nor either data page is assumed stable. Scheduling is at the ISA boundary,
not a claim about execution of the supervisor wrapper. -/
namespace FormLang.Architecture.BootQuotaChain
open Isa Sys KAdmission KBootQuota
open Backend.X64.Quota

private theorem scheduled {r m i keep n} (h : Schedule r m i keep n) : ∀ j, Same j m n := by
  obtain ⟨_,⟨_,_,run',rfl,_⟩,f⟩ := schedule r m i keep
  obtain ⟨_,_,run,rfl,_⟩ := h
  obtain ⟨rfl,_⟩ := Steps.det (fetch_end _) run run'
  exact f

/-- A scheduler invocation can choose either tenant and either branch.
An unrelated interruption can depend on the entire current memory. -/
inductive Action where
  | dispatch (scratch : Mem) (i keep : Bool)
  | interrupt (step : Mem → Mem) (frame : ∀ m i, Same i m (step m))

def Action.Exec : Action → Mem → Mem → Prop
  | .dispatch r i keep, m, n => Schedule r m i keep n
  | .interrupt step _, m, n => n = step m

inductive Run : List Action → Mem → Mem → Prop where
  | nil (m) : Run [] m m
  | cons {a as m u n} : Action.Exec a m u → Run as u n → Run (a :: as) m n

theorem run (as : List Action) (m : Mem) : ∃ n, Run as m n := by
  induction as generalizing m with
  | nil => exact ⟨m,.nil _⟩
  | cons a as ih =>
    have step : ∃ u, a.Exec m u := by
      cases a with
      | dispatch r i keep =>
        obtain ⟨u,h,_⟩ := schedule r m i keep
        exact ⟨u,h⟩
      | interrupt f _ => exact ⟨f m,rfl⟩
    obtain ⟨u,h⟩ := step
    obtain ⟨n,t⟩ := ih u
    exact ⟨n,.cons h t⟩

theorem Run.frame {as m n} (h : Run as m n) (i : Bool) : Same i m n := by
  induction h with
  | nil => exact ⟨rfl,fun _ _ => rfl⟩
  | @cons a as m u n step _ ih =>
    have f : Same i m u := by
      cases a with
      | dispatch _ _ _ => exact scheduled step i
      | interrupt g frame =>
        change u = g m at step
        rw [step]; exact frame m i
    exact ⟨ih.1.trans f.1,fun k hk => (ih.2 k hk).trans (f.2 k hk)⟩

-- Transfer the constructive KBootQuota postconditions to *any* execution.
private theorem call_unique {r i op m n n' bit} (h : Call r i op m n bit)
    (g : Call r i op m n' bit) : n = n' := by
  obtain ⟨_,_,e,_,view,low⟩ := h
  obtain ⟨_,_,e',_,view',low'⟩ := g
  obtain ⟨rfl,_⟩ := Eval.det e e'
  funext j
  by_cases lt : j < base
  · exact (low j lt).trans (low' j lt).symm
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt lt)
  exact congrFun (view.trans view'.symm) k

private theorem reset_unique {r m p k n n'} (h : Reset r m p k n) (g : Reset r m p k n') :
    n = n' := by
  obtain ⟨_,_,_,a⟩ := h
  obtain ⟨_,_,_,b⟩ := g
  exact funext fun j => (a j).trans (b j).symm

private theorem launch_unique {r m i n n'} (h : Launch r m i n) (g : Launch r m i n') :
    n = n' := by
  obtain ⟨_,_,a,_,b⟩ := h
  obtain ⟨_,_,c,_,d⟩ := g
  obtain rfl := call_unique a c
  exact call_unique b d

theorem started {r m n} (h : Start r m n) : ∀ i, Held n i (m (data i + 2)) false := by
  obtain ⟨_,⟨_,_,z,a,_,b⟩,both⟩ := start r m ((start_iff r m).mp ⟨n,h⟩)
  obtain ⟨_,_,z',a',_,b'⟩ := h
  obtain rfl := reset_unique z z'
  obtain rfl := launch_unique a a'
  obtain rfl := launch_unique b b'
  exact both

theorem ended {r m i n fuel} (h : EndService r m i n) (live : Held m i fuel false) :
    Held n i fuel true ∧ Same (!i) m n := by
  obtain ⟨_,⟨_,z,a,_⟩,done,peer,_⟩ := retire r live
  obtain ⟨_,⟨_,z',a',_⟩,s⟩ := h
  obtain rfl := reset_unique z z'
  obtain rfl := call_unique a a'
  have f := scheduled s (!i)
  exact ⟨done.move (scheduled s i),f.1.trans peer.1,
    fun k hk => (f.2 k hk).trans (peer.2 k hk)⟩

/-- The per-tenant conjunct of KAdmission.Valid. Unrelated rows may be dirty. -/
def ValidAt (m : Mem) (t : Tenant) :=
  m (row t) ≤ maxWord ∧
  m (slot t false + 2) + m (slot t true + 2) ≤ m (row t) ∧
  ∀ b : Bool, let p := slot t b
    m p ≤ 2 ∧ (m p = 0 ↔ m (p+2) = 0) ∧ m (p+1) ≤ maxWord ∧
      (m p ≠ 0 → m (p+1) < maxWord)

theorem validAt {m i fuel done} (h : Held m i fuel done) : ValidAt (arena m) (idOf i) := by
  obtain ⟨_,bound,c,p,e,q,a,b,d⟩ := h
  refine ⟨?_,?_,?_⟩
  · change m (addr i) ≤ maxWord
    rw [c]; decide
  · change m (addr i + 3) + m (addr i + 6) ≤ m (addr i)
    rw [q,d,c]; split <;> omega
  intro s
  cases s
  · change m (addr i + 1) ≤ 2 ∧ (m (addr i + 1) = 0 ↔ m (addr i + 3) = 0) ∧
      m (addr i + 2) ≤ maxWord ∧ (m (addr i + 1) ≠ 0 → m (addr i + 2) < maxWord)
    rw [p,q,e]; cases done <;> simp [maxWord]
  · change m (addr i + 4) ≤ 2 ∧ (m (addr i + 4) = 0 ↔ m (addr i + 6) = 0) ∧
      m (addr i + 5) ≤ maxWord ∧ (m (addr i + 4) ≠ 0 → m (addr i + 5) < maxWord)
    rw [a,b,d]; simp

theorem valid {m} {fuel : Bool → Nat} (both : ∀ i, Held m i (fuel i) true)
    (others : ∀ t, (∀ i, t ≠ idOf i) → ValidAt (arena m) t) : Valid (arena m) := by
  intro t
  by_cases h : ∃ i, t = idOf i
  · obtain ⟨i,rfl⟩ := h; exact validAt (both i)
  · exact others t fun i eq => h ⟨i,eq⟩

/-- Epoch zero cannot be replayed, even with changed scratch, op or quantity. -/
def NoReplay (m : Mem) (i : Bool) := ∀ r q op u c,
  Eval (gen (transition (idOf i) false op)) (args r (arena m) 0 q) u c →
    u.regs 16 = 0 ∧ u.mem = arena m

theorem noReplay {m i fuel} (h : Held m i fuel true) : NoReplay m i := by
  intro r q op u c ev
  obtain ⟨_,_,ev',res⟩ := stale h r q op
  obtain ⟨rfl,_⟩ := Eval.det ev ev'
  exact res

/-- No postconditions are required of starts, schedules or retirements. -/
structure Chain (r m : Mem) (first : Bool) (xs ys : List Action) where
  launched : Mem
  beforeFirst : Mem
  afterFirst : Mem
  beforeLast : Mem
  terminal : Mem
  boot : Start r m launched
  left : Run xs launched beforeFirst
  one : EndService r beforeFirst first afterFirst
  right : Run ys afterFirst beforeLast
  two : EndService r beforeLast (!first) terminal

theorem possible (r m : Mem) (first : Bool) (xs ys : List Action) :
    Nonempty (Chain r m first xs ys) ↔ ∀ i, m (data i + 2) ≤ 256 := by
  constructor
  · rintro ⟨c⟩; exact (start_iff r m).mp ⟨_,c.boot⟩
  intro ok
  obtain ⟨a,s,h⟩ := start r m ok
  obtain ⟨b,x⟩ := run xs a
  obtain ⟨c,u,_,f⟩ := endService r ((h first).move (x.frame first))
  obtain ⟨d,y⟩ := run ys c
  have peer := ((h (!first)).move (x.frame _)).move f
  obtain ⟨e,v,_⟩ := endService r (peer.move (y.frame _))
  exact ⟨⟨a,b,c,d,e,s,x,u,y,v⟩⟩

private theorem nativeEnd {b r m i n} (gate : PairedImage.accept b)
    (h : EndService r m i n) : Low.NativeEnd b r m i n := by
  obtain ⟨u,a,d⟩ := h
  obtain ⟨w,s,e⟩ := Low.retire gate a
  exact ⟨w,u,s,e,d⟩

/-- The same intermediate memories witness the native quota pairs and the
accounting invariants. No native claim is made about interrupts or schedules. -/
theorem safe {b r m first xs ys} (gate : PairedImage.accept b)
    (load : ∀ i, m (data i + 2) = gas b i) (c : Chain r m first xs ys) :
    Low.NativeStart b r m c.launched ∧
    (∀ i, Held c.beforeFirst i (gas b i) false) ∧
    Low.NativeEnd b r c.beforeFirst first c.afterFirst ∧
    Held c.beforeLast first (gas b first) true ∧ NoReplay c.beforeLast first ∧
    Held c.beforeLast (!first) (gas b (!first)) false ∧
    Low.NativeEnd b r c.beforeLast (!first) c.terminal ∧
    ∀ i, Held c.terminal i (gas b i) true ∧ ValidAt (arena c.terminal) (idOf i) ∧
      NoReplay c.terminal i := by
  have both := started c.boot
  simp only [load] at both
  have live (i) := (both i).move (c.left.frame i)
  obtain ⟨done,f⟩ := ended c.one (live first)
  have old := done.move (c.right.frame _)
  have peer := ((live (!first)).move f).move (c.right.frame _)
  obtain ⟨last,g⟩ := ended c.two peer
  rw [Bool.not_not] at g
  refine ⟨?_,live,nativeEnd gate c.one,old,noReplay old,peer,nativeEnd gate c.two,?_⟩
  · obtain ⟨w,u,z,a,h,d⟩ := c.boot
    exact ⟨w,u,z,Low.launch gate a,h,Low.launch gate d⟩
  intro i
  have held : Held c.terminal i (gas b i) true := by
    by_cases eq : i = first
    · subst i; exact old.move g
    have ne : i = !first := by cases i <;> cases first <;> first | rfl | contradiction
    subst i; exact last
  exact ⟨held,validAt held,noReplay held⟩

end FormLang.Architecture.BootQuotaChain
