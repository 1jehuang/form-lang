import FormLang.Sys.KStore

/-!
Single-writer redo journal for one authorized KStore update. The first 16384
words are home, followed by address, value and a failure-atomic valid word.
The trusted driver serializes readers too, persists each phase before starting
another and resumes with recovery after interruption. Only publish/clear need
atomic persistence. No assumption that a Sys fence persists storage.
-/
namespace FormLang.Sys.KJournal
open Isa
abbrev Mem := Nat → Nat
abbrev addr := 16384
abbrev payload := 16385
abbrev valid := 16386

inductive Phase where
  | address | data | publish | replay | clear
open Phase

def recovery := [replay, clear]
def transaction := address :: data :: publish :: recovery

-- r0 = authorized absolute word, r1 = replacement. Recovery uses neither.
private def body : Phase → Stmt
  | address => .seq (.basic (.li 16 addr)) (.basic (.st 16 0))
  | data => .seq (.basic (.li 16 payload)) (.basic (.st 16 1))
  | publish => .seq (.basic (.li 16 valid)) (.seq (.basic (.li 17 1)) (.basic (.st 16 17)))
  | replay =>
    .seq (.basic (.li 16 valid)) <|
    .seq (.basic (.ld 17 16)) <|
    .ifz 17 (.asm []) <|
    .seq (.basic (.li 18 addr)) <|
    .seq (.basic (.ld 19 18)) <|
    .seq (.basic (.li 20 payload)) <|
    .seq (.basic (.ld 21 20)) (.basic (.st 19 21))
  | clear => .seq (.basic (.li 16 valid)) (.seq (.basic (.li 17 0)) (.basic (.st 16 17)))

def program (p : Phase) : Sys Unit := emit (body p)

def redo (m : Mem) := if m valid = 0 then m else upd m (m addr) (m payload)

def effect (w v : Nat) (m : Mem) : Phase → Mem
  | address => upd m addr w
  | data => upd m payload v
  | publish => upd m valid 1
  | replay => redo m
  | clear => upd m valid 0

abbrev code (p : Phase) := compile (gen (program p))
abbrev Run (p : Phase) (s t : MSt) (c : Cost Res) := Steps (code p) 0 s (code p).length t c

theorem executes (p : Phase) (s : MSt) :
    ∃ t c, Run p s t c ∧ t.mem = effect (s.regs 0) (s.regs 1) s.mem p := by
  suffices ∃ r, exec 12 (body p) s = some r ∧
      r.1.mem = effect (s.regs 0) (s.regs 1) s.mem p by
    obtain ⟨⟨t,c⟩,h,e⟩ := this
    exact ⟨t,c,sys_correct (program p) (exec_sound _ _ _ _ _ h),e⟩
  cases p <;> simp [body,exec,execB,effect,redo,upd]
  split <;> simp_all <;> exact ⟨_,⟨_,_,_,⟨rfl,rfl⟩,rfl,rfl⟩,rfl⟩

theorem contract {p s t c} (run : Run p s t c) :
    t.mem = effect (s.regs 0) (s.regs 1) s.mem p := by
  obtain ⟨u,d,r,h⟩ := executes p s
  obtain ⟨rfl,rfl⟩ := Steps.det (by simp [fetch]) run r
  exact h

/-- Completed phase calls, reloading arguments at each boundary. -/
def finish (w v : Nat) (m : Mem) (ps : List Phase) := ps.foldl (effect w v) m

inductive Calls (w v : Nat) : Mem → List Phase → Mem → Prop where
  | nil : Calls w v m [] m
  | cons {s t : MSt} : s.regs 0 = w → s.regs 1 = v → Run p s t c →
      Calls w v t.mem ps d → Calls w v s.mem (p :: ps) d

theorem calls_iff {w v m ps d} : Calls w v m ps d ↔ d = finish w v m ps := by
  constructor
  · intro calls
    induction calls with
    | nil => rfl
    | cons a b r _ ih => rw [ih,contract r,a,b]; rfl
  · rintro rfl
    induction ps generalizing m with
    | nil => exact .nil
    | cons p ps ih =>
      let s : MSt := ⟨fun i => if i = 0 then w else v,m⟩
      obtain ⟨t,c,r,e⟩ := executes p s
      apply Calls.cons rfl rfl r
      rw [e]
      exact ih

/-- Persistence contract. Stop before any phase (including after the last),
advance past a completely durable phase, or tear just the current non-marker
write to an arbitrary word. No late writes after restart, collateral damage,
or reordering across completed barriers. Clean replay has no write. -/
inductive Cut (w v : Nat) : Mem → List Phase → Mem → Prop where
  | stop : Cut w v m ps m
  | advance : Cut w v (effect w v m p) ps d → Cut w v m (p :: ps) d
  | tornAddr : Cut w v m (address :: ps) (upd m addr x)
  | tornData : Cut w v m (data :: ps) (upd m payload x)
  | tornHome : m valid ≠ 0 → Cut w v m (replay :: ps) (upd m (m addr) x)

theorem any_prefix (w v n m ps) : Cut w v m ps (finish w v m (ps.take n)) := by
  induction ps generalizing m n with
  | nil => cases n <;> exact .stop
  | cons p ps ih =>
    cases n with
    | zero => exact .stop
    | succ n => exact .advance (ih n _)

def home (m : Mem) : Fin addr → Nat := fun i => m i.val
def restart (m : Mem) := finish 0 0 m recovery
def Ready (m : Mem) := m valid = 0 ∨ m addr < addr

theorem restart_clean (m) : restart m valid = 0 := by
  simp [restart,finish,recovery,effect,upd]

theorem recovered (m) : home (restart m) = home (redo m) := by
  funext i
  have ne : i.val ≠ valid := Nat.ne_of_lt (Nat.lt_trans i.isLt (by decide))
  simp [restart,finish,recovery,effect,home,upd,ne]

-- Recovery itself may be interrupted and retried, including torn home writes.
theorem retry {m d w v} (ok : Ready m) (cut : Cut w v m recovery d) :
    Ready d ∧ home (redo d) = home (redo m) := by
  by_cases h : m valid = 0
  · cases cut with
    | stop => exact ⟨ok,rfl⟩
    | tornHome n => contradiction
    | advance c =>
      cases c with
      | stop => simpa [effect,redo,h] using ok
      | advance c =>
        cases c
        refine ⟨Or.inl rfl, ?_⟩
        exact (recovered m)
  have b := ok.resolve_left h
  have e : valid ≠ m addr := Nat.ne_of_gt (Nat.lt_trans b (by decide))
  have f : addr ≠ m addr := Nat.ne_of_gt b
  have g : payload ≠ m addr := Nat.ne_of_gt (Nat.lt_trans b (by decide))
  cases cut with
  | stop => exact ⟨ok,rfl⟩
  | advance c =>
    cases c with
    | advance c => cases c; exact ⟨Or.inl rfl, recovered m⟩
    | stop =>
      constructor
      · exact Or.inr (by simp [effect,redo,h,upd,f,b])
      · funext i; by_cases eq : i.val = m addr <;> simp [eq,home,effect,redo,upd,h,e,f,g]
  | tornHome =>
    constructor
    · exact Or.inr (by simp [upd,f,b])
    · funext i; by_cases eq : i.val = m addr <;> simp [eq,home,redo,upd,h,e,f,g]

private theorem staged (m w v) (bound : w < addr) :
    let log := finish w v m [address,data,publish]
    Ready log ∧ home (redo log) = home (upd m w v) := by
  constructor
  · exact Or.inr (by simpa [finish,effect,upd,valid,payload,addr])
  · funext i
    have a := Nat.ne_of_lt i.isLt
    have b : i.val ≠ payload := Nat.ne_of_lt (Nat.lt_trans i.isLt (by decide))
    have c : i.val ≠ valid := Nat.ne_of_lt (Nat.lt_trans i.isLt (by decide))
    simp [finish,effect,home,redo,upd,a,b,c,show addr ≠ valid by decide,
      show addr ≠ payload by decide,show payload ≠ valid by decide]

theorem committed {m w v d} (bound : w < addr)
    (cut : Cut w v (finish w v m [address,data,publish]) recovery d) :
    Ready d ∧ home (restart d) = home (upd m w v) := by
  obtain ⟨ok,e⟩ := staged m w v bound
  obtain ⟨r,f⟩ := retry ok cut
  exact ⟨r,(recovered d).trans (f.trans e)⟩

/-- All home words together, not a pointwise choice. Inactive log contents
are private scratch and need not be restored. -/
theorem old_or_new {m w v d} (clean : m valid = 0) (bound : w < addr)
    (cut : Cut w v m transaction d) :
    Ready d ∧ (home (restart d) = home m ∨ home (restart d) = home (upd m w v)) := by
  cases cut
  case' advance c =>
    cases c
    case' advance c =>
      cases c
      case advance c =>
        obtain ⟨r,e⟩ := committed (m := m) (v := v) bound c
        exact ⟨r,Or.inr e⟩
  all_goals
    refine ⟨Or.inl ?_,Or.inl ((recovered _).trans ?_)⟩
    · simp [effect,upd,clean,show valid ≠ addr by decide,show valid ≠ payload by decide]
    · funext i
      have a := Nat.ne_of_lt i.isLt
      have b : i.val ≠ payload := Nat.ne_of_lt (Nat.lt_trans i.isLt (by decide))
      simp [home,effect,redo,upd,a,b,clean,show valid ≠ addr by decide,show valid ≠ payload by decide]

theorem compiled_prefix {m w v d out} (n : Nat) (clean : m valid = 0) (bound : w < addr)
    (before : Calls w v m (transaction.take n) d) (after : Calls 0 0 d recovery out) :
    out valid = 0 ∧ (home out = home m ∨ home out = home (upd m w v)) := by
  rw [calls_iff] at before after
  subst out d
  exact ⟨restart_clean _,(old_or_new clean bound (any_prefix w v n m transaction)).2⟩

theorem completed {m w v d} (bound : w < addr) (calls : Calls w v m transaction d) :
    d valid = 0 ∧ home d = home (upd m w v) := by
  rw [calls_iff] at calls
  subst d
  exact ⟨rfl,(recovered (finish w v m [address,data,publish])).trans (staged m w v bound).2⟩

theorem kstore_recovery {g s t c d} (run : KStore.Run g s t c)
    (ok : KStore.Valid g s) (op : s.regs 2 = 1) (rw : g.writable = true)
    (clean : s.mem valid = 0)
    (cut : Cut (KStore.base g.owner + s.regs 1) (s.regs 3) s.mem transaction d) :
    home (restart d) = home s.mem ∨ home (restart d) = home t.mem := by
  have grant : KStore.Granted g (KStore.base g.owner + s.regs 1) :=
    ⟨Nat.le_add_right _ _, Nat.add_lt_add_left ok.2 _⟩
  rw [(KStore.write_word run ok op rw).2.2]
  exact (old_or_new clean (KStore.bounded grant).2 cut).2

end FormLang.Sys.KJournal
