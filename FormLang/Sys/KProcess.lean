import FormLang.Sys.KClone
import FormLang.Sys.KReady

/-! Serialized, single-parent process table. PID = (specialized slot, generation).
The supervisor owns GP words 60..167, including Kernel links, four shadow
records [ready, phase, generation, status], parent image 128..135 and four
private eight-word images. Start records at zero. No untrusted table writes.
Calls take expected generation in r0. Stage returns the new generation or zero.
Finish takes the parent's exclusive source limit in r1. Exit takes status in r1.
Reap is nonblocking and delivers status at word 61 only on success. -/
namespace FormLang.Sys.KProcess
open Isa

abbrev Slot := Fin 4
abbrev Mem := Nat → Nat
def base (i : Slot) := Kernel.rec i.val + 16
def dst (i : Slot) := 136 + 8*i.val
def limit : Nat := 2^64 - 1

inductive Op where | stage | finish | exit | reap
  deriving DecidableEq, Repr

def phase : Op → Nat
  | .stage => 0 | .finish => 1 | .exit => 2 | .reap => 3

def Allowed (i : Slot) (o : Op) (s : MSt) : Prop :=
  s.mem (base i + 1) = phase o ∧ s.mem (base i + 2) = s.regs 0 ∧
    s.regs 0 ≤ (if o = .stage then limit - 1 else limit)

private def guardCode (a : Nat) (o : Op) : Stmt :=
  .seq (.basic (.li 16 (a+1))) <|
  .seq (.basic (.ld 17 16)) <|
  .seq (.basic (.li 16 (phase o))) <|
  .seq (.basic (.sub 18 16 17)) <|
  .seq (.basic (.sub 19 17 16)) <|
  .seq (.basic (.li 16 (a+2))) <|
  .seq (.basic (.ld 17 16)) <|
  .seq (.basic (.sub 20 17 0)) <|
  .seq (.basic (.sub 21 0 17)) <|
  .seq (.basic (.li 16 (if o = .stage then limit - 1 else limit)))
    (.basic (.sub 17 0 16))

private def reject : Stmt := .basic (.li 16 0)
private def gate (body : Stmt) : List Nat → Stmt
  | [] => body
  | r :: rs => .ifz r (gate body rs) reject

private def put (a v : Nat) : Stmt :=
  .seq (.basic (.li 17 a)) (.seq (.basic (.li 18 v)) (.basic (.st 17 18)))

private def reserve (a : Nat) : Stmt :=
  .seq (.basic (.li 16 1)) <|
  .seq (.basic (.add 16 0 16)) <|
  .seq (.basic (.li 17 (a+2))) <|
  .seq (.basic (.st 17 16)) (put (a+1) 1)

private def retire (a : Nat) : Stmt :=
  .seq (put a 0) <| .seq (.basic (.li 17 (a+3))) <|
  .seq (.basic (.st 17 1)) <| .seq (put (a+1) 3) (.basic (.li 16 1))

private def collect (a : Nat) : Stmt :=
  .seq (.basic (.li 17 (a+3))) <| .seq (.basic (.ld 18 17)) <|
  .seq (.basic (.li 17 61)) <| .seq (.basic (.st 17 18)) <|
  .seq (put (a+3) 0) <| .seq (put (a+1) 0) (.basic (.li 16 1))

private def setup (d : Nat) : Stmt :=
  .seq (.basic (.li 4 0)) <| .seq (.basic (.add 4 1 4)) <|
  .seq (.basic (.li 0 d)) <| .seq (.basic (.li 1 128)) <|
  .seq (.basic (.li 2 8)) (.basic (.li 3 (d+8)))

private def finish (i : Slot) : Stmt :=
  .seq (setup (dst i)) <| .seq (KClone.clone 168) <|
  .ifz 16 (put (base i+1) 0) (.seq (put (base i+1) 2) (put (base i) 1))

private def action (i : Slot) : Op → Stmt
  | .stage => reserve (base i)
  | .finish => finish i
  | .exit => retire (base i)
  | .reap => collect (base i)

/-- Statement witness for `scripts/kproc/Guard.form.in` with its selected action. -/
def process (i : Slot) (o : Op) : Stmt :=
  .seq (guardCode (base i) o) (gate (action i o) [17,18,19,20,21])

abbrev code (i : Slot) (o : Op) := compile (process i o)

/-- Statement witness for `scripts/kproc/Ready.form.in`. -/
def eligible (i : Slot) : Stmt :=
  .seq (.basic (.li 17 (base i))) (.basic (.ld 16 17))

/-- Complete memory result, including the frame outside the copied image. -/
def Copied (i : Slot) (m n : Mem) : Prop :=
  (∀ k, k < 8 → n (dst i+k) = m (128+k)) ∧
  (∀ j, ¬ (dst i ≤ j ∧ j < dst i+8) → n j = m j)

def Effect (i : Slot) (o : Op) (m : Mem) (g x ret : Nat) (n : Mem) : Prop :=
  let a := base i
  match o with
  | .stage => ret = g+1 ∧ n = upd (upd m (a+2) (g+1)) (a+1) 1
  | .finish =>
    (136 ≤ x ∧ x ≤ dst i ∧ ret = 1 ∧ ∃ v, Copied i m v ∧ n = upd (upd v (a+1) 2) a 1) ∨
    (¬ (136 ≤ x ∧ x ≤ dst i) ∧ ret = 0 ∧ n = upd m (a+1) 0)
  | .exit => ret = 1 ∧ n = upd (upd (upd m a 0) (a+3) x) (a+1) 3
  | .reap => ret = 1 ∧ n = upd (upd (upd m 61 (m (a+3))) (a+3) 0) (a+1) 0

def Result (i : Slot) (o : Op) (s t : MSt) : Prop :=
  (Allowed i o s ∧ Effect i o s.mem (s.regs 0) (s.regs 1) (t.regs 16) t.mem) ∨
  (¬ Allowed i o s ∧ t.regs 16 = 0 ∧ t.mem = s.mem)

private theorem finish_spec (i : Slot) (s : MSt) :
    ∃ t c, Eval (finish i) s t c ∧ Effect i .finish s.mem (s.regs 0) (s.regs 1) (t.regs 16) t.mem := by
  let u := srun (setup (dst i)) s
  obtain ⟨v,c,e,res⟩ := KClone.clone_spec 168 u
  have pre := straight_eval (setup (dst i)) rfl s
  have d : dst i + 8 ≤ 168 := by unfold dst; omega
  have ok : KClone.accepts 168 u ↔ 136 ≤ s.regs 1 ∧ s.regs 1 ≤ dst i := by
    simp [KClone.accepts, KClone.Valid, u, setup, srun, execB, upd]
    unfold dst at *
    omega
  rcases res with ⟨h,r,copy,frame⟩ | ⟨h,r,f⟩
  · have cp : Copied i s.mem v.mem := ⟨copy,frame⟩
    refine ⟨_,_,.seq pre (.seq e (.ifz_nz (by omega : v.regs 16 ≠ 0)
      (straight_eval (.seq (put (base i+1) 2) (put (base i) 1)) rfl v))),
      .inl ⟨(ok.mp h).1,(ok.mp h).2,?_,v.mem,cp,rfl⟩⟩
    exact r
  · refine ⟨_,_,.seq pre (.seq e (.ifz_z r (straight_eval (put (base i+1) 0) rfl v))),
      .inr ⟨mt ok.mpr h,r,?_⟩⟩
    change upd v.mem _ _ = _
    rw [f]; rfl

private theorem act (i : Slot) (o : Op) (s : MSt) :
    ∃ t c, Eval (action i o) s t c ∧ Effect i o s.mem (s.regs 0) (s.regs 1) (t.regs 16) t.mem := by
  cases o with
  | finish => exact finish_spec i s
  | _ => exact ⟨_,_,straight_eval _ rfl s,rfl,rfl⟩

private def clear (s : MSt) : List Nat → Prop
  | [] => True
  | r :: rs => s.regs r = 0 ∧ clear s rs

private theorem gated (p : Stmt) (s t : MSt) (rs : List Nat) (h : clear s rs)
    {c} (e : Eval p s t c) : ∃ b, Eval (gate p rs) s t b := by
  induction rs with
  | nil => exact ⟨_,e⟩
  | cons r rs ih =>
    obtain ⟨z,h⟩ := h
    obtain ⟨_,a⟩ := ih h
    exact ⟨_,.ifz_z z a⟩

private theorem denied (p : Stmt) (s : MSt) (rs : List Nat) (h : ¬ clear s rs) :
    ∃ c, Eval (gate p rs) s (execB (.li 16 0) s) c := by
  induction rs with
  | nil => exact absurd trivial h
  | cons r rs ih =>
    by_cases z : s.regs r = 0
    · obtain ⟨_,e⟩ := ih (fun a => h ⟨z,a⟩)
      exact ⟨_,.ifz_z z e⟩
    · exact ⟨_,.ifz_nz z .basic⟩

theorem process_spec (i : Slot) (o : Op) (s : MSt) :
    ∃ t c, Eval (process i o) s t c ∧ Result i o s t := by
  let u := srun (guardCode (base i) o) s
  have pre := straight_eval (guardCode (base i) o) rfl s
  have ok : clear u [17,18,19,20,21] ↔ Allowed i o s := by
    simp [u, guardCode, srun, clear, execB, upd, Allowed]
    omega
  by_cases h : Allowed i o s
  · obtain ⟨t,c,e,res⟩ := act i o u
    obtain ⟨b,g⟩ := gated _ _ _ _ (ok.mpr h) e
    exact ⟨_,_,.seq pre g,.inl ⟨h,res⟩⟩
  · obtain ⟨b,g⟩ := denied (action i o) _ _ (mt ok.mp h)
    exact ⟨_,_,.seq pre g,.inr ⟨h,rfl,rfl⟩⟩

theorem total (i : Slot) (o : Op) (s : MSt) :
    ∃ t c, Steps (code i o) 0 s (code i o).length t c ∧ Result i o s t := by
  obtain ⟨t,c,e,h⟩ := process_spec i o s
  exact ⟨t,c,compile_run e,h⟩

theorem contract {i o s t c} (e : Steps (code i o) 0 s (code i o).length t c) : Result i o s t := by
  obtain ⟨_,_,run,h⟩ := total i o s
  obtain ⟨rfl,rfl⟩ := Steps.det (by simp [fetch]) e run
  exact h

/-- In particular, links, CUR, parent and other slots' private images survive. -/
theorem frame {i o s t} (h : Result i o s t) (j : Nat) (mail : j ≠ 61)
    (record : ¬ (base i ≤ j ∧ j < base i+4)) (image : ¬ (dst i ≤ j ∧ j < dst i+8)) :
    t.mem j = s.mem j := by
  have a : j ≠ base i := by omega
  have b : j ≠ base i+1 := by omega
  have c : j ≠ base i+2 := by omega
  have d : j ≠ base i+3 := by omega
  rcases h with ⟨_,e⟩ | ⟨_,_,f⟩
  · cases o <;> simp only [Effect] at e
    case finish =>
      rcases e with ⟨_,_,_,v,cp,f⟩ | ⟨_,_,f⟩
      · simpa [f,upd,a,b] using cp.2 j image
      · simp [f,upd,b]
    all_goals simp [e.2,upd,a,b,c,d,mail]
  · rw [f]

private theorem other {i o s t} (h : Result i o s t) {k : Slot} (ne : k ≠ i)
    (l : Nat) (hl : l < 4) : t.mem (base k+l) = s.mem (base k+l) := by
  have diff : k.val ≠ i.val := fun eq => ne (Fin.ext eq)
  apply frame h <;> unfold base Kernel.rec Kernel.TT <;> try unfold dst
  all_goals omega

def Valid (m : Mem) : Prop := ∀ i : Slot,
  m (base i+2) ≤ limit ∧ m (base i+1) ≤ 3 ∧ (m (base i) ≠ 0 ↔ m (base i+1) = 2)

theorem initial {m : Mem} (zero : ∀ j, 80 ≤ j → j < 96 → m j = 0) : Valid m := by
  intro i
  have l : 80 ≤ base i ∧ base i+2 < 96 := by unfold base Kernel.rec Kernel.TT; omega
  rw [zero _ (by omega) (by omega), zero _ (by omega) (by omega), zero _ (by omega) (by omega)]
  simp

/-- Every accepted reservation consumes a generation, even if copying fails.
No path reduces a generation or wraps at the machine-word boundary. -/
theorem preserve {i o s t} (h : Result i o s t) (inv : Valid s.mem) :
    Valid t.mem ∧ ∀ k : Slot, s.mem (base k+2) ≤ t.mem (base k+2) := by
  suffices ∀ k : Slot, (t.mem (base k+2) ≤ limit ∧ t.mem (base k+1) ≤ 3 ∧
      (t.mem (base k) ≠ 0 ↔ t.mem (base k+1) = 2)) ∧ s.mem (base k+2) ≤ t.mem (base k+2) from
    ⟨fun k => (this k).1, fun k => (this k).2⟩
  intro k
  by_cases ne : k ≠ i
  · rw [other h ne 2 (by decide), other h ne 1 (by decide),
        show t.mem (base k) = s.mem (base k) from other h ne 0 (by decide)]
    exact ⟨inv k,Nat.le_refl _⟩
  have eq := Classical.byContradiction ne
  subst k
  obtain ⟨bound,ph,ready⟩ := inv i
  rcases h with ⟨⟨p,g,b⟩,e⟩ | ⟨_,_,f⟩
  · have lo : 80 ≤ base i ∧ base i+3 < dst i := by unfold base Kernel.rec Kernel.TT dst; omega
    have positive : 0 < limit := by decide
    cases o <;> simp [phase,Effect] at p b e
    case finish =>
      rcases e with ⟨_,_,_,v,cp,f⟩ | ⟨_,_,f⟩
      · have gen := cp.2 (base i+2) (by omega)
        simp [f,upd,gen,bound]
      · simp [f,upd]; omega
    all_goals simp [e.2,upd,show base i ≠ 61 by omega,show base i+2 ≠ 61 by omega] <;> omega
  · rw [f]; exact ⟨inv i,Nat.le_refl _⟩

/-- Publication is exclusive to a completed full-image copy. -/
theorem published {i o s t} (h : Result i o s t) (off : s.mem (base i) = 0)
    (on : t.mem (base i) ≠ 0) : o = .finish ∧ s.mem (base i+1) = 1 ∧
    s.mem (base i+2) = s.regs 0 ∧ t.regs 16 = 1 ∧
    ∀ k, k < 8 → t.mem (dst i+k) = s.mem (128+k) := by
  have lo : 80 ≤ base i ∧ base i+3 < dst i := by unfold base Kernel.rec Kernel.TT dst; omega
  rcases h with ⟨⟨p,g,_⟩,e⟩ | ⟨_,_,f⟩
  · cases o <;> simp only [Effect] at e
    case finish =>
      rcases e with ⟨_,_,r,v,cp,f⟩ | ⟨_,_,f⟩
      · refine ⟨rfl,p,g,r,fun k hk => ?_⟩
        simp [f,upd,show dst i+k ≠ base i by omega,show dst i+k ≠ base i+1 by omega,cp.1 k hk]
      · simp [f,upd,off] at on
    all_goals simp [e.2,upd,off,show base i ≠ 61 by omega] at on
  · simp [f,off] at on

theorem stale {i o s t c} (run : Steps (code i o) 0 s (code i o).length t c)
    (old : s.regs 0 ≠ s.mem (base i+2)) : t.regs 16 = 0 ∧ t.mem = s.mem := by
  rcases contract run with ⟨⟨_,g,_⟩,_⟩ | ⟨_,r⟩
  · exact absurd g.symm old
  · exact r

/-- With no intervening memory changes the matching wait receives the full
exit word. A second wait, even with a different generation, cannot succeed. -/
theorem wait_once {i s t u v w z c d b}
    (leave : Steps (code i .exit) 0 s (code i .exit).length t c) (ok : t.regs 16 = 1)
    (same : u.mem = t.mem) (pid : u.regs 0 = s.regs 0)
    (wait : Steps (code i .reap) 0 u (code i .reap).length v d)
    (again : w.mem = v.mem) (retry : Steps (code i .reap) 0 w (code i .reap).length z b) :
    v.regs 16 = 1 ∧ v.mem 61 = s.regs 1 ∧ v.mem (base i+1) = 0 ∧
    z.regs 16 = 0 ∧ z.mem = v.mem := by
  have lo : 80 ≤ base i := by unfold base Kernel.rec Kernel.TT; omega
  rcases contract leave with ⟨⟨_,g,bound⟩,_,f⟩ | ⟨_,r,_⟩
  · have allowed : Allowed i .reap u := by
      simp [Allowed,phase,same,f,upd,g,pid]
      exact bound
    rcases contract wait with ⟨_,r,m⟩ | ⟨bad,_⟩
    · have free : v.mem (base i+1) = 0 := by simp [m,upd]
      refine ⟨r,?_,free,?_⟩
      · simp [m,same,f,upd,show 61 ≠ base i+1 by omega,show 61 ≠ base i+3 by omega]
      · rcases contract retry with ⟨⟨p,_⟩,_⟩ | ⟨_,r',m'⟩
        · simp [again,free,phase] at p
        · exact ⟨r',m'.trans again⟩
    · exact absurd allowed bad
  · omega

/-- Serialized histories allow arbitrary arguments between calls. -/
inductive History : Mem → Mem → Prop where
  | nil (m) : History m m
  | call {m s t i o c} : History m s.mem → Steps (code i o) 0 s (code i o).length t c → History m t.mem

theorem history {m n} (h : History m n) (inv : Valid m) :
    Valid n ∧ ∀ i : Slot, m (base i+2) ≤ n (base i+2) := by
  induction h with
  | nil => exact ⟨inv,fun _ => Nat.le_refl _⟩
  | call _ run ih =>
    obtain ⟨v,mon⟩ := ih
    obtain ⟨w,next⟩ := preserve (contract run) v
    exact ⟨w,fun i => Nat.le_trans (mon i) (next i)⟩

/-- A successful stage permanently invalidates the previous token. -/
theorem reuse {i s t u v o c d} (inv : Valid s.mem)
    (start : Steps (code i .stage) 0 s (code i .stage).length t c) (ok : t.regs 16 ≠ 0)
    (later : History t.mem u.mem) (old : u.regs 0 = s.regs 0)
    (run : Steps (code i o) 0 u (code i o).length v d) : v.regs 16 = 0 ∧ v.mem = u.mem := by
  have h := contract start
  have mono := (history later (preserve h inv).1).2 i
  apply stale run
  rcases h with ⟨_,_,f⟩ | ⟨_,r,_⟩
  · simp [f,upd] at mono
    omega
  · contradiction

theorem eligible_spec (i : Slot) (s : MSt) (inv : Valid s.mem) :
    let C := compile (eligible i)
    ∃ t c, Steps C 0 s C.length t c ∧ t.mem = s.mem ∧
      (t.regs 16 ≠ 0 ↔ s.mem (base i+1) = 2) := by
  exact ⟨_,_,compile_run (straight_eval (eligible i) rfl s),rfl,(inv i).2.2⟩

theorem links {i o s t} (h : Result i o s t) (hr : Kernel.Ring 4 s.mem) :
    Kernel.Ring 4 t.mem ∧ t.mem Kernel.CUR = s.mem Kernel.CUR := by
  constructor
  · intro j hj
    rw [← hr j hj]
    apply frame h <;> simp only [base,Kernel.rec,Kernel.TT,dst] <;> omega
  · apply frame h <;> simp only [Kernel.CUR,base,Kernel.rec,Kernel.TT,dst] <;> omega

/-- The existing round-robin scheduler selects a live child or proves no
live child exists, not merely that the current child was blocked. -/
theorem dispatch (s : MSt) (inv : Valid s.mem) (hr : Kernel.Ring 4 s.mem)
    (cur : Slot) (hc : s.mem Kernel.CUR = Kernel.rec cur.val)
    (n : s.regs 0 = 4) (d : s.regs 1 = 16) :
    ∃ t c, KReady.Ran s t c ∧ Valid t.mem ∧
      ((∃ i : Slot, s.mem (base i+1) = 2 ∧ KReady.Selected s t i.val) ∨
       ((∀ i : Slot, s.mem (base i+1) ≠ 2) ∧ KReady.Idle s t)) := by
  have keep {t} (out : (∃ j, KReady.Selected s t j) ∨ KReady.Idle s t) : Valid t.mem := by
    have f := (KReady.isolated hr out).1
    intro i
    have lo : Kernel.CUR < base i := by unfold Kernel.CUR base Kernel.rec Kernel.TT; omega
    rw [f _ (by omega),f _ (by omega),f _ (by omega)]
    exact inv i
  rcases KReady.schedule_spec s n hr cur.isLt hc with ⟨k,t,_,first,e,sel⟩ | ⟨all,t,e,idle⟩
  · let i : Slot := ⟨KReady.candidate 4 cur.val k, Nat.mod_lt _ (by decide)⟩
    have f := first.1
    rw [d] at f
    exact ⟨_,_,e,keep (.inl ⟨_,sel⟩),.inl ⟨i,(inv i).2.2.mp f,sel⟩⟩
  · refine ⟨_,_,e,keep (.inr idle),.inr ⟨fun i live => ?_,idle⟩⟩
    have f := all i.val i.isLt
    rw [d] at f
    exact (inv i).2.2.mpr live f

end FormLang.Sys.KProcess
