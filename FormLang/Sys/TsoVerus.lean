import FormLang.Sys.TsoSpin
import FormLang.Sys.TsoSC

/-!
# Transfer SC postconditions, including the production SpinLock Verus trace

`transfer` is for straight-line programs. `SpinPlan.refine` instead uses the
actual protocol-filtered TSO execution relation. It handles intermediate
states, including the window after enqueue but before unlock becomes visible.
`Held` in the projection denotes the SC owner, not permission to use the
payload. The latter ends earlier. The Verus domain is all natural CPU ids,
with unused indices idle. `scripts/check-m4-verus.sh` checks the matching
Verus transition laws against the actual kernel module. No foreign axiom.
-/
namespace FormLang.Sys.Tso.Verus

/-- Transfer a foreign invariant through an explicit simulation. The foreign
step and invariant must be supplied, not assumed to hold by an oracle. -/
theorem transfer {A : Type} (view : Cfg → A) (step : A → A → Prop) (post : A → Prop)
    (preserve : ∀ a b, post a → step a b → post b)
    (sim : ∀ ts m i (hi : i < List.length ts) u n,
      SC.Local ts[i] m u n → post (view ⟨ts,m⟩) →
      view ⟨ts,m⟩ = view ⟨ts.set i u,n⟩ ∨ step (view ⟨ts,m⟩) (view ⟨ts.set i u,n⟩))
    {c d} (h : SC.check c) (ok : post (view c)) (r : Reach c d) (fin : Final d) : post (view d) := by
  have sc := SC.reduction h r fin
  clear h r fin
  induction sc with
  | refl => exact ok
  | step hi a _ ih =>
    apply ih
    rcases sim _ _ _ hi _ _ a ok with e|e
    · exact e ▸ ok
    · exact preserve _ _ ok e

namespace SpinPlan
open Spin

structure St where
  word : Bool
  pc : Nat → Pc

inductive Event where
  | cas (i : Nat) (spurious : Bool)
  | drop (i : Nat)
  | unlock (i : Nat)

def enabled (s : St) : Event → Prop
  | .cas i _ => s.pc i ≠ .held
  | .drop i | .unlock i => s.pc i = .held

def put (pc : Nat → Pc) (i : Nat) (q : Pc) := fun j => if i = j then q else pc j

def next (s : St) : Event → St
  | .cas i sp => if !s.word && !sp then ⟨true,put s.pc i .held⟩ else s
  | .drop i => ⟨false,put s.pc i .idle⟩
  | .unlock i => ⟨false,put s.pc i .window⟩

def valid (s : St) : List Event → Prop
  | [] => True
  | x::xs => enabled s x ∧ valid (next s x) xs

def run (s : St) : List Event → St
  | [] => s
  | x::xs => run (next s x) xs

def inv (s : St) := (∀ i j, s.pc i = .held → s.pc j = .held → i = j) ∧
  (s.word = true ↔ ∃ i, s.pc i = .held)

def project (q : Pc) (b : Buf) := if b.isEmpty then q else Pc.held

def view (s : State) : St :=
  ⟨decide (s.hw.mem X ≠ 0),fun i => project (s.pc i) (buf s.hw i)⟩

private theorem view_advance {s : State} {i : Nat} (hi : i < s.hw.ths.length)
    (t : Th) (n : Mem) (q : Pc) (w : Nat) :
    view (advance s i t n q w) = ⟨decide (n X ≠ 0),put (view s).pc i (project q t.buf)⟩ := by
  simp only [view,advance]
  congr 1
  funext j
  by_cases e : i = j
  · subst j; simp [put,buf,hi]
  · simp [put,buf,e,List.getElem?_set_ne e]

private theorem participating {s : State} (h : Inv s) {i} (hi : i < s.hw.ths.length) :
    Quiet (s.pc i) s.hw.ths[i].buf ∨ Busy (s.pc i) s.hw.ths[i].buf s.hw.mem s.value := by
  have e : buf s.hw i = s.hw.ths[i].buf := by simp [buf,hi]
  rw [← e]
  rcases h with ⟨_,_,g⟩|⟨_,k,hk,rest⟩
  · exact .inl (g i)
  by_cases he : k = i
  · subst k; exact .inr hk
  · exact .inl (rest _ he)

private theorem local_refine {i : Nat} {t m q v u n z w} {s : St}
    (a : Act t m q v u n z w) (good : Quiet q t.buf ∨ Busy q t.buf m v)
    (word : s.word = decide (m X ≠ 0)) (pc : s.pc i = project q t.buf) :
    let d : St := ⟨decide (n X ≠ 0),put s.pc i (project z u.buf)⟩
    d = s ∨ ∃ x, enabled s x ∧ d = next s x := by
  have same (x : Pc) (h : s.pc i = x) : put s.pc i x = s.pc := by
    funext j; by_cases e : i = j <;> simp_all [put]
  cases a with
  | cas ne =>
    simp [project] at pc
    refine .inr ⟨.cas i false,by simp [enabled,pc,ne],?_⟩
    by_cases e : m X = 0
    · simp [next,word,e,Isa.upd,project]
    · simp [next,word,e,project,same _ pc]; cases s; simp_all
  | release =>
    left
    simp [project] at pc
    simp [project,same _ pc,← word]
  | write =>
    left
    simp [project] at pc
    simp [project,same _ pc,← word]
  | read => left; simp [same _ pc,← word]
  | @flush p r _ b _ _ a w =>
    simp [project] at pc
    have key : (a = Y ∧ project q b = .held) ∨ (a = X ∧ w = 0 ∧ b = [] ∧ q ≠ .held) := by
      rcases good with ⟨_,he⟩|⟨_,⟨rfl,hd⟩|⟨ne,l,hd,he⟩⟩
      · contradiction
      · exact .inl ⟨hd (a,w) (by simp),by simp [project]⟩
      · cases l with
        | nil => simp at he; exact .inr ⟨he.1.1,he.1.2,he.2,ne⟩
        | cons x l =>
          simp at he
          obtain ⟨rfl,rfl⟩ := he
          exact .inl ⟨hd (a,w) (by simp),by simp [project]⟩
    rcases key with ⟨rfl,h⟩|⟨rfl,rfl,rfl,ne⟩
    · left
      have e : Isa.upd m Y w X = m X := rfl
      simp [e,h,same _ pc,← word]
    · right
      cases q with
      | held => contradiction
      | idle => exact ⟨.drop i,pc,by simp [next,Isa.upd,project]⟩
      | window => exact ⟨.unlock i,pc,by simp [next,Isa.upd,project]⟩

theorem refine {s t : State} (h : Run s t) (hs : Inv s) :
    ∃ xs, valid (view s) xs ∧ run (view s) xs = view t := by
  induction h with
  | refl => exact ⟨[], trivial, rfl⟩
  | @step s t u move _ ih =>
    obtain ⟨xs,ok,r⟩ := ih (step_inv hs move)
    cases move with
    | @cpu i t m q v hi a =>
      have e : (view s).pc i = project (s.pc i) s.hw.ths[i].buf := by simp [view,buf,hi]
      rw [view_advance hi] at ok r
      rcases local_refine a (participating hs hi) rfl e with same | ⟨x,hx,hstep⟩
      · rw [same] at ok r; exact ⟨xs,ok,r⟩
      · rw [hstep] at ok r; exact ⟨x::xs,⟨hx,ok⟩,r⟩

theorem initial (ps m) : view (start ps m) = ⟨false,fun _ => .idle⟩ := by
  simp [view,start,buf,project,Isa.upd]
  funext i
  cases ps[i]? <;> simp

theorem post {ps m t} (h : Run (start ps m) t) (P : St → Prop)
    (sc : ∀ xs, valid ⟨false,fun _ => .idle⟩ xs → P (run ⟨false,fun _ => .idle⟩ xs)) :
    P (view t) := by
  obtain ⟨xs,v,e⟩ := refine h (init_inv ps m)
  rw [initial] at v e
  rw [← e]; exact sc xs v

private theorem preserve {s : St} (h : inv s) (x : Event) (e : enabled s x) : inv (next s x) := by
  have release (i : Nat) (he : s.pc i = .held) (q : Pc) (ne : q ≠ .held) :
      inv ⟨false,put s.pc i q⟩ := by
    have none (j : Nat) : put s.pc i q j ≠ .held := by
      unfold put; split
      · exact ne
      · rename_i hn; exact fun a => hn (h.1 _ _ he a)
    simp [inv,none]
  cases x with
  | drop i => exact release i e _ (by decide)
  | unlock i => exact release i e _ (by decide)
  | cas i sp =>
    rw [next]; split
    · rename_i ok
      have absent (j : Nat) : s.pc j ≠ .held := by
        intro a; have := h.2.mpr ⟨j,a⟩; simp [this] at ok
      have owned (j : Nat) : put s.pc i .held j = .held ↔ i = j := by
        by_cases g : i = j <;> simp [put,g,absent]
      simp [inv,owned]
    · exact h

theorem trace_inv (s : St) (xs : List Event) (h : inv s) (ok : valid s xs) : inv (run s xs) := by
  induction xs generalizing s with
  | nil => exact h
  | cons x xs ih => exact ih _ (preserve h x ok.1) ok.2

theorem verified {ps m t} (h : Run (start ps m) t) : inv (view t) :=
  post h inv (fun xs ok => trace_inv _ xs (by simp [inv]) ok)

/-- Projecting release at enqueue instead of flush violates word ownership. -/
theorem early_release_wrong : ¬inv ⟨true,fun _ => .idle⟩ := by simp [inv]

end SpinPlan
end FormLang.Sys.Tso.Verus
