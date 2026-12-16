import FormLang.Stage2.TermInternerGuestSearch
import FormLang.Stage2.TermInternerGuestStore

/-!
# `intern` through the result, rewrite, and rejection cuts of `term.form`

`Interner.paths` constructs an actual named-control path and identifies its
endpoint. It needs the initial heap and slot cursors but no pointer, shape,
cache, termination, or result hypothesis. `interner` exposes the smaller
contract used by the recursive rewrite proof. `Call.returns` subsequently
uses readiness and admissibility to establish heap soundness. The meter
counts guest charges, not the ISA cost existentially hidden by `Run`.
-/
namespace FormLang.Stage2.TermGuest
open TermMemo (World Key addr route)
open TermHeap (Call Search first bucketOf freeWord linked)

namespace Interner
variable {s t : St} {w u : World} {r c k : Nat}

def charged (s : St) := setReg s R.fuel (s.regs R.fuel-1)

def candidate (s : St) (r k : Nat) := scan (head (charged s)) r k

def key (s : St) : Key := ⟨s.mem (s.regs R.a+2), s.regs R.b, 0, s.regs R.lift⟩

def beta (s : St) :=
  setReg (setReg (setReg (charged s) R.node (key s).node) R.sub (key s).sub) R.cut 0

/-- The three rejection edges precede all interner stores. -/
inductive Failure (s : St) (w : World) : St → Prop where
  | empty : s.regs R.fuel = 0 → Failure s w s
  | exhausted {r : Nat} : r ≠ 0 → TermHeap.read s.mem r ≠ inputs s → Failure s w (candidate s r 0)
  | full {c k : Nat} : Search w.mem (inputs s) (first w (inputs s)) 0 c →
      k+(c+1) = s.regs R.fuel → addr w.len ≥ 16600000 → Failure s w (candidate s 0 k)

theorem Failure.frame (h : Failure s w t) :
    t.mem = s.mem ∧ t.regs R.globals = s.regs R.globals := by
  cases h <;> exact ⟨rfl, rfl⟩

/-- All registers other than the result, heap cursors, meter and scratch. -/
abbrev Fixed (r : Fin 21) := r ≠ R.node ∧ r ≠ R.heap ∧ r ≠ R.slots ∧
  r ≠ R.fuel ∧ r ≠ R.p ∧ r ≠ R.q

/-- `Loaded` covers all RAM, `heap` and `slots`. The search identifies the
actual hit or allocation, the pre-publication memory and every charge. -/
structure Returned (s t : St) (w u : World) (c : Nat) : Prop where
  loaded : Loaded t u
  go : route w.mem (s.regs R.lift) (.intern (inputs s)) = .store
  search : ∃ p d, Search w.mem (inputs s) (first w (inputs s)) p d ∧ c = d+1 ∧
    ((p ≠ 0 ∧ u = TermHeap.found w (inputs s) p ∧ t.regs R.node = p) ∨
     (p = 0 ∧ addr w.len < 16600000 ∧ u = TermHeap.allocate w (inputs s) ∧
       t.regs R.node = addr w.len))
  fuel : t.regs R.fuel + c = s.regs R.fuel
  p : t.regs R.p = bucketOf (inputs s)
  q : t.regs R.q = if u.len = w.len then s.regs R.q else freeWord (linked w (inputs s)).1 (inputs s)
  frame : ∀ r, Fixed r → t.regs r = s.regs r

/-- Derive the two heap call constructors from the observed lookup and
publication rather than assuming a heap action in the path contract. -/
theorem Returned.call (post : Returned s t w u c) :
    Call (s.regs R.k) w (.intern (inputs s)) u (t.regs R.node) c := by
  obtain ⟨p, d, trace, rfl, result⟩ := post.search
  rcases result with ⟨nz, rfl, node⟩ | ⟨rfl, room, rfl, node⟩
  · rw [node]; exact .found post.go trace nz
  · rw [node]; exact .allocate post.go trace room

theorem Returned.saved (post : Returned s t w u c) : CallSaved s t := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  all_goals exact post.frame _ (by decide)

private theorem candidate_loaded (loaded : Loaded s w) (r k) : Loaded (candidate s r k) w :=
  ⟨loaded.mem, loaded.heap, loaded.slots⟩

private theorem candidate_frame (s : St) (r k) (i : Fin 21) (fixed : Fixed i) :
    (candidate s r k).regs i = s.regs i := by
  obtain ⟨hn, _, _, hf, hp, _⟩ := fixed
  simp only [candidate, scan, head, charged, setReg, ite_eq_right hn, ite_eq_right hf,
    ite_eq_right hp]

private theorem hit (loaded : Loaded s w) (go : route w.mem (s.regs R.lift) (.intern (inputs s)) = .store)
    (trace : Search w.mem (inputs s) (first w (inputs s)) r c) (nz : r ≠ 0)
    (cost : k+(c+1) = s.regs R.fuel) :
    Returned s (cached (candidate s r k)) w (TermHeap.found w (inputs s) r) (c+1) := by
  refine ⟨found_loaded (candidate_loaded loaded r k), go,
    ⟨r, c, trace, rfl, .inl ⟨nz, rfl, rfl⟩⟩, cost, rfl, ?_, candidate_frame s r k⟩
  rw [ite_eq_left (show (TermHeap.found w (inputs s) r).len = w.len from rfl)]; rfl

private theorem allocated (go : route w.mem (s.regs R.lift) (.intern (inputs s)) = .store)
    (trace : Search w.mem (inputs s) (first w (inputs s)) 0 c) (space : addr w.len < 16600000)
    (cost : k+(c+1) = s.regs R.fuel) (built : Built (candidate s 0 k) t w) :
    Returned s t w (TermHeap.allocate w (inputs s)) (c+1) := by
  refine ⟨built.loaded, go, ⟨0, c, trace, rfl, .inr ⟨rfl, space, rfl, built.node⟩⟩,
    ?_, ?_, ?_, ?_⟩
  · rw [built.frame _ (by decide) (by decide) (by decide) (by decide)]; exact cost
  · exact built.frame _ (by decide) (by decide) (by decide) (by decide)
  · have grown : (TermHeap.allocate w (inputs s)).len ≠ w.len := Nat.succ_ne_self w.len
    rw [ite_eq_right grown]; exact built.q
  · intro i fixed
    have same := candidate_frame s 0 k i fixed
    obtain ⟨hn, hh, hs, _, _, hq⟩ := fixed
    exact (built.frame i hn hh hq hs).trans same

/-- Only applications read the head tag. Only a lambda head loads the
body and transfers to substitution, without changing the lift register. -/
private theorem dispatch (loaded : Loaded s w) (fuel : s.regs R.fuel ≠ 0) :
    (Run B.intern s B.bucket (charged s) ∧
      route w.mem (s.regs R.lift) (.intern (inputs s)) = .store) ∨
    (Run B.intern s B.rewrite (beta s) ∧
      route w.mem (s.regs R.lift) (.intern (inputs s)) = .tail (.rewrite (key s))) := by
  rw [← loaded.mem]
  unfold route inputs
  dsimp only
  by_cases other : s.regs R.tag ≠ 4
  · exact .inl ⟨.no (decide_eq_false fuel) (.assign (.yes (decide_eq_true other) .refl)),
      ite_eq_left other⟩
  rw [ite_eq_right other]
  by_cases neutral : s.mem (s.regs R.a) ≠ 3
  · exact .inl ⟨.no (decide_eq_false fuel) (.assign (.no (decide_eq_false other)
      (.yes (decide_eq_true neutral) .refl))), ite_eq_left neutral⟩
  · exact .inr ⟨.no (decide_eq_false fuel) (.assign (.no (decide_eq_false other)
      (.no (decide_eq_false neutral) (.assign (.assign (.assign (.jump .refl))))))),
      ite_eq_right neutral⟩

/-- A total local execution result. Both normal branches carry a `Call`
with charge exactly one plus the number of mismatches. `beta` consumes
only the initial charge and stops before the first rewrite instruction. -/
theorem paths (loaded : Loaded s w) (op : s.regs R.op ≠ 9) :
    (∃ t, Run B.intern s B.reject t ∧ Failure s w t) ∨
    (∃ t u c, Run B.intern s B.result t ∧ Returned s t w u c) ∨
    (Run B.intern s B.rewrite (beta s) ∧ (beta s).regs R.fuel + 1 = s.regs R.fuel ∧
      route w.mem (s.regs R.lift) (.intern (inputs s)) = .tail (.rewrite (key s))) := by
  by_cases zero : s.regs R.fuel = 0
  · exact .inl ⟨s, .yes (decide_eq_true zero) .refl, .empty zero⟩
  have paid : (charged s).regs R.fuel + 1 = s.regs R.fuel := by
    change s.regs R.fuel - 1 + 1 = _; omega
  rcases dispatch loaded zero with ⟨start, go⟩ | ⟨run, tail⟩
  · have init : Loaded (charged s) w := ⟨loaded.mem, loaded.heap, loaded.slots⟩
    rcases lookup init op with ⟨r, reject, nz, ne⟩ | ⟨r, c, k, run, trace, spent⟩
    · exact .inl ⟨_, start.trans reject, .exhausted nz ne⟩
    have cost : k+(c+1) = s.regs R.fuel := (congrArg Nat.succ spent).trans paid
    by_cases empty : r = 0
    · subst r
      have path : Run B.intern s B.allocate (candidate s 0 k) := start.trans run
      by_cases space : addr w.len < 16600000
      · obtain ⟨t, finish, built⟩ := allocate_result (candidate_loaded loaded 0 k) rfl op space
        exact .inr (.inl ⟨t, _, _, path.trans finish, allocated go trace space cost built⟩)
      · have full : s.regs R.heap ≥ 16600000 := by rw [loaded.heap]; exact Nat.le_of_not_lt space
        exact .inl ⟨_, path.trans (.yes (decide_eq_true full) .refl),
          .full trace cost (Nat.le_of_not_lt space)⟩
    · rw [destination, ite_eq_right empty] at run
      exact .inr (.inl ⟨_, _, _, start.trans (run.trans (found_result _)), hit loaded go trace empty cost⟩)
  · exact .inr (.inr ⟨run, paid, tail⟩)

end Interner

/-- Register the concrete interner paths at the public recursive call cut. -/
theorem interner : InternerCut := by
  intro s w tr _ loaded _ _ args op
  have eq : Interner.inputs s = tr := by
    unfold Interner.inputs
    rw [args.1, args.2.1, args.2.2]
  subst tr
  rcases Interner.paths loaded op with ⟨t, run, bad⟩ | ⟨t, u, c, run, post⟩ | ⟨run, cost, go⟩
  · exact .inl ⟨t, run, bad.frame.2⟩
  · exact .inr (.inl ⟨t, u, _, c, run, post.loaded, post.saved, rfl, post.fuel, post.call⟩)
  · exact .inr (.inr ⟨Interner.beta s, Interner.key s, run, ⟨loaded.mem, loaded.heap, loaded.slots⟩,
      ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩, cost, ⟨rfl, rfl, rfl, rfl⟩, go⟩)

end FormLang.Stage2.TermGuest
