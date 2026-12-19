import FormLang.Machine.Spine

/-! The rank is derived from the bytes of suspended callers, not the
number of transitions or a second stack updated by the proof. A table walk
spends the saved next level. A loader cannot itself need an interpreter.
A readiness probe reached through a watch cannot open another epoll scan.
The assumptions below concern *live* argument and local words: they are not
inferred from untrusted procedure names or from successful disassembly. -/
namespace FormLang.Machine.DepthData
open Proc Spine DepthGraph

/-- Follow only the recorded return addresses, starting at the head of
    the actual continuation chain. There is no fuel or depth limit. -/
inductive Follows (k : Kernel.Image) (m : RAM) (head : Word) (ret : Nat) : Word → Nat → Prop
  | first : Follows k m head ret head ret
  | next {bp : Word} {s : Site} {q vs} : Follows k m head ret bp s.fall →
      s ∈ k.sites → s.stmt = .call q vs →
      Follows k m head ret (prev m bp) (cont m bp)

def marked (k : Kernel.Image) (a : Kind) (ret : Nat) : Bool :=
  k.sites.any fun s => decide (s.fall = ret ∧ kind s.owner = a) && (s.stmt matches .call ..)

/-- BP-relative Form slots. Slot 2 is level, loader, or the tested kind;
    slot 12 is nextLevel in spWalk. -/
def word (m : RAM) (bp : Word) (i : Nat) : Nat :=
  (readLE m ((Frame.mk m bp 0).slot i) 8).toNat

def Values (k : Kernel.Image) (m : RAM) (bp : Word) (a b : Kind) : Prop :=
  (a = .walk → b = .walk → word m bp 2 ≤ 4 ∧ word m bp 12 + 1 = word m bp 2 ∧
    (marked k .walk (cont m bp) = true → word m bp 2 = word m (prev m bp) 12)) ∧
  (a = .elf → b = .elf → word m bp 2 = 0 ∧
    (marked k .elf (cont m bp) = true → word m bp 2 = 1)) ∧
  (a = .event → b = .scan → word m bp 2 = 8 ∧
    (marked k .scan (cont m (prev m bp)) = true → word m bp 2 ≠ 8))

def Records (k : Kernel.Image) (m : RAM) (head : Word) (ret : Nat) :=
  ∀ (s : Site) q vs bp, Follows k m head ret bp s.fall → s ∈ k.sites →
    s.stmt = .call q vs → Values k m bp (kind s.owner) (classify k q)

def credit (k : Kernel.Image) (m : RAM) (bp : Word) (ret : Nat) : Kind → Nat
  | .outer => 4
  | .leaf => 0
  | .walk => if marked k .walk ret then min 4 (word m bp 12) else 4
  | .elf => if marked k .elf ret then 0 else 1
  | .scan => 1
  | .fd => if marked k .scan ret then 0 else 1
  | .event => if marked k .scan (cont m bp) then 0 else 1

variable {k : Kernel.Image} {m : RAM} {bp : Word} {pc : Nat}
  {s : Site} {q : Nat} {vs : List Val} {a b : Kind}

theorem credit_le (k m bp ret a) : credit k m bp ret a ≤ 4 := by
  cases a <;> simp only [credit] <;> (try split) <;> omega

private theorem tail {head ret} (p : Follows k m head ret bp pc) {x r}
    (h : Follows k m bp pc x r) : Follows k m head ret x r := by
  induction h with
  | first => exact p
  | next _ ms st ih => exact .next ih ms st

theorem previous (facts : Records k m bp s.fall) (hs : s ∈ k.sites) (st : s.stmt = .call q vs) :
    Records k m (prev m bp) (cont m bp) := by
  intro t u args b h
  exact facts t u args b (tail (.next .first hs st) h)

private theorem spend (edge : Edge a b) (h : Values k m bp a b) {ret}
    (mark : marked k a ret = true) :
    credit k m bp ret b + (if charge a b then 1 else 0) ≤
      credit k m (prev m bp) (cont m bp) a := by
  rcases edge with rfl | rfl | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · have : charge .outer b = false := by cases b <;> rfl
    rw [this,ite_eq_right (by decide),Nat.add_zero]
    exact credit_le _ _ _ _ _
  · have : charge a .leaf = false := by cases a <;> rfl
    rw [this,ite_eq_right (by decide)]
    exact Nat.zero_le _
  · obtain ⟨limit,next,prior⟩ := h.1 rfl rfl
    change credit k m bp ret .walk + 1 ≤ credit k m (prev m bp) (cont m bp) .walk
    simp only [credit,mark,ite_true]
    split
    · rename_i hm
      have eq := prior hm
      omega
    · omega
  · obtain ⟨test,loader⟩ := h.2.1 rfl rfl
    have no : marked k .elf (cont m bp) ≠ true := fun c => by have := loader c; omega
    change credit k m bp ret .elf + 1 ≤ credit k m (prev m bp) (cont m bp) .elf
    simp [credit,mark,no]
  · change credit k m bp ret .fd + 1 ≤ 1
    simp [credit,mark]
  · exact Nat.le_refl _
  · obtain ⟨test,watch⟩ := h.2.2 rfl rfl
    have no : marked k .scan (cont m (prev m bp)) ≠ true := fun c => watch c test
    change 1 ≤ credit k m (prev m bp) (cont m bp) .event
    rw [credit,ite_eq_right no]; exact Nat.le_refl _

theorem charge_le (ok : DepthGraph.accept k = true) (facts : Records k m bp s.fall)
    (hs : s ∈ k.sites) (st : s.stmt = .call q vs) (own : Owner k s.owner pc) :
    credit k m bp s.fall (classify k q) + (if StackRank.cut k s q then 1 else 0) ≤
      credit k m (prev m bp) (cont m bp) (classify k pc) := by
  obtain ⟨d,hd,od,rfl,arity,n,ent⟩ := own
  obtain ⟨edge,cut⟩ := sound ok hs st hd od ent
  rw [cut,names ok hd ent,od]
  rw [names ok hd ent,od] at edge
  apply spend edge (facts s q vs bp .first hs st)
  apply List.any_eq_true.mpr
  exact ⟨s,hs,by simp [st]⟩

end FormLang.Machine.DepthData
