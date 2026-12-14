import FormLang.Sys.X86Pte
import FormLang.Sys.Tso

/-!
# G18: live source PTE during fork

Precondition: one live, aligned 8-byte WB slot, no overlapping accesses or
reuse. Project to a total order of whole-word reads, hardware locked ORs
of A and/or D, and strong locked compare-exchanges running `cow_mark`.
Other CPUs may mark with any snapshot, but may not otherwise replace or
clear this slot. In particular this is not a claim across a frame change.
Unrelated actions stutter. No fairness, TLB, refcount, or compiler claim.
-/
namespace FormLang.Experiments.PteCas
open FormLang FormLang.Sys

abbrev Word := BitVec 64

def W : Word := 1 <<< 1
def COW : Word := 1 <<< 11
def COW_W : Word := 1 <<< 52
def GEN_MASK : Word := 0x3f <<< 53
def GEN_ONE : Word := 1 <<< 53
def COW_SOFT : Word := COW ||| COW_W ||| GEN_MASK

/-- `hal/src/fork_plan.rs::cow_mark_entry`, including 6-bit generation wrap. -/
def cowMarkEntry (e : Word) : Word :=
  let w := if e &&& (W ||| COW_W) != 0 then COW_W else 0
  let generation := ((e &&& GEN_MASK) + GEN_ONE) &&& GEN_MASK
  (e &&& ~~~(W ||| COW_SOFT)) ||| COW ||| w ||| generation

def ad (e : Word) : Word := e &&& 0x60

theorem cowMarkEntry_ad (e : Word) : ad (cowMarkEntry e) = ad e := by
  unfold ad cowMarkEntry
  simp only [BitVec.and_or_distrib_right, BitVec.and_assoc]
  split <;> simp [W, COW_SOFT, COW, COW_W, GEN_MASK]

/-- Post-slot of `paging.rs::cow_mark`. The returned old word from cmpxchg
is the new expectation on failure (`populate_slot`'s `Err(now)` branch). -/
def cas (live expect : Word) : Word :=
  if live = expect then cowMarkEntry expect else live

theorem cas_ad (live expect : Word) : ad (cas live expect) = ad live := by
  unfold cas
  split
  · subst_vars; exact cowMarkEntry_ad _
  · rfl

/-- Exact locked instruction correspondence on arbitrary surrounding memory.
The issuing store buffer must be empty, as required by `Tso.exec1`. -/
theorem tso_cmpxchg (m r : Nat → Nat) (rd ra re rn : Nat) (live expect : Word)
    (hm : m (r ra) = live.toNat) (he : r re = expect.toNat)
    (hn : r rn = (cowMarkEntry expect).toNat) :
    Tso.exec1 (.cmpxchg rd ra re rn) r [] m =
      some (Isa.upd r rd live.toNat, [], Isa.upd m (r ra) (cas live expect).toNat) := by
  simp only [Tso.exec1, hm, he, hn, BitVec.toNat_inj, cas]
  split
  · rfl
  · have h : Isa.upd m (r ra) live.toNat = m := by
      rw [← hm]; funext a; unfold Isa.upd; split <;> subst_vars <;> rfl
    rw [h]

structure State where
  live : Word
  expect : Word

inductive Event where
  | hardware (bits : Word)
  | reread
  | attempt
  | competitor (snapshot : Word)

/-- A successful attempt ends a call. Further events are allowed, even a
new attempt with a stale snapshot, so this also covers every finite prefix. -/
def step (s : State) : Event → State
  | .hardware bits => { s with live := s.live ||| ad bits }
  | .reread => { s with expect := s.live }
  | .attempt => ⟨cas s.live s.expect, s.live⟩
  | .competitor e => { s with live := cas s.live e }

def raised : Event → Word
  | .hardware bits => ad bits
  | _ => 0

theorem step_ad (s : State) (ev : Event) :
    ad (step s ev).live = ad s.live ||| raised ev := by
  cases ev <;> simp [step, raised, cas_ad]
  simp [ad, BitVec.and_or_distrib_right, BitVec.and_assoc]

/-- Exact union, not just a lower bound. No bound on retries or re-reads. -/
theorem retries_ad (s : State) (events : List Event) :
    ad (events.foldl step s).live =
      ad s.live ||| events.foldr (fun ev acc => raised ev ||| acc) 0 := by
  induction events generalizing s with
  | nil => simp
  | cons ev es ih => rw [List.foldl_cons, ih, step_ad, BitVec.or_assoc, List.foldr_cons]

/-- When the final comparison succeeds, the exact word installed and
returned to the caller includes all A/D updates through that comparison. -/
theorem success_ad (s : State) (events : List Event)
    (h : (events.foldl step s).live = (events.foldl step s).expect) :
    let t := events.foldl step s
    (step t .attempt).live = cowMarkEntry t.expect ∧
      ad (cowMarkEntry t.expect) = ad s.live ||| events.foldr (fun ev acc => raised ev ||| acc) 0 := by
  exact ⟨ite_eq_left h, by rw [cowMarkEntry_ad, ← h, retries_ad]⟩

/-- The same invariant in the walker's bit predicates. -/
theorem retries_x86 (s : State) (events : List Event) :
    let final := (events.foldl step s).live.toNat
    let hw := (events.foldr (fun ev acc => raised ev ||| acc) (0 : Word)).toNat
    X86.aBit final = (X86.aBit s.live.toNat || X86.aBit hw) ∧
    X86.dBit final = (X86.dBit s.live.toNat || X86.dBit hw) := by
  have bit (i : Nat) (hi : Nat.testBit 0x60 i = true) :
      (events.foldl step s).live.toNat.testBit i =
        (s.live.toNat.testBit i || (events.foldr (fun ev acc => raised ev ||| acc) (0 : Word)).toNat.testBit i) := by
    have h := congrArg (fun w : Word => w.toNat.testBit i) (retries_ad s events)
    simp only [ad, BitVec.toNat_and, BitVec.toNat_or, Nat.testBit_and, Nat.testBit_or] at h
    change Nat.testBit (0x60 : Word).toNat i = true at hi
    simp only [hi, Bool.and_true] at h
    exact h
  have ha := bit 5 (by decide)
  have hd := bit 6 (by decide)
  simp only [Nat.testBit_eq_decide_div_mod_eq] at ha hd
  exact ⟨ha, hd⟩

/-- A writable user leaf was read as 0x7007. Hardware sets A then D before
software stores its stale mark. Even `pteSet` with INVLPG loses both bits. -/
theorem stale_store_loses_ad :
    let s := X86Pte.sTbl
    let a := 0x4005
    let stale := cowMarkEntry 0x7007
    let after := post X86.Machine (X86Pte.pteSet a (5 * 4096) stale.toNat) s
    s.mem a = X86.setD (X86.setA 0x7007) ∧
    X86.aBit (s.mem a) = true ∧ X86.dBit (s.mem a) = true ∧
    X86.aBit (after.mem a) = false ∧ X86.dBit (after.mem a) = false := by
  dsimp only
  rw [X86Pte.pteSet_post _ _ _ _ (by decide)]
  decide

end FormLang.Experiments.PteCas
