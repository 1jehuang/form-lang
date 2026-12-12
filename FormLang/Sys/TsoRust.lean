import FormLang.Sys.Tso
import FormLang.Ledger

/-!
# M4.4: Rust atomic instruction selection on x86-64

`contract` compares whole straight-line blocks, not isolated mnemonics. Its
foreign parameter is the *actual* code projected to TOp (normalize register
allocation, copies, dead results and return plumbing). The ledger demands exact
trace equality, including order and operands. Use only where this projection
is faithful, scratch registers are dead, and optimization has not eliminated,
merged or reordered events. Compiler-only barriers emit no hardware event.
A SeqCst fence projects to mfence directly or by assuming a locked OR of
zero to aligned, private, writable, nonfaulting stack scratch has only the
same visible drain effect (scratch and flags unobservable, no red-zone clash).
No claim about arbitrary Rust/LLVM transformations, Rust happens-before, data
races, instruction decoding, timing or fairness. Cost is deliberately zero.

Inherit Tso's aligned disjoint WB words, ordinary coherent memory and atomic
locked-step assumptions. Values and addresses fit the word, xadd does not
wrap. RMWs here return the old value. CAS success is inferred by comparing it
with the input expected value. Weak CAS is covered only when emitted as the
same non-spurious operation. No mixed widths, MMIO, speculation, interrupts
or device ordering. `movFence` permits interleaving between store and fence.
`sb` results are finite hardware tests, not general SC or minimal Rust orders.
See docs/M4-RUST-ATOMICS.md and scripts/check-tso-rust.py for scope and probes.
-/

namespace FormLang.Sys.Tso.Rust

-- Index by operation so invalid load/store/fence and CAS failure orders cannot occur.
inductive LoadOrder where
  | relaxed | acquire | seqCst
inductive StoreOrder where
  | relaxed | release | seqCst
inductive RmwOrder where
  | relaxed | acquire | release | acqRel | seqCst
inductive FenceOrder where
  | acquire | release | acqRel | seqCst
inductive ScStore where
  | exchange | movFence

inductive Atomic where
  | load (order : LoadOrder) (dst addr : Nat)
  | store (order : StoreOrder) (addr src scratch : Nat)
  | swap (order : RmwOrder) (dst addr src : Nat)
  | cas (success : RmwOrder) (failure : LoadOrder) (dst addr expected newVal : Nat)
  | fetchAdd (order : RmwOrder) (dst addr src : Nat)
  | fence (order : FenceOrder)

def lower (sc : ScStore) : Atomic → List TOp
  | .load _ d a => [.basic (.ld d a)]
  | .store .seqCst a s tmp => match sc with
    | .exchange => [.xchg tmp a s]
    | .movFence => [.basic (.st a s), .mfence]
  | .store _ a s _ => [.basic (.st a s)]
  | .swap _ d a s => [.xchg d a s]
  | .cas _ _ d a e n => [.cmpxchg d a e n]
  | .fetchAdd _ d a s => [.xadd d a s]
  | .fence .seqCst => [.mfence]
  | .fence _ => []

abbrev Emitter := List Atomic → List TOp

def model (sc : ScStore) : Emitter := List.flatMap (lower sc)

def emission (emit : Emitter) : Iface Unit where
  Op := List Atomic
  St := List TOp
  step block acc := (acc ++ emit block, 0)

def contract (sc : ScStore) (emit : Emitter) : Contract (emission (model sc)) (emission emit) where
  name := "rustc/x86-64 projected atomic blocks: " ++ match sc with
    | .exchange => "SC xchg"
    | .movFence => "SC mov+mfence"
  abs := id
  code := Prog.op

theorem contract_iff (sc emit) : (contract sc emit).assumption.stmt ↔ emit = model sc := by
  constructor
  · intro h
    funext block
    exact (h block []).1
  · rintro rfl block acc
    exact ⟨rfl, rfl⟩

/-- Transfer any reachable-state property without changing the TSO scheduler. -/
def reachClaim (sc : ScStore) (emit : Emitter) (threads : List (List Atomic)) (d : Cfg) : Claim where
  ledger := [(contract sc emit).assumption]
  concl := Reach (init (threads.map emit)) d ↔ Reach (init (threads.map (model sc))) d
  proof h := by
    rw [(contract_iff sc emit).mp (h _ (by simp))]

/-- Every supported RMW waits for a drained buffer, even on CAS failure. -/
theorem rmw_blocked (sc o f d a s e r w b m) :
    ∀ op ∈ [Atomic.swap o d a s, .cas o f d a e s, .fetchAdd o d a s],
      ∀ i ∈ lower sc op, exec1 i r (w :: b) m = none := by
  simp [lower, exec1]

/-- Failure returns the observed value and does not change shared memory. -/
theorem cas_failure (sc o f d a e n) (r m : Nat → Nat) (hne : m (r a) ≠ r e) :
    ∀ i ∈ lower sc (.cas o f d a e n),
      exec1 i r [] m = some (Isa.upd r d (m (r a)), [], m) := by
  simp [lower, exec1, hne]

def dekker (store : StoreOrder) (load : LoadOrder) (middle : List Atomic) : List (List Atomic) :=
  [[.store store 1 3 6] ++ middle ++ [.load load 4 2],
   [.store store 2 3 6] ++ middle ++ [.load load 4 1]]

theorem sc_store_forbidden (sc) : ∀ d,
    Reach (init ((dekker .seqCst .seqCst []).map (model sc))) d → Final d → ¬ bothZero d := by
  cases sc
  · exact sb_xchg_forbidden
  · exact sb_mfence_forbidden

theorem sc_fence_forbidden (sc) : ∀ d,
    Reach (init ((dekker .release .acquire [.fence .seqCst]).map (model sc))) d →
    Final d → ¬ bothZero d := sb_mfence_forbidden

/-- Negative control: AcqRel fence is not a hardware store-load barrier. -/
theorem acqRel_observed (sc) : ∃ d,
    Reach (init ((dekker .release .acquire [.fence .acqRel]).map (model sc))) d ∧
    Final d ∧ bothZero d := sb_relaxed_observed

/-- Mutant compiler silently weakens SC stores. Even SC loads cannot save it. -/
def weakStore : Emitter := fun block => block.flatMap fun op => match op with
  | .store .seqCst a s _ => [.basic (.st a s)]
  | other => lower .exchange other

theorem weakStore_rejected (sc) : ¬ (contract sc weakStore).assumption.stmt := by
  intro h
  have bad := sc_store_forbidden sc
  rw [← (contract_iff sc weakStore).mp h] at bad
  obtain ⟨d, hr, hf, hz⟩ := sb_relaxed_observed
  exact bad d hr hf hz

end FormLang.Sys.Tso.Rust
