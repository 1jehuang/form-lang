import FormLang.Simd.VectorPatchMachine
import FormLang.Stage2.NativeMapping

/-!
# The eight-word transfer patches

First run the five-word guard over *unsigned 64-bit inputs*. The failure
proof does not need a working vector unit, GP, or even one available RAM
word. On success, relate the computed virtual address to every translated
byte, then prove the last instruction agrees with `Simd.step`. Insufficient
backing inside a legal span is not confused with the guard's EBREAK.
-/
namespace FormLang.Simd.VectorPatch
open Relocation Backend.Rv64 Stage2

abbrev InBounds (p : Nat) := p + 4 ≤ 0x1000 ∨ (0x1200 ≤ p ∧ p + 4 ≤ 0x1000000)

theorem guard_iff (p : Word) :
    (p < 16777213 ∧ (p < 4093 ∨ 4093 ≤ p - 515)) ↔ InBounds p.toNat := by
  -- Instantiate the RVV word theorem with total memory to isolate the
  -- arithmetic, not as a hypothesis on any machine used below.
  simpa [mapped_iff, InBounds] using
    Rvv.word_guard_iff_mapped (fun _ => some 0) p (fun _ _ => rfl)

/-- The subtraction only executes between the two bounds. In particular,
for a huge address the breakpoint observes the *original* x4. -/
def tested (s : Machine) (a : Fin 27) : Machine :=
  if s.bank a < 16777213 ∧ 4093 ≤ s.bank a then s.setX 4 (s.bank a - 515) else s

theorem tested_frame (s : Machine) (a : Fin 27) :
    (tested s a).vec = s.vec ∧ (tested s a).cfg = s.cfg ∧
    ∀ i, i ≠ 4 → (tested s a).rd i = s.rd i := by
  unfold tested
  split
  · exact ⟨rfl, rfl, fun i ne => rd_setX_ne _ _ i _ ne⟩
  · exact ⟨rfl, rfl, fun _ _ => rfl⟩

private theorem sub_515 (p : Word) : p + BitVec.ofInt 64 (-515) = p - 515 := by
  rw [BitVec.ofInt_neg, BitVec.add_neg_eq_sub]; rfl

/-- All paths through the three actual branch instructions. No transfer
or scale has yet been performed in either result. -/
theorem scan_guard (e : Env) (pc : Nat) {s : Machine} (upper : s.rd 1 = 16777213)
    (lower : s.rd 2 = 4093) (a : Fin 27) :
    scan e (guard a) (some (.next pc 0 s)) =
      if InBounds (s.bank a).toNat then some (.next (pc+5) 0 (tested s a))
      else some (.ebreak (pc+4) (tested s a)) := by
  rw [guard, scan_cons, issue, upper]
  simp only [← guard_iff, tested, Machine.bank]
  by_cases hi : 16777213 ≤ s.rd (home a)
  · simp only [hi, BitVec.not_lt.mpr hi, false_and, ite_true, ite_false]; rfl
  have ok := BitVec.not_le.mp hi
  rw [ite_eq_right hi, advance, scan_cons, issue, lower]
  by_cases lo : s.rd (home a) < 4093
  · simp only [lo, BitVec.not_le.mpr lo, ok, true_or, and_false, and_self, ite_true, ite_false]
    rfl
  rw [ite_eq_right lo, advance, scan_cons, issue, sub_515, advance, scan_cons, issue,
    rd_setX_ne _ _ _ _ (by decide), lower, rd_setX _ _ (by decide)]
  simp only [ok, lo, BitVec.not_lt.mp lo, true_and, false_or, ite_true]
  split <;> rfl

/-- SLLI/ADD in XLEN bits, not a natural-arithmetic assumption. -/
def effective (p : Word) : Word := (p <<< 3) + BitVec.ofNat 64 GP_VA

theorem effective_eq {p : Word} (ok : InBounds p.toNat) :
    (p <<< 3).toNat = p.toNat * 8 ∧ (effective p).toNat = GP_VA + p.toNat * 8 := by
  unfold InBounds at ok
  have scale : (p <<< 3).toNat = p.toNat * 8 := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
  refine ⟨scale, ?_⟩
  rw [effective, BitVec.toNat_add, scale, BitVec.toNat_ofNat]
  unfold GP_VA
  omega

/-- All bytes of every active lane are inside the data window and map
to RAM under the shipped tables. No 32-byte alignment or single-page
assumption. In particular this covers crossing into the superpage map. -/
theorem transfer_bytes {p : Word} (ok : InBounds p.toNat) :
    (effective p).toNat % 8 = 0 ∧ (effective p).toNat + 32 ≤ GP_VA + 0x8000000 ∧
    ∀ i : Lane, Ram (p.toNat + i.val) ∧ ∀ d : Fin 8,
      NativeMapping.translate ((effective p).toNat + i.val * 8 + d.val) =
        some (wordPA (p.toNat + i.val) + d.val) := by
  rw [(effective_eq ok).2]
  unfold InBounds at ok
  refine ⟨by unfold GP_VA; omega, by omega, fun i => ?_⟩
  have ram : Ram (p.toNat + i.val) := by unfold Ram; omega
  refine ⟨ram, fun d => ?_⟩
  rw [show GP_VA + p.toNat * 8 + i.val * 8 + d.val =
    GP_VA + ((p.toNat + i.val)*8 + d.val) by omega]
  exact NativeMapping.translate_byte ram d.isLt

private theorem wordIndex_effective {p : Word} (ok : InBounds p.toNat) :
    wordIndex (effective p) = some p.toNat := by
  rw [wordIndex, (effective_eq ok).2]
  unfold GP_VA InBounds at *
  rw [ite_eq_left (by omega), Nat.add_sub_cancel_left, Nat.mul_div_cancel _ (by decide)]

private theorem direct_store (m : Mem) (p : Nat) (v : Vec) (h : Mapped m p) :
    (fun q => if hq : p ≤ q ∧ q < p+4 then some (v ⟨q-p, by omega⟩) else m q) =
      writeVec m p v := by
  funext q
  split
  · let i : Lane := ⟨q-p, by omega⟩
    have atLane : p + i.val = q := by change p + (q-p) = q; omega
    simpa only [atLane] using (writeVec_lane m p v h i).symm
  · exact (writeVec_frame m p v q (by assumption)).symm

private theorem direct_load (m : Mem) (p : Nat) (h : Mapped m p) :
    (fun i : Lane => (m (p + i.val)).getD 0) = readVec m p h := by
  funext i
  rw [← readVec_lane m p h i]; rfl

def access (store : Bool) (v : Reg) (p : Nat) : Instr :=
  if store then .store p v else .load v p

theorem access_valid (store : Bool) (v : Reg) (p : Nat) (m : Mem) :
    (access store v p).Valid m ↔ Mapped m p := by cases store <;> rfl

/-- Reconcile independent unit-stride RAM effects with the source
semantics. No backing hypothesis needed: both are partial functions. -/
theorem unit64_step (store : Bool) (v : Reg) (t : State) {p : Word} (ok : InBounds p.toNat) :
    unit64 store v (effective p) t = step t (access store v p.toNat) := by
  simp only [unit64, wordIndex_effective ok, Option.bind_eq_bind, Option.bind_some]
  by_cases h : supplied t.mem p.toNat
  · have mapped : Mapped t.mem p.toNat := (mapped_iff ..).mpr ⟨ok, h⟩
    rw [ite_eq_left h]
    cases store
    · simp only [access, Bool.false_eq_true, ite_false, direct_load _ _ mapped, step_load _ _ _ mapped]
      rfl
    · simp only [access, ite_true, direct_store _ _ _ mapped, step_store _ _ _ mapped]
      rfl
  · rw [ite_eq_right h, eq_comm, step_eq_none, access_valid, mapped_iff]
    exact fun both => h both.2

def transferPlan (store : Bool) (v : Reg) (a : Fin 27) : Plan :=
  if store then .store v a else .load v a

private theorem run_transfer (e : Env) (store : Bool) (v : Reg) (a : Fin 27)
    (pc : Nat) (s : Machine) :
    run e (transferPlan store v a).patch pc s =
      scan e (transfer store v a) (some (.next pc 0 s)) := by
  rw [run_patch _ _ _ _ (by cases store <;> simp [transferPlan])]
  cases store <;> rfl

/-- On guard failure even GP, the vector configuration and availability
are irrelevant. The vector file and memory are unchanged (`tested_frame`). -/
theorem transfer_ebreak (e : Env) (pc : Nat) {s : Machine}
    (upper : s.rd 1 = 16777213) (lower : s.rd 2 = 4093) (store : Bool) (v : Reg)
    {a : Fin 27} (bad : ¬ InBounds (s.bank a).toNat) :
    run e (transferPlan store v a).patch pc s = some (.ebreak (pc+4) (tested s a)) := by
  rw [run_transfer, transfer, scan_append, scan_guard e pc upper lower, ite_eq_right bad, scan_stop]

/-- Success of the guard reaches the memory instruction with precisely
the computed address in tp, even on the path that used tp for subtraction. -/
theorem transfer_prefix (e : Env) (pc : Nat) {s : Machine} (h : Ready s)
    (store : Bool) (v : Reg) {a : Fin 27} (ok : InBounds (s.bank a).toNat) :
    scan e ((transfer store v a).take 7) (some (.next pc 0 s)) =
      some (.next (pc+7) 0 (s.setX 4 (effective (s.bank a)))) := by
  have shape : (transfer store v a).take 7 =
      guard a ++ [.rv (.slli 4 (home a) 3), .rv (.add 4 4 3)] := rfl
  have same := (tested_frame s a).2.2
  rw [shape, scan_append, scan_guard _ _ h.upper h.lower, ite_eq_left ok,
    scan_cons, issue, same _ (by unfold home; omega), advance, scan_cons, issue,
    rd_setX _ _ (by decide), rd_setX_ne _ _ _ _ (by decide), same 3 (by decide), h.gp,
    scan_nil, setX_setX]
  unfold tested
  split
  · rw [setX_setX]; rfl
  · rfl

/-- Full emitted transfer. Legal addresses execute exactly the SIMD step,
including its `none` for unavailable memory. Invalid addresses instead
execute the breakpoint before any memory instruction. -/
theorem execute_transfer (e : Env) (pc : Nat) {s : Machine} (h : Ready s)
    (store : Bool) (v : Reg) (a : Fin 27) :
    run e (transferPlan store v a).patch pc s =
      if InBounds (s.bank a).toNat then
        (step s.vec (access store v (s.bank a).toNat)).map fun t =>
          .next (pc+8) 0 { s.setX 4 (effective (s.bank a)) with vec := t }
      else some (.ebreak (pc+4) (tested s a)) := by
  split
  · rename_i ok
    have shape : transfer store v a = (transfer store v a).take 7 ++ [.unit64 store v 4] := rfl
    rw [run_transfer, shape, scan_append, transfer_prefix _ _ h _ _ ok, scan_cons, issue,
      ite_eq_left (show (s.setX 4 (effective (s.bank a))).cfg.ready from h.cfg),
      rd_setX _ _ (by decide), unit64_step _ _ _ ok, scan_nil, Option.map_eq_bind]
    rfl
  · exact transfer_ebreak e pc h.upper h.lower store v (by assumption)

theorem transfer_unavailable (e : Env) (pc : Nat) {s : Machine} (h : Ready s)
    (store : Bool) (v : Reg) {a : Fin 27} (ok : InBounds (s.bank a).toNat)
    (missing : ¬ supplied s.vec.mem (s.bank a).toNat) :
    run e (transferPlan store v a).patch pc s = none := by
  have invalid : ¬ (access store v (s.bank a).toNat).Valid s.vec.mem := by
    rw [access_valid, mapped_iff]; exact fun both => missing both.2
  rw [execute_transfer _ _ h, ite_eq_left ok, step_eq_none.mpr invalid]; rfl

end FormLang.Simd.VectorPatch
