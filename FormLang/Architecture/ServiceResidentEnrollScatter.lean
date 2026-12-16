import FormLang.Architecture.ServiceResidentBootBank
import FormLang.Architecture.ServiceResidentNonceWord
import FormLang.Architecture.ServiceResidentTrafficPoll

/-! Packed account writes in the fixed 64-bit resident projection only. -/
namespace FormLang.Architecture.ServiceResidentWitnessElf.Enroll
open Backend.X64 Sys.KResident
open ServicePilotWirePoll (Status)
open ServiceResidentPacked

def scatter (x : XSt) : Store → XSt
  | [] => x
  | (i,b)::ps => scatter (write x (0x11b800+16*i) (putAccount b)) ps

-- Keep symbolic rows packed during definitional equality checks.
attribute [local irreducible] putAccount write

private theorem untouched (x : XSt) (ps : Store) (a : Nat)
    (away : ∀ p ∈ ps, a < 0x11b800+16*p.1 ∨ 0x11b810+16*p.1 ≤ a) :
    (scatter x ps).m.mem a = x.m.mem a := by
  induction ps generalizing x with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨i,b⟩ := p
    refine (ih (write x (0x11b800+16*i) (putAccount b))
      (fun p hp => away p (List.mem_cons_of_mem _ hp))).trans ?_
    apply write_frame
    intro q lo hi
    have h := away (i,b) (by simp)
    simp only [putAccount, List.length_append, putLE_length] at hi
    unfold cell
    omega

theorem scatter_frame (x : XSt) {ps : Store} (bound : ∀ p ∈ ps, p.1 < 16) (a : Nat)
    (away : a < 0x11b800 ∨ 0x11b900 ≤ a) : (scatter x ps).m.mem a = x.m.mem a := by
  apply untouched
  intro p hp
  have := bound p hp
  omega

theorem scatter_regs (x : XSt) (ps : Store) : (scatter x ps).r = x.r := by
  induction ps generalizing x with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨i,b⟩ := p
    refine (ih (write x (0x11b800+16*i) (putAccount b))).trans ?_
    exact funext (write_regs _ _ _)

private theorem exactWord (x : XSt) (p n : Nat) (aligned : p % 8 = 0)
    (zero : x.m.mem p = 0) (fit : n < 2^64) :
    (write x p (putLE 8 n)).m.mem p = n := by
  have small : (write x p (putLE 8 n)).m.mem p < 2^64 :=
    write_word _ _ _ _ (by rw [zero]; decide)
  exact (Nat.mod_eq_of_lt small).symm.trans
    ((Nonce.aligned_word x p n aligned).trans (Nat.mod_eq_of_lt fit))

private theorem row (x : XSt) (p : Nat) (b : Sys.KService.Account) (fit : fits b)
    (aligned : p % 8 = 0) (e : x.m.mem p = 0) (f : x.m.mem (p+8) = 0) :
    let y := write x p (putAccount b)
    Sys.KService.Account.mk (y.m.mem p) (y.m.mem (p+8)) = b := by
  simp only [putAccount, write_append, putLE_length]
  have keep (z : XSt) : (write z (p+8) (putLE 8 b.fuel)).m.mem p = z.m.mem p := by
    apply write_frame
    intro q lo hi
    unfold cell
    omega
  have free : (write x p (putLE 8 b.epoch)).m.mem (p+8) = 0 := by
    rewrite [write_frame, f]
    · rfl
    intro q lo hi
    rw [putLE_length] at hi
    unfold cell
    omega
  rw [keep, exactWord _ _ _ aligned e fit.1, exactWord _ _ _ (by omega) free fit.2]

private theorem balance (x : XSt) (ps : Store) (i : Nat)
    (unique : (ps.map Prod.fst).Nodup) (fit : ∀ p ∈ ps, fits p.2)
    (e : x.m.mem (0x11b800+16*i) = 0) (f : x.m.mem (0x11b808+16*i) = 0) :
    Sys.KService.Account.mk ((scatter x ps).m.mem (0x11b800+16*i))
      ((scatter x ps).m.mem (0x11b808+16*i)) = bank ps i := by
  induction ps generalizing x with
  | nil => exact (congr (congrArg Sys.KService.Account.mk e) f).trans rfl
  | cons p ps ih =>
    obtain ⟨j,b⟩ := p
    simp only [List.map_cons, List.nodup_cons] at unique
    by_cases eq : i = j
    · subst j
      have other (p) (hp : p ∈ ps) : i ≠ p.1 := fun h =>
        unique.1 (List.mem_map.mpr ⟨p,hp,h.symm⟩)
      let y := write x (0x11b800+16*i) (putAccount b)
      have he := untouched y ps (0x11b800+16*i) (fun p hp => by have := other p hp; omega)
      have hf := untouched y ps (0x11b808+16*i) (fun p hp => by have := other p hp; omega)
      refine (congr (congrArg Sys.KService.Account.mk he) hf).trans ?_
      simp only [bank,List.lookup_cons,beq_self_eq_true, Option.getD_some]
      rw [show 0x11b808+16*i = 0x11b800+16*i+8 by omega] at f ⊢
      exact row _ _ _ (fit (i,b) (by simp)) (by omega) e f
    · rewrite [bank,List.lookup_cons,beq_eq_false_iff_ne.mpr eq]
      apply ih (write x (0x11b800+16*j) (putAccount b)) unique.2 (fun p hp => fit p (List.mem_cons_of_mem _ hp))
      · exact (untouched x [(j,b)] (0x11b800+16*i) (by simp; omega)).trans e
      · exact (untouched x [(j,b)] (0x11b808+16*i) (by simp; omega)).trans f

theorem scatter_bank {h : Header} (valid : h.Valid) (x : XSt)
    (empty : ∀ a, 0x11b800 ≤ a → a < 0x11b900 → x.m.mem a = 0) :
    Admission.Holds (bank h.accounts) (scatter x h.accounts) := by
  intro i hi
  have unique : (h.accounts.map Prod.fst).Nodup := by
    rw [valid.ids, owners]
    exact List.nodup_range.filter _
  exact balance x _ i unique valid.balances (empty _ (by omega) (by omega))
    (empty _ (by omega) (by omega))

#print axioms scatter_frame
#print axioms scatter_regs
#print axioms scatter_bank
end FormLang.Architecture.ServiceResidentWitnessElf.Enroll
