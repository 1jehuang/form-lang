import FormLang.Sys.KBootPages
import FormLang.X86

/-! Data translation at the boot tenant boundary. A certificate about table
bytes constrains neither an old TLB entry nor the starting point of a miss. -/
namespace FormLang.Architecture.BootCache
open X86 Sys.KBootPages

def NoGlobalUser (s : MSt) : Prop :=
  ∀ v e, s.tlb GTAG v = some e → uBit e = false

/-- Inspect raw slots, not just visible hits: invalidation can expose a global. -/
structure Safe (t : Tenant) (s : MSt) : Prop where
  globals : NoGlobalUser s
  localFrame : ∀ v e, s.tlb (pcid s) v = some e → uBit e = true →
    (fr e = 0x200000 ∧ wBit e = false) ∨
    fr e = (Sys.KBootPages.root t + 4)*4096 ∨ fr e = (Sys.KBootPages.root t + 5)*4096

theorem hit_no_cross {t : Tenant} {s : MSt} {va e : Nat} {wr : Bool}
    (safe : Safe t s) (user : s.cpl = 3)
    (hit : look s.tlb (pcid s) (vpn va) = some e)
    (ok : allowed s wr (wBit e) (uBit e) (pkOf e)) :
    ¬ privateByte (peer t) (fr e + va % 4096) := by
  have u : uBit e = true := by
    cases h : uBit e <;> simp [allowed, user, h] at ok ⊢
  unfold look at hit
  cases h : s.tlb (pcid s) (vpn va) with
  | none =>
    rw [h] at hit
    have g := safe.globals _ _ hit
    simp [u] at g
  | some x =>
    simp [h] at hit
    subst x
    have f := safe.localFrame _ _ h u
    have off := Nat.mod_lt va (by decide : 0 < 4096)
    cases t <;> simp [peer, privateByte, Sys.KBootPages.root] at f ⊢ <;> omega

/-- Only successful misses must refine a boot walk. Includes write re-walks
for a cached clean entry. The direct map bypasses both paths. -/
theorem xlate_no_cross {t : Tenant} {s : MSt} {va p : Nat} {wr : Bool} {b : ByteArray}
    (cert : check b) (safe : Safe t s) (user : s.cpl = 3) (low : va < KBASE)
    (miss : hitOk s va wr = false → (xmiss s va wr).1 = some p →
      Walk b (Sys.KBootPages.root t) (if wr then .write else .read) va p)
    (success : (xlate s va wr).1 = some p) : ¬ privateByte (peer t) p := by
  simp only [xlate, ite_eq_right (Nat.not_le.mpr low)] at success
  cases useHit : hitOk s va wr with
  | false =>
    simp only [useHit, Bool.false_eq_true, ite_false] at success
    exact no_cross cert t _ va p (miss useHit success)
  | true =>
    cases hit : look s.tlb (pcid s) (vpn va) with
    | none => simp [hitOk, hit] at useHit
    | some e =>
      simp [useHit, hit] at success
      rw [← success.2]
      exact hit_no_cross safe user hit success.1

private theorem shrink {t : Tenant} {s r : MSt} (safe : Safe t s)
    (same : pcid r = pcid s) (sub : ∀ q v e, r.tlb q v = some e → s.tlb q v = some e) :
    Safe t r where
  globals v e h := safe.globals v e (sub _ _ _ h)
  localFrame v e h := safe.localFrame v e (same ▸ sub _ _ _ h)

theorem invlpg {t : Tenant} {s : MSt} (safe : Safe t s) (ra : Nat) :
    Safe t (step (.invlpg ra) s).1 := by
  refine shrink safe ?_ ?_
  · rfl
  intro q v e h
  simp only [step, invPage] at h
  repeat' split at h
  all_goals first | exact h | contradiction

theorem invpcid {t : Tenant} {s : MSt} (safe : Safe t s) (ty rq ra : Nat) :
    Safe t (step (.invpcid ty rq ra) s).1 := by
  refine shrink safe ?_ ?_
  · rfl
  intro q v e h
  simp only [step] at h
  repeat' split at h
  all_goals simp [invPage, invPcid] at h
  all_goals exact h.2

theorem invpcid_all_safe (s : MSt) (t : Tenant) (rq ra : Nat) :
    Safe t (step (.invpcid 2 rq ra) s).1 := by
  constructor <;> intro v e h <;> rw [invpcid_all] at h <;> contradiction

/-- Establish safety for a new tenant without trusting any old local slot. -/
theorem flush {s : MSt} (g : NoGlobalUser s) (t : Tenant) (rs : Nat)
    (flushing : s.reg rs / 2^63 % 2 ≠ 1) : Safe t (step (.movCr3 rs) s).1 := by
  constructor
  · intro v e h
    simp only [step, ite_eq_right flushing, invPcid] at h
    split at h
    · contradiction
    · exact g v e h
  · intro v e h
    simp [step, pcid, flushing, invPcid] at h

theorem flush_walk {s : MSt} (rs va : Nat) (flushing : s.reg rs / 2^63 % 2 ≠ 1) :
    let r := (step (.movCr3 rs) s).1
    walkFrom r va = walk r.mem (X86.root r) va := by
  have cold := movCr3_psc rs s
  simp only [ite_eq_right flushing] at cold
  let r := (step (.movCr3 rs) s).1
  have clear : ∀ k key, r.psc (pcid r) k key = none := cold
  change walkFrom r va = walk r.mem (X86.root r) va
  simp [walkFrom, start, clear, walk]

/-- A global user entry left over from B's stack at the common stack VA. -/
def stale (mem : Nat → Nat) : MSt where
  reg := fun _ => 259 * 4096
  mem := mem
  cr3 := 259 * 4096
  cpl := 3
  tlb := fun q v => if q = GTAG ∧ v = 516 then some (274 * 4096 + 4) else none
  btb := fun _ => none
  specCtrl := 0

theorem stale_hit (mem : Nat → Nat) :
    (xlate (step (.movCr3 0) (stale mem)).1 0x204000 false).1 = some (274*4096) ∧
    privateByte (peer .a) (274*4096) := by
  constructor
  · simp [xlate, hitOk, look, step, stale, pcid, invPcid, vpn, KBASE, GTAG,
      allowed, uBit, pkOf, fr, nextBase]
  · unfold privateByte; decide

theorem stale_not_walk {b : ByteArray} (cert : check b) (mem : Nat → Nat) :
    let s := (step (.movCr3 0) (stale mem)).1
    (xlate s 0x204000 false).1 = some (274*4096) ∧
    ¬ Walk b (Sys.KBootPages.root .a) .read 0x204000 (274*4096) := by
  exact ⟨(stale_hit mem).1, fun w => no_cross cert .a .read _ _ w (stale_hit mem).2⟩

theorem empty_tables :
    let s := stale (fun _ => 0)
    (walkFrom s 0x204000).1 = none ∧
    (xlate s 0x204000 false).1 = some (274*4096) ∧ privateByte (peer .a) (274*4096) := by
  exact ⟨rfl, rfl, by unfold privateByte; decide⟩

end FormLang.Architecture.BootCache
