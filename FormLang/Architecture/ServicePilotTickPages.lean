import FormLang.Architecture.ServicePilotInvokeStack

import FormLang.Architecture.ServicePilotTextFetch

/-! Same-state translations with private data and stack entries cached. -/
namespace FormLang.Architecture.ServicePilotTickPages
open X86
open BootCacheWalk (Ready)
open ServicePilotWitnessElf (pilot)
open BootResumeMemory (dataLeaf data_walk)

variable {s : MSt} {v : Nat}

/-- Even a large leaf incorporates only the page number into its frame. -/
private theorem sameWalk {a : Nat} (page : v / 2^12 = a / 2^12) (l b : Nat)
    (w u x : Bool) (m : Nat → Nat) :
    walkL v l b w u x m = walkL a l b w u x m := by
  have index (k : Nat) : idx v k = idx a k := by
    simp only [idx, Nat.pow_add, ← Nat.div_div_eq_div_mul, page]
  induction l generalizing b w u x m with
  | zero =>
    rw [walkL, walkL, index]
  | succ l ih =>
    have offset (k : Nat) : v % 2^(12+k) / 4096 = a % 2^(12+k) / 4096 := by
      rw [Nat.pow_add, Nat.mod_mul_right_div_self, Nat.mod_mul_right_div_self, page]
    rw [walkL, walkL, index]
    simp only [offset, ih]

private def Mapping (page frame : Nat) : Prop :=
  (page = 0x201 ∧ frame = 0x107000) ∨ (page = 0x204 ∧ frame = 0x108000)

/-- All tags, including the global fallback, contain only writable user mappings. -/
def Valid (tlb : Nat → Nat → Option Nat) : Prop :=
  ∀ q page e, tlb q page = some e →
    Mapping page (fr e) ∧ wBit e = true ∧ uBit e = true

theorem cold : Valid (fun _ _ => none) := by simp [Valid]

private theorem lookup {t : Nat → Nat → Option Nat} (ok : Valid t) {q page e : Nat}
    (hit : look t q page = some e) :
    Mapping page (fr e) ∧ wBit e = true ∧ uBit e = true := by
  unfold look at hit
  split at hit
  · next h => exact ok q page e (h.trans hit)
  · exact ok GTAG page e hit

theorem text {x : Backend.X64.XSt} (h : Ready pilot .a x.m) (ok : Valid x.m.tlb) :
    ServicePilotTextFetch.Text x := by
  intro va lo hi
  apply ServicePilotTextFetch.on_miss h lo hi
  cases hit : look x.m.tlb (pcid x.m) (vpn va) with
  | none => rfl
  | some e =>
    have m := (lookup ok hit).1
    unfold Mapping vpn at m
    omega

private theorem permissions (L : Leaf) (dirty : Bool) (aligned : L.frame % 4096 = 0)
    (user : L.u = true) (write : L.w = true) :
    wBit (enc L dirty) = true ∧ uBit (enc L dirty) = true := by
  have bits : enc L dirty % 8 = 6 := by
    simp only [enc, write, user, ite_true]
    split <;> split <;> omega
  simp only [wBit, uBit, decide_eq_true_eq]
  constructor <;> omega

private theorem translate (h : Ready pilot .a s) (ok : Valid s.tlb)
    (key : s.pkru = 0) (low : ¬ KBASE ≤ v) (wr : Bool) {L : Leaf}
    (walk : (walkL v 3 (Sys.KBootPages.root .a * 4096) true true false s.mem).1 = some L)
    (user : L.u = true) (write : L.w = true) (m : Mapping (vpn v) L.frame) :
    (xlate s v wr).1 = some (L.frame + v % 4096) ∧ Valid (xlate s v wr).2.1 := by
  have path : (walkFrom s v).1 = some L := by
    rw [ServicePilotResetHits.walkFrom_leaf h.psc, h.live.activeRoot]; exact walk
  have allow : allowed s wr L.w L.u L.pk = true := by
    simp [allowed, user, write, h.user, key]
  simp only [xlate, low, ite_false]
  split
  · next hit =>
      cases e : look s.tlb (pcid s) (vpn v) with
      | none => simp [hitOk, e] at hit
      | some a =>
        obtain ⟨ma, w, u⟩ := lookup ok e
        have frame : fr a = L.frame := by unfold Mapping at ma m; omega
        exact ⟨by simp [allowed, w, u, h.user, key, frame], ok⟩
  · simp only [xmiss, path, allow, ite_true]
    refine ⟨trivial, ?_⟩
    intro q page e entry
    generalize (if L.g then GTAG else pcid s) = tag at entry
    dsimp only at entry
    split at entry
    · next cond =>
        rw [cond.2]
        cases Option.some.inj entry
        have aligned : L.frame % 4096 = 0 := by unfold Mapping at m; omega
        rw [Ni.fr_enc L _ aligned (by unfold Mapping at m; omega)]
        exact ⟨m, permissions L _ aligned user write⟩
    · exact ok q page e entry

theorem data_cached (h : Ready pilot .a s) (ok : Valid s.tlb) (key : s.pkru = 0)
    (lo : 0x201000 ≤ v) (hi : v < 0x202000) (wr : Bool) :
    (xlate s v wr).1 = some (0x107000 + (v - 0x201000)) ∧ Valid (xlate s v wr).2.1 := by
  have page : v / 2^12 = 0x201000 / 2^12 := by omega
  rw [← show v % 4096 = v - 0x201000 by omega]
  apply translate h ok key (by unfold KBASE; omega) wr (L := dataLeaf .a) _ rfl rfl (Or.inl ⟨page, rfl⟩)
  rw [sameWalk page]
  exact data_walk (ServicePilotDenied.cert_check h.live.certified) .a 3 (by decide) _ h.live.tables

theorem stack_cached (h : Ready pilot .a s) (ok : Valid s.tlb) (key : s.pkru = 0)
    (lo : 0x204000 ≤ v) (hi : v < 0x205000) (wr : Bool) :
    (xlate s v wr).1 = some (0x108000 + (v - 0x204000)) ∧ Valid (xlate s v wr).2.1 := by
  have page : v / 2^12 = 0x204000 / 2^12 := by omega
  obtain ⟨L, walk, frame, user, write, _⟩ := ServicePilotTrapLink.walk_stack
    (ServicePilotDenied.cert_check h.live.certified) h.live.tables .a 0x204000
    (by decide) (by decide) (by decide) (by decide)
  have result := translate h ok key (by unfold KBASE; omega) wr (L := L)
    (by rw [sameWalk page]; exact walk) user write (Or.inr ⟨page, frame⟩)
  rw [frame, show v % 4096 = v - 0x204000 by omega] at result
  exact result

theorem data (h : Ready pilot .a s) (empty : s.tlb = fun _ _ => none) (key : s.pkru = 0)
    (lo : 0x201000 ≤ v) (hi : v < 0x202000) (wr : Bool) :
    (xlate s v wr).1 = some (0x107000 + (v - 0x201000)) :=
  (data_cached h (by rw [empty]; exact cold) key lo hi wr).1

theorem stack (h : Ready pilot .a s) (empty : s.tlb = fun _ _ => none) (key : s.pkru = 0)
    (lo : 0x204000 ≤ v) (hi : v < 0x205000) (wr : Bool) :
    (xlate s v wr).1 = some (0x108000 + (v - 0x204000)) :=
  (stack_cached h (by rw [empty]; exact cold) key lo hi wr).1

end FormLang.Architecture.ServicePilotTickPages
