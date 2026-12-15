import FormLang.Architecture.ServicePilotInvokeStack

/-! Same-state translations on the pilot's private pages. Only the TLB must
be empty. Sound cached walk prefixes may already be present. -/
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

private theorem translate (h : Ready pilot .a s) (empty : s.tlb = fun _ _ => none)
    (key : s.pkru = 0) (low : ¬ KBASE ≤ v) (wr : Bool) {L : Leaf}
    (walk : (walkL v 3 (Sys.KBootPages.root .a * 4096) true true false s.mem).1 = some L)
    (user : L.u = true) (write : L.w = true) :
    (xlate s v wr).1 = some (L.frame + v % 4096) := by
  have path : (walkFrom s v).1 = some L := by
    rw [ServicePilotResetHits.walkFrom_leaf h.psc, h.live.activeRoot]; exact walk
  have allow : allowed s wr L.w L.u L.pk = true := by
    simp [allowed, user, write, h.user, key]
  simp only [xlate, low, ite_false, hitOk, look, empty, Bool.false_eq_true,
    xmiss, path, allow, ite_true]

theorem data (h : Ready pilot .a s) (empty : s.tlb = fun _ _ => none) (key : s.pkru = 0)
    (lo : 0x201000 ≤ v) (hi : v < 0x202000) (wr : Bool) :
    (xlate s v wr).1 = some (0x107000 + (v - 0x201000)) := by
  have page : v / 2^12 = 0x201000 / 2^12 := by omega
  rw [← show v % 4096 = v - 0x201000 by omega]
  apply translate h empty key (by unfold KBASE; omega) wr (L := dataLeaf .a) _ rfl rfl
  rw [sameWalk page]
  exact data_walk (ServicePilotDenied.cert_check h.live.certified) .a 3 (by decide) _ h.live.tables

theorem stack (h : Ready pilot .a s) (empty : s.tlb = fun _ _ => none) (key : s.pkru = 0)
    (lo : 0x204000 ≤ v) (hi : v < 0x205000) (wr : Bool) :
    (xlate s v wr).1 = some (0x108000 + (v - 0x204000)) := by
  have page : v / 2^12 = 0x204000 / 2^12 := by omega
  obtain ⟨L, walk, frame, user, write, _⟩ := ServicePilotTrapLink.walk_stack
    (ServicePilotDenied.cert_check h.live.certified) h.live.tables .a 0x204000
    (by decide) (by decide) (by decide) (by decide)
  rw [translate h empty key (by unfold KBASE; omega) wr (by rw [sameWalk page]; exact walk)
    user write, frame, show v % 4096 = v - 0x204000 by omega]
  rfl

end FormLang.Architecture.ServicePilotTickPages
