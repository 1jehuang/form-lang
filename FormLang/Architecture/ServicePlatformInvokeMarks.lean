import FormLang.Architecture.ServicePlatformShimLive

namespace FormLang.Architecture.ServicePlatformInvokeMarks
open BootByteWalk hiding put
open Sys.KBootPages ServicePlatformUserTextWalk ServicePlatformShimFixed
open ServicePlatformFirstWrites (put)

structure Marked (m : Bytes) (t : Tenant := .a) : Prop where
  text : ServicePlatformUserTextWalk.post m t = m
  data : ServicePlatformShimData.post m t = m
  stack : postAt m t 4 = m
  tagged : ServicePlatformShimStack.tagged m t = m

private theorem mark_put (bit : Nat → Nat) (m : Bytes) (a v p : Nat) (lt : p < a) :
    mark bit (put m a v) p = put (mark bit m p) a v := by
  funext j
  by_cases eq : j = p
  · subst j
    simp [mark, put, Nat.not_le.mpr lt]
  · simp [mark, put, eq]

private theorem walk_put {t : Tenant} (m : Bytes) (a v i : Nat) (lo : root t * 4096 + 16384 ≤ a) (hi : i < 512) :
    postAt (put m a v) t i = put (postAt m t i) a v := by
  unfold postAt access
  dsimp only
  repeat rw [mark_put _ _ _ _ _ (by omega)]

theorem Marked.put_at {t : Tenant} {m : Bytes} (h : Marked m t) (a v : Nat) (lo : root t * 4096 + 16384 ≤ a) :
    Marked (ServicePlatformFirstWrites.put m a v) t := by
  constructor
  · rw [← text_index, walk_put _ _ _ _ lo (by decide), text_index, h.text]
  · unfold ServicePlatformShimData.post
    rw [walk_put _ _ _ _ lo (by cases t <;> decide)]
    exact congrArg (fun n => ServicePlatformFirstWrites.put n a v) h.data
  · rw [walk_put _ _ _ _ lo (by decide), h.stack]
  · unfold ServicePlatformShimStack.tagged dirty
    rw [walk_put _ _ _ _ lo (by decide), mark_put _ _ _ _ _ (by omega)]
    exact congrArg (fun n => ServicePlatformFirstWrites.put n a v) h.tagged

theorem Marked.put {m : Bytes} (h : Marked m) (a v : Nat) (lo : 0x107000 ≤ a) :
    Marked (ServicePlatformFirstWrites.put m a v) := by
  exact h.put_at a v lo

private theorem access_dirty (m : Bytes) (p q : Nat) :
    access (dirty m q) p = dirty (access m p) q := by
  funext j
  by_cases hp : j = p <;> by_cases hq : j = q
  · subst p q
    simp only [access, dirty, mark, ite_true]
    generalize m j = x
    revert x
    decide +kernel
  · subst p; simp [access, dirty, mark, hq]
  · subst q; simp [access, dirty, mark, hp]
  · simp [access, dirty, mark, hp, hq]

private theorem dirty_twice (m : Bytes) (p : Nat) : dirty (dirty m p) p = dirty m p := by
  funext j
  by_cases h : j = p
  · subst j
    simp only [dirty, mark, ite_true]
    generalize m p = x
    revert x
    decide +kernel
  · simp [dirty, mark, h]

private theorem walk_dirty {t : Tenant} (m : Bytes) (i p : Nat) :
    postAt (dirty m p) t i = dirty (postAt m t i) p := by
  simp only [postAt, access_dirty]

theorem initial_at (t : Tenant) {m : Bytes} (fixed : ServicePlatformUserTextWalk.post m t = m) :
    Marked (ServicePlatformShimLive.postAt t m) t := by
  unfold ServicePlatformShimLive.postAt ServicePlatformShimStack.post
  refine Marked.put_at ?_ _ _ (by cases t <;> decide)
  unfold ServicePlatformShimStack.tagged ServicePlatformShimLive.dataAt ServicePlatformShimData.post
  constructor
  · rw [← text_index, walk_dirty, text_index, keep (keep fixed _)]
  · unfold ServicePlatformShimData.post
    rw [walk_dirty, commute _ _ 4 (slot t), idem]
  · rw [walk_dirty, idem]
  · unfold ServicePlatformShimStack.tagged
    rw [walk_dirty, idem, dirty_twice]

theorem initial {m : Bytes} (fixed : ServicePlatformUserTextWalk.post m .a = m) :
    Marked (ServicePlatformShimLive.post m) := by
  exact initial_at .a fixed

end FormLang.Architecture.ServicePlatformInvokeMarks
