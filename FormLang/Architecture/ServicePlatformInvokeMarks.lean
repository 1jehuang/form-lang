import FormLang.Architecture.ServicePlatformShimLive

namespace FormLang.Architecture.ServicePlatformInvokeMarks
open BootByteWalk hiding put
open Sys.KBootPages ServicePlatformUserTextWalk ServicePlatformShimFixed
open ServicePlatformFirstWrites (put)

structure Marked (m : Bytes) : Prop where
  text : ServicePlatformUserTextWalk.post m .a = m
  data : ServicePlatformShimData.post m .a = m
  stack : postAt m .a 4 = m
  tagged : ServicePlatformShimStack.tagged m .a = m

private theorem mark_put (bit : Nat → Nat) (m : Bytes) (a v p : Nat) (lt : p < a) :
    mark bit (put m a v) p = put (mark bit m p) a v := by
  funext j
  by_cases eq : j = p
  · subst j
    simp [mark, put, Nat.not_le.mpr lt]
  · simp [mark, put, eq]

private theorem walk_put (m : Bytes) (a v i : Nat) (lo : 0x107000 ≤ a) (hi : i < 512) :
    postAt (put m a v) .a i = put (postAt m .a i) a v := by
  unfold postAt access
  dsimp only [root]
  repeat rw [mark_put _ _ _ _ _ (by omega)]

theorem Marked.put {m : Bytes} (h : Marked m) (a v : Nat) (lo : 0x107000 ≤ a) :
    Marked (ServicePlatformFirstWrites.put m a v) := by
  constructor
  · rw [← text_index, walk_put _ _ _ _ lo (by decide), text_index, h.text]
  · unfold ServicePlatformShimData.post
    rw [walk_put _ _ _ _ lo (by decide)]
    exact congrArg (fun n => ServicePlatformFirstWrites.put n a v) h.data
  · rw [walk_put _ _ _ _ lo (by decide), h.stack]
  · unfold ServicePlatformShimStack.tagged dirty
    rw [walk_put _ _ _ _ lo (by decide), mark_put _ _ _ _ _ (by simp only [root]; omega)]
    exact congrArg (fun n => ServicePlatformFirstWrites.put n a v) h.tagged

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

private theorem walk_dirty (m : Bytes) (i p : Nat) :
    postAt (dirty m p) .a i = dirty (postAt m .a i) p := by
  simp only [postAt, access_dirty]

theorem initial {m : Bytes} (fixed : ServicePlatformUserTextWalk.post m .a = m) :
    Marked (ServicePlatformShimLive.post m) := by
  unfold ServicePlatformShimLive.post ServicePlatformShimStack.post
  refine Marked.put ?_ _ _ (by decide)
  unfold ServicePlatformShimStack.tagged ServicePlatformShimLive.data ServicePlatformShimData.post
  constructor
  · rw [← text_index, walk_dirty, text_index, keep (keep fixed _)]
  · unfold ServicePlatformShimData.post
    rw [walk_dirty, commute _ _ 4 (slot .a), idem]
  · rw [walk_dirty, idem]
  · unfold ServicePlatformShimStack.tagged
    rw [walk_dirty, idem, dirty_twice]

end FormLang.Architecture.ServicePlatformInvokeMarks
