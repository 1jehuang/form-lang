import FormLang.Sys.KReady

/-! Cyclic visit and delivery order for a fixed snapshot of ready flags. -/
namespace FormLang.Sys.KReady.Progress

/-- The first `budget` successors of `start`, including wrap. -/
def route (N start budget : Nat) : List Nat :=
  (List.range budget).map (candidate N start)

/-- Visit each record once, starting immediately after the current one. -/
def order (N start : Nat) (flags : Nat → Nat) : List Nat :=
  (route N start N).filter fun j => flags j != 0

/-- One readiness bit per owner, starting with owner 0 in the low bit. -/
def maskFlag (mask j : Nat) : Nat := (mask >>> j) &&& 1

/-- Expected selected owners for a single 16-owner batch. -/
def maskOrder (start mask : Nat) : List Nat := order 16 start (maskFlag mask)

end FormLang.Sys.KReady.Progress
