import FormLang.X86StlbLink

/-!
# Flushing only on cross-tenant switches leaks (item 11)

Design `DX`: per-core STLB (any policy) plus the last tenant run on each core. Entering
`u` flushes the core only if another tenant ran there since `u` (cross-tenant switch);
the price is padded to the constant `swFlush` either way, so the switch itself is
silent.

`xflush_leaks` (tree PLRU, one core, one set): the padding does not help. Whether `u`'s
STLB survived reveals whether someone else used the core, through `u`'s next hit or miss:
`u`'s view of a trace differs from its view of the purged trace. Hence NI with sharing
needs the unconditional flush of `X86StlbLink.hstepFl` (or dedicated cores,
`x86s_end_to_end`): a refinement and cost-completeness statement for shared cores with
cross-tenant-only flushing is false, not just unproved.
-/

namespace FormLang.X86.XFlush
open FormLang FormLang.Tenancy FormLang.X86 FormLang.X86.Stlb FormLang.X86.Plru
open FormLang.X86.CoreSched (SOp swFlush)

variable {Tn : Type} [DecidableEq Tn] (p : Pol (Tn × Nat))

def xstep (NS : Nat) (pin : Tn → Nat) : SOp Tn → CS p × (Nat → Option Tn) →
    (CS p × (Nat → Option Tn)) × Nat × Cost Res
  | .enter u, (s, l) =>
    ((if l (pin u) = some u then s else cupd s (pin u) (fun _ => p.empty),
      fun c => if c = pin u then some u else l c), 0, swFlush)
  | .acc u v, (s, l) => (((cstep p NS false pin (.acc u v) s).1, l), (cstep p NS false pin (.acc u v) s).2)

abbrev DX (NS : Nat) (pin : Tn → Nat) : Design Res Tn where
  Op := SOp Tn
  St := CS p × (Nat → Option Tn)
  owner o := o.who
  step := xstep p NS pin

/-- **Cross-tenant-only flushing leaks**, even with the switch price padded. -/
theorem xflush_leaks :
    let t : List (SOp Bool) := [.enter true, .acc true 0, .enter false, .acc false 1,
      .enter true, .acc true 0]
    (view true ((DX (plru4 _) 1 (fun _ => 0)).run t (fun _ _ => (plru4 _).empty, fun _ => none))).map Prod.fst ≠
      (view true ((DX (plru4 _) 1 (fun _ => 0)).run ((DX (plru4 _) 1 (fun _ => 0)).purge true t)
        (fun _ _ => (plru4 _).empty, fun _ => none))).map Prod.fst := by
  decide

end FormLang.X86.XFlush
