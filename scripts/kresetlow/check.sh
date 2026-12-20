#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../.."
mut=FormLang/ZzKResetLowMut.form
trap 'rm -f -- "$mut"' EXIT
# Form replacement for the legacy lake build of X64RetirePair plus check.lean.
# Form has no axioms, so Lean's axiom audit is the closure check itself.
# Lean name -> Form declaration (file):
#   native_lowers          native_lowers (X64Scrub)
#   reset_encoded          resetBytes literal = encoder image (X64ResetBytes)
#   reset_decoded/reset_branches/linked_decode  same names (X64ResetBytes)
#   wrapped / survivor     reset_wrapped (X64ResetWrap), survivor (X64ResetSurv)
#   walk                   rl_walk (X64ResetWalk)
#   tables_preserved       tables_preserved (X64ResetActive)
#   Active.after/.call     active_after, active_call (X64ResetAfter)
#   execute                reset_execute_src (X64ResetExecSrc, incl. source)
#   completed/both_cleared rp_completed, rp_both_cleared (X64RetireDone;
#                          Prepared read as RActive + regs)
#   quota_reset            quota_reset (X64RetireQuota, any top/start/count)
#   quota_handoff          quota_handoff (X64RetireHandoff)
#   linked                 rl_linked (ArchResetLinked; loaded <-> Tables is
#                          rl_loaded in ArchResetLoaded)
#   paired                 rl_linked (text) + rp_paired (X64ResetPaired, from
#                          KBootPages accept, implied by pg_accept via rl_acc)
#   check.lean dirty state rd_prep / rd_dirty (X64ResetDirty: a concrete loaded
#                          state with arbitrary dirty regs/memory satisfies
#                          RPrep, so rp_both_cleared applies to it)
# NON-PORT: check.lean's step-by-step replay of that state. rp_both_cleared
# proves the outcome for every RPrep state. A Form --eval replay ran over 15 min.
for f in X64Scrub X64ResetBytes X64ResetWrap X64ResetSurv X64ResetWalk X64ResetActive X64ResetAfter X64ResetExec X64ResetExecSrc X64RetireDone X64RetireQuota X64RetireHandoff ArchResetLoaded ArchResetLinked X64ResetPaired X64ResetDirty; do
  ./form --check "FormLang/$f.form" >/dev/null
done
# DATA mutant: the second call must clear every tenant's bytes to 0, not 1.
src=FormLang/X64RetireDone.form
orig='    (And (forall (i : Nat), privateByte (peer j) i -> Eq Nat (rbyte y i) (rbyte x i)) (forall (t : Tenant) (i : Nat), privateByte t i -> Eq Nat (rbyte w i) zero))'
test "$(grep -cxF "$orig" "$src")" = 1
sed 's/^    (And (forall (i : Nat), privateByte (peer j) i -> Eq Nat (rbyte y i) (rbyte x i)) (forall (t : Tenant) (i : Nat), privateByte t i -> Eq Nat (rbyte w i) zero))$/    (And (forall (i : Nat), privateByte (peer j) i -> Eq Nat (rbyte y i) (rbyte x i)) (forall (t : Tenant) (i : Nat), privateByte t i -> Eq Nat (rbyte w i) one))/' "$src" >"$mut"
if cmp -s "$src" "$mut"; then echo "kresetlow mutant did not apply" >&2; exit 1; fi
if mout=$(./form --check "$mut" 2>&1); then echo "kresetlow mutant was accepted" >&2; exit 1; fi
grep -q "declaration rp_both_cleared failed" <<<"$mout" || { echo "kresetlow mutant rejected elsewhere: $mout" >&2; exit 1; }
echo "kresetlow: Form checks passed, mutant rejected at rp_both_cleared"
