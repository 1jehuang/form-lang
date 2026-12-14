import FormLang.Tenancy
import FormLang.X86

/-!
# End to end on x86-64: snapshot and deferred flush under the two-tier kernel

The generic two-tier kernel (`Tenancy.lean`) instantiated on the x86-64 subset
(`X86.lean`; this file is the port of `TenancyIsa.lean` off the RISC-V stand-in).
Each tenant's partition is an x86 machine state.

* Linux tier: `mprotect p` (make the workspace entry read-only), whose HAL code is
  the proven-optimal `Snapshot.code p` (with its `INVLPG`).
* Side door: tenants run any ISA program on their own partition, in particular
  the `snapshot` and a **deferred-flush** snapshot (no `INVLPG`).
* World switch price `π = cv 1 0 0 0 1 0 0 0`: one instruction, one TLB flush (the
  kernel-enforced flush protecting other tenants).

Results: `sidedoor_snapshot_o1`, `sidedoor_flush_scoped`, `mprotect_zero_cost`,
`caller_cost_e2e` (exact cost of any snapshot-VM program through the tower down to
the machine), `deferred_invisible`, and the combined `end_to_end`.
-/

namespace FormLang.Tenancy.X86
open FormLang.X86

inductive LSys | mprotect (p : Nat)

def deferred (p : Nat) : Prog Insn MSt :=
  .seq (.op (.mov 1 (KBASE + (PT + p)))) (.seq (.op (.mov 2 Snapshot.RO)) (.op (.st 1 2)))

def kp : KParams Res Machine where
  out s := s.reg 10
  LOp := LSys
  lcode | .mprotect p => Snapshot.code p
  pub _ := 0
  install v s := { s with reg := upd s.reg 10 v }
  cShare := cv 1 0 0 0 0 0 0 0
  cSnap := cv 5 1 0 1 1 0 0 0
  π := cv 1 0 0 0 1 0 0 0

variable {Tn : Type} [DecidableEq Tn]

/-- **Side-door snapshot is O(1)**: exactly the world switch plus 5 instructions,
1 line, 0 loads, 1 page-table write, 1 flush, for a workspace of any size.
Premise `q.vm.cpl ≠ 3`: the direct-map store is supervisor-only (at CPL 3 it faults,
see `Snapshot.costOf`). -/
theorem sidedoor_snapshot_o1 (u : Tn) (p : Nat) (q : Part MSt) (hc : q.vm.cpl ≠ 3) :
    (kp.kstep (.side u (Snapshot.code p)) q).2.2 = kp.π + cv 5 1 0 1 1 0 0 0 := by
  show kp.π + cost Machine (Snapshot.code p) q.vm = _
  rw [Snapshot.cost_exact]; simp [Snapshot.costOf, hc]

/-- Premise `s.cpl ≠ 3`: the direct-map store is supervisor-only. -/
theorem deferred_cost (p : Nat) (s : MSt) (hc : s.cpl ≠ 3) : cost Machine (deferred p) s = cv 3 1 0 1 0 0 0 0 := by
  simp only [cost, deferred, exec, seqC, step]
  refine Cost.ext (funext fun r => ?_)
  cases r <;> simp [cv, cd, dcMiss, upd, PT, xlate, KBASE, hc]

/-- **Deferred flush is scoped to the caller.** The deferred snapshot marks the
entry read-only and skips the caller's own `INVLPG` (saving two instructions and
one flush against the immediate snapshot), but the kernel's world-switch flush,
which protects other tenants, is still paid. Premise `q.vm.cpl ≠ 3`: the direct-map
store is supervisor-only. -/
theorem sidedoor_flush_scoped (u : Tn) (p : Nat) (q : Part MSt) (hc : q.vm.cpl ≠ 3) :
    (kp.kstep (.side u (deferred p)) q).2.2 = kp.π + cv 3 1 0 1 0 0 0 0 ∧
    1 ≤ ((kp.kstep (.side u (deferred p)) q).2.2).get .flush ∧
    (kp.kstep (.side u (deferred p)) q).1.vm.mem (PT + p) = Snapshot.RO := by
  refine ⟨?_, ?_, ?_⟩
  · show kp.π + cost Machine (deferred p) q.vm = _; rw [deferred_cost p _ hc]
  · show 1 ≤ (kp.π + cost Machine (deferred p) q.vm).get .flush
    simp [kp, cv]
  · show (post Machine (deferred p) q.vm).mem (PT + p) = _
    simp [post, deferred, exec, seqC, step, upd, xlate, hc]

/-- **Linux `mprotect` is zero-cost**: exactly its HAL code (the proven-optimal
snapshot sequence) plus `π`. Premise `q.vm.cpl ≠ 3`: the HAL code runs in supervisor
mode (the direct map is supervisor-only). -/
theorem mprotect_zero_cost (u : Tn) (p : Nat) (q : Part MSt) (hc : q.vm.cpl ≠ 3) :
    (kp.kstep (.lin u (.mprotect p)) q).2.2 = kp.π + cv 5 1 0 1 1 0 0 0 :=
  sidedoor_snapshot_o1 u p q hc

/-- **Through the tower to the machine.** Any program over the snapshot VM layer,
compiled to x86 and run through the side door, costs exactly its VM-level cost
plus `π`. -/
theorem caller_cost_e2e (u : Tn) (p : Nat) (P : Prog Snapshot.VMOp (Nat × Bool)) (q : Part MSt) :
    (kp.kstep (.side u ((Snapshot.vmImpl p).compile P)) q).2.2 =
      kp.π + cost (Snapshot.VM p) P (q.vm.mem (PT + p), decide (q.vm.cpl = 3)) := by
  show kp.π + cost Machine _ q.vm = _
  rw [Snapshot.caller_cost]

/-- **Deferred flushes are invisible to unaware tenants**: under any mix of other
tenants' deferred snapshots, forks, restores and shares, an unaware tenant sees
exactly its Linux trace. -/
theorem deferred_invisible (u : Tn) (t : List (kp.Op Tn)) (hu : kp.Unaware u t) (s0 : MSt) :
    view u ((kp.Kernel Tn).run t (kp.init s0)) =
      (view u (((kp.linuxRef Tn).toDesign kp.out).run (kp.linOps u t) s0)).map
        (fun x => (x.1, kp.π + x.2)) :=
  kp.unaware_linux_only u t hu s0

/-- **End to end.** On x86-64: the kernel is noninterfering with timing
included; every timing-noninterfering design on x86 is provided at price `π`;
unaware tenants see Linux traces; the snapshot costs exactly `π` plus the
proven-optimal sequence; the deferred snapshot saves the caller's flush but never
the world-switch flush. Premise `q.vm.cpl ≠ 3` (supervisor partition state): the
direct map is supervisor-only. -/
theorem end_to_end (G : Grounded Machine Tn) (s0 : MSt)
    (hG : NI .included (G.toDesign kp.out) s0) (u : Tn) (p : Nat) (q : Part MSt) (hc : q.vm.cpl ≠ 3) :
    NI .included (kp.Kernel Tn) (kp.init s0) ∧
    Provides (kp.Kernel Tn) (G.toDesign kp.out) (kp.init s0) s0 kp.π ∧
    (∀ t, kp.Unaware u t → view u ((kp.Kernel Tn).run t (kp.init s0)) =
      (view u (((kp.linuxRef Tn).toDesign kp.out).run (kp.linOps u t) s0)).map
        (fun x => (x.1, kp.π + x.2))) ∧
    (kp.kstep (.side u (Snapshot.code p)) q).2.2 = kp.π + cv 5 1 0 1 1 0 0 0 ∧
    (kp.kstep (.side u (deferred p)) q).2.2 = kp.π + cv 3 1 0 1 0 0 0 0 ∧
    1 ≤ ((kp.kstep (.side u (deferred p)) q).2.2).get .flush :=
  let h := kp.secure_cost_complete .included G s0 hG
  ⟨h.1, h.2, fun t hu => deferred_invisible u t hu s0, sidedoor_snapshot_o1 u p q hc,
    (sidedoor_flush_scoped u p q hc).1, (sidedoor_flush_scoped u p q hc).2.1⟩

end FormLang.Tenancy.X86
