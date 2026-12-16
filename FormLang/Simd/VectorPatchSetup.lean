import FormLang.Simd.VectorPatchMachine

/-!
# Executing the setup patch

The first ten decoded words request the configuration, check *the value
written to x4*, and install the guard constants. The remaining words form
an increasing sequence of zero broadcasts. The proof applies for every
initial register file, VS projection, vl and vstart.
-/
namespace FormLang.Simd.VectorPatch
open Relocation Backend.Rv64

def cleared (s : Machine) (n : Nat) : Machine :=
  { s with vec := { s.vec with regs := fun r =>
    if r.val < n then fun _ => 0 else s.vec.regs r } }

def initialized (s : Machine) (n : Nat) : Machine :=
  let t : Machine := { s with cfg := ⟨true, s.cfg.vlen, 64, 2, 4, 0⟩ }
  cleared (((t.setX 4 0).setX 1 16777213).setX 2 4093) n

/-- Exact contents, including the frame on undeclared groups. -/
theorem initialized_groups (s : Machine) (n : Nat) (r : Reg) :
    (initialized s n).vec.regs r = if r.val < n then fun _ => 0 else s.vec.regs r := rfl

theorem initialized_frame (s : Machine) (n : Nat) :
    (initialized s n).bank = s.bank ∧ (initialized s n).rd 3 = s.rd 3 ∧
    (initialized s n).rd 4 = 0 ∧ (initialized s n).vec.mem = s.vec.mem ∧
    (initialized s n).cfg.vlen = s.cfg.vlen := by
  refine ⟨?_, rfl, rfl, rfl, rfl⟩
  change (((s.setX 4 0).setX 1 16777213).setX 2 4093).bank = s.bank
  simp

theorem initialized_ready {s : Machine} (n : Nat) (vl : 128 ≤ s.cfg.vlen)
    (gp : s.rd 3 = BitVec.ofNat 64 GP_VA) : Ready (initialized s n) :=
  ⟨⟨rfl, vl, rfl, rfl, rfl, rfl⟩, rfl, rfl, gp⟩

private theorem cleared_succ (s : Machine) {n : Nat} (lt : n < 16) :
    cleared s (n+1) = { cleared s n with vec := (cleared s n).vec.set (Fin.ofNat 16 n) (fun _ => 0) } := by
  simp only [cleared, State.set]
  congr 2
  funext r
  simp only [Hardware.RegisterFile.put, Fin.ext_iff, Fin.ofNat, Nat.mod_eq_of_lt lt]
  repeat' split
  all_goals first | rfl | omega

/-- Induction over the actual increasing m2 group numbers. -/
theorem scan_clear (e : Env) (pc : Nat) {s : Machine} (ok : s.cfg.ready)
    {n : Nat} (bound : n ≤ 16) :
    scan e (clear n) (some (.next pc 0 s)) = some (.next (pc+n) 0 (cleared s n)) := by
  induction n with
  | zero => simp [clear, cleared]
  | succ n ih =>
    have seq : clear (n+1) = clear n ++ [.mvvi (Fin.ofNat 16 n) 0] := by
      simp [clear, List.range_succ]
    rw [seq, scan_append, ih (by omega), scan_cons, issue, vector,
        ite_eq_left (show (cleared s n).cfg.ready from ok), scan_nil, cleared_succ s bound]
    rfl

/-- VL and configuration selected by the single vsetivli *after* enabling VS. -/
def requested (e : Env) (s : Machine) : Rvv.Config :=
  configure e { s.cfg with enabled := true }

theorem requested_four {e : Env} {s : Machine} (supported : e.e64m2 = true)
    (large : 128 ≤ s.cfg.vlen) : requested e s = ⟨true, s.cfg.vlen, 64, 2, 4, 0⟩ := by
  have max : 4 ≤ 2 * s.cfg.vlen / 64 := by omega
  simp [requested, configure, supported, Nat.min_eq_left max]

private theorem csrs {e : Env} (can : e.writableVS = true) (pc : Nat) (s : Machine) :
    issue e pc (s.setX 4 512) (.csrsStatus 4) =
      advance pc { s.setX 4 512 with cfg := { s.cfg with enabled := true } } := by
  simp (disch := decide) [issue, can, rd_setX]
  rfl

private theorem request {e : Env} (can : e.writableVS = true) (pc : Nat) (s : Machine) :
    scan e (setup.take 3) (some (.next pc 0 s)) =
      some (.next (pc+3) 0 (({ s with cfg := requested e s } : Machine).setX 4
        (BitVec.ofNat 64 (requested e s).vl))) := by
  change scan e [.csrsStatus 4, .vset4 4] (some (.next (pc+1) 0 (s.setX 4 512))) = _
  rw [scan_cons, csrs can, advance, scan_cons, issue, ite_eq_left rfl, scan_nil]
  let w := BitVec.ofNat 64 (requested e s).vl
  change some (Cursor.next (pc+3) 0 { (s.setX 4 512).setX 4 w with cfg := requested e s }) = _
  rw [setX_setX]
  rfl

private theorem sub_four (x : Word) : x + BitVec.ofInt 64 (-4) = x - 4 := by
  rw [BitVec.ofInt_neg, BitVec.add_neg_eq_sub]; rfl

/-- This check works for every possible 64-bit return value, not just 0 or 4.
The failure leaves x4 equal to the wrapping subtraction, at EBREAK. -/
theorem vl_check (e : Env) (pc : Nat) (s : Machine) (x : Word) :
    scan e ((setup.drop 3).take 3) (some (.next pc 0 (s.setX 4 x))) =
      if x = 4 then some (.next (pc+3) 0 (s.setX 4 0))
      else some (.ebreak (pc+2) (s.setX 4 (x - 4))) := by
  change scan e [.rv (.addi 4 4 (-4)), .rv (.beq 4 0 2), .ebreak] _ = _
  rw [scan_cons, issue, rd_setX _ _ (by decide), sub_four, setX_setX, advance, scan_cons,
    issue, rd_setX _ _ (by decide), show (s.setX 4 (x-4)).rd 0 = 0 from rfl]
  have zero : x - 4 = 0 ↔ x = 4 := by
    constructor
    · intro h; rw [← BitVec.sub_add_cancel x 4, h]; rfl
    · rintro rfl; rfl
  simp only [zero]
  split
  · rename_i eq; subst x; rfl
  · rfl

private theorem install (e : Env) (pc : Nat) (s : Machine) :
    scan e (setup.drop 6) (some (.next pc 0 s)) =
      some (.next (pc+4) 0 ((s.setX 1 16777213).setX 2 4093)) := by
  change scan e [.rv (.lui 1 4096), .rv (.addi 1 1 (-3)),
    .rv (.lui 2 1), .rv (.addi 2 2 (-3))] _ = _
  simp (disch := decide) only [scan_cons, issue, advance, rd_setX, setX_setX, scan_nil]
  rfl

private theorem prefix_run {e : Env} (can : e.writableVS = true) (pc : Nat) (s : Machine)
    {n : Nat} (bound : n ≤ 16) :
    run e (Plan.init n).patch pc s =
      scan e (clear n) (scan e (setup.drop 6)
        (if BitVec.ofNat 64 (requested e s).vl = 4 then
          some (.next (pc+6) 0 (({ s with cfg := requested e s } : Machine).setX 4 0))
        else some (.ebreak (pc+5) (({ s with cfg := requested e s } : Machine).setX 4
          (BitVec.ofNat 64 (requested e s).vl - 4))))) := by
  rw [run_patch _ _ _ _ (by rintro _ eq; cases eq; exact bound), expansion, scan_append]
  have split : setup = (setup.take 3 ++ (setup.drop 3).take 3) ++ setup.drop 6 := rfl
  conv => lhs; arg 3; rw [split, scan_append, scan_append, request can, vl_check]

/-- Only support for the ISA features and the group count are required.
The result fixes x1, x2 and x4, keeps gp, x5..x31 and memory, and clears
exactly the first n active groups. `initialized_ready` exposes the invariant. -/
theorem execute_init {e : Env} (can : e.writableVS = true) (supported : e.e64m2 = true)
    {s : Machine} (large : 128 ≤ s.cfg.vlen) {n : Nat} (bound : n ≤ 16) (pc : Nat) :
    run e (Plan.init n).patch pc s = some (.next (pc + (10+n)) 0 (initialized s n)) := by
  rw [prefix_run can pc s bound, requested_four supported large,
    ite_eq_left (show BitVec.ofNat 64 4 = 4 from rfl), install]
  rw [scan_clear e _ _ bound, ← Nat.add_assoc pc 10 n]
  rfl
  exact ⟨rfl, large, rfl, rfl, rfl, rfl⟩

/-- Nontrapping rejection (vill) or an insufficient VLMAX leads to the
actual EBREAK at slot 5. Neither bounds nor vector groups were written. -/
theorem execute_init_rejected {e : Env} (can : e.writableVS = true) {s : Machine}
    (reject : e.e64m2 = false ∨ s.cfg.vlen < 128) {n : Nat} (bound : n ≤ 16) (pc : Nat) :
    run e (Plan.init n).patch pc s =
      some (.ebreak (pc+5) (({ s with cfg := requested e s } : Machine).setX 4
        (BitVec.ofNat 64 (requested e s).vl - 4))) := by
  have small : (requested e s).vl < 4 := by
    unfold requested configure
    split
    · rename_i ok; simp only [ok, Bool.true_eq_false, false_or] at reject; dsimp; omega
    · exact Nat.zero_lt_succ _
  have bad : BitVec.ofNat 64 (requested e s).vl ≠ 4 := by
    intro h
    have := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat] at this
    change _ = 4 at this
    omega
  rw [prefix_run can pc s bound, ite_eq_right bad, scan_stop, scan_stop]

/-- If the CSR operation itself is unavailable the normal-completion
model stops there. This is different from a *returned* rejected vtype. -/
theorem execute_init_no_permission {e : Env} (denied : e.writableVS = false)
    {n : Nat} (bound : n ≤ 16) (pc : Nat) (s : Machine) :
    run e (Plan.init n).patch pc s = none := by
  rw [run_patch _ _ _ _ (by rintro _ eq; cases eq; exact bound), expansion, scan_append]
  have stop : scan e setup (some (.next pc 0 s)) = none := by
    change scan e (.csrsStatus 4 :: setup.drop 2) (some (.next (pc+1) 0 (s.setX 4 512))) = none
    rw [scan_cons, issue, ite_eq_right (by simp [denied]), scan_none]
  rw [stop, scan_none]

end FormLang.Simd.VectorPatch
