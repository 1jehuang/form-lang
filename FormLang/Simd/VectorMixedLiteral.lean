import FormLang.Simd.VectorMixedDecode

/-!
# Fetched scalar literals in the mixed machine

Only the four literal-building forms are related to `Rv64.exec1` here.
This transports its general `li_exec` proof, including 32-bit sign extension
and the aliased high endpoint. It does not import an unbounded addition
assumption into any other scalar operation.
-/
namespace FormLang.Simd.VectorMixed
open VectorPatch Backend.Rv64 Stage2

private def view (s : Machine) : RSt := ⟨fun r => (s.x r).toNat, fun _ => 0⟩

private theorem view_ext {s t : Machine} (same : view s = view t)
    (cfg : s.cfg = t.cfg) (vec : s.vec = t.vec) : s = t := by
  have bank : s.x = t.x := by
    funext r
    exact BitVec.toNat_inj.mp (congrArg (fun z : RSt => z.x r) same)
  cases s; cases t; congr

private theorem view_set (s : Machine) (d : Nat) (x : Word) :
    view (s.setX d x) = (view s).set d x.toNat := by
  cases d <;> simp [view, Machine.setX, RSt.set]
  funext r
  unfold Isa.upd
  split <;> rfl

private theorem view_rd (s : Machine) (a : Nat) : (view s).rd a = (s.rd a).toNat := by
  cases a <;> rfl

private theorem view_int (x : Int) : (BitVec.ofInt 64 x).toNat = wr x := by
  rw [BitVec.toNat_ofInt]; rfl

private theorem view_addi (x : Word) (i : Int) :
    (x + BitVec.ofInt 64 i).toNat = wr (x.toNat + i) := by
  rw [← view_int, BitVec.ofInt_add, BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]

private theorem view_slli (x : Word) (sh : Nat) :
    (x <<< sh).toNat = wr ((x.toNat : Int) * 2^sh) := by
  have reduce (n : Nat) : wr n = n % 2^64 := by unfold wr; omega
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, ← reduce, Int.natCast_mul, Int.natCast_pow]
  rfl

private def Literal : RInstr → Prop
  | .addi .. | .addiw .. | .slli .. => True
  | .lui _ hi => -524288 ≤ hi ∧ hi ≤ 524288
  | _ => False

private theorem literals (d fuel : Nat) (x : Int) : ∀ i ∈ liS d fuel x, Literal i := by
  induction fuel generalizing x with
  | zero => simp [liS]
  | succ fuel ih =>
    rw [liS]
    split
    · simp [Literal]
    split
    · rename_i _ fit
      simp [fits] at fit
      dsimp only
      split <;> simp [Literal] <;> omega
    · intro i mem
      rcases List.mem_append.mp mem with first | last
      · exact ih _ _ first
      · split at last <;> simp at last <;> rcases last with rfl | rfl <;> trivial

private theorem sign_extend {hi : Int} (lo : -524288 ≤ hi) (lt : hi < 524288) :
    sext32 (hi * 4096) = hi * 4096 := by unfold sext32; split <;> omega

private theorem literal_step (e : Env) (pc : Nat) (s : Machine) {r : RInstr} (op : Literal r) :
    ∃ t, execute e pc s (.rv (NativeDecode.canonical r)) = some (pc+1, t) ∧
      view t = exec1 r (view s) ∧ t.cfg = s.cfg ∧ t.vec = s.vec := by
  cases r with
  | addi d a i =>
    refine ⟨s.setX d (s.rd a + BitVec.ofInt 64 i), rfl, ?_, rfl, rfl⟩
    rw [view_set, exec1, view_rd, view_addi]
  | addiw d a i =>
    refine ⟨s.setX d (BitVec.ofInt 64 (sext32 ((s.rd a).toNat + i))), rfl, ?_, rfl, rfl⟩
    rw [view_set, exec1, view_rd, view_int]
  | slli d a sh =>
    refine ⟨s.setX d (s.rd a <<< sh), rfl, ?_, rfl, rfl⟩
    rw [view_set, exec1, view_rd, view_slli]
  | lui d hi =>
    by_cases edge : hi = 524288
    · subst hi
      refine ⟨s.setX d (BitVec.ofInt 64 (-524288 * 4096)), rfl, ?_, rfl, rfl⟩
      rw [view_set]; rfl
    · obtain ⟨lo, bound⟩ := op
      rw [NativeDecode.canonical, ite_eq_right edge]
      refine ⟨s.setX d (BitVec.ofInt 64 (hi * 4096)), rfl, ?_, rfl, rfl⟩
      rw [view_set, exec1, view_int, sign_extend lo (by omega)]
  | _ => contradiction

private theorem literal_steps (e : Env) {pc : Nat} {code : List Nat} {xs : List RInstr}
    (span : Span code pc xs) (ops : ∀ i ∈ xs, Literal i) (s : Machine) :
    ∃ t, Path (native e code) pc s (pc + xs.length) t xs.length ∧
      view t = execL xs (view s) ∧ t.cfg = s.cfg ∧ t.vec = s.vec := by
  induction xs generalizing pc s with
  | nil => exact ⟨_, .refl, rfl, rfl, rfl⟩
  | cons i xs ih =>
    rw [List.forall_mem_cons] at ops
    obtain ⟨t, first, regs, cfg, vec⟩ := literal_step e pc s ops.1
    obtain ⟨u, rest, regs', cfg', vec'⟩ := ih span.tail ops.2 t
    rw [List.length_cons, show pc+(xs.length+1) = pc+1+xs.length by omega]
    refine ⟨u, .step ?_ rest, ?_, cfg'.trans cfg, vec'.trans vec⟩
    · rw [native, span.head, Option.bind_some, first]
    · rw [regs', regs]; rfl

theorem literal_path (e : Env) {code : List Nat} {pc d n : Nat} (s : Machine) (lt : n < 2^64)
    (span : Span code pc (liS (5+d) 12 (toS64 n))) :
    let size := (liS (5+d) 12 (toS64 n)).length
    Path (native e code) pc s (pc+size) (s.setX (5+d) (BitVec.ofNat 64 n)) size := by
  obtain ⟨t, path, regs, cfg, vec⟩ := literal_steps e span (literals _ _ _) s
  rw [li_exec (by omega) lt] at regs
  have eq : t = s.setX (5+d) (BitVec.ofNat 64 n) := by
    refine view_ext ?_ cfg vec
    rw [view_set, BitVec.toNat_ofNat, Nat.mod_eq_of_lt lt, regs]
  rw [eq] at path
  exact path

end FormLang.Simd.VectorMixed
