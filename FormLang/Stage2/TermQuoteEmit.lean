import FormLang.Stage2.TermQuoteFold

/-!
# Action loops from `reflect` through `wrap_image` in `bootstrap/parse.form`

The executable generator uses the literal word tables and forward scans,
not a traversal of the desired term. Counts are in actions, outputs are in
words. A list stands for a contiguous, counted span. This is a decoded
algorithm, not a proof about guest instructions or aliasing of RAM.
-/
namespace FormLang.Stage2.TermQuote
open TermKernel

private def copies (op n : Nat) : List Nat := (List.replicate n [op,0]).flatten

private theorem copies_succ (op n : Nat) : copies op (n+1) = copies op n ++ [op,0] := by
  simp [copies, List.replicate_succ']

private theorem copies_length (op n : Nat) : (copies op n).length = 2 * n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [copies_succ, ih, Nat.mul_succ]

/-- `row_domain` advances `slot` through the fields then writes I, OPEN, I. -/
private def domainsOut : Nat → Nat → List Nat
  | 0, slot => [1,4+slot,3,0,1,5+slot]
  | n+1, slot => 1 :: (5+slot) :: 3 :: 0 :: domainsOut n (slot+1)

private def header (width : Nat) : List Nat :=
  [0,3,3,0, 0,4,3,0,
   1,2,3,0,1,3,4,0,3,0,
   1,3,3,0,1,4,4,0,3,0,
   1,4,3,0] ++ domainsOut width 0 ++ copies 4 (width+1) ++ [3,0,1,5,3,0]

private def variables (bs : List Bool) : List Nat :=
  bs.flatMap fun b => [1, if b then 4 else 5]

/-- `emit_zero` skips `bit` for a zero word. One more APPLY consumes
this field as a row argument, even for a zero field. -/
private def fieldOut (w : Nat) : List Nat :=
  let bs := if w = 0 then [] else scanWord w
  variables bs ++ [1,3] ++ copies 6 (bs.length+1)

private def rowOut (ws : List Nat) : List Nat := [1,2] ++ ws.flatMap fieldOut

/-- `image_row` scans forward, then `apply_row` counts `pc` back down
by `width` after the NIL variable. All seven closes are lambdas. -/
def emit (width : Nat) (rs : List (List Nat)) : List Nat :=
  header width ++ rs.flatMap rowOut ++ [1,1] ++ copies 6 (rs.flatten.length / width) ++ copies 5 7

variable {width : Nat} {rs : List (List Nat)}

theorem pc_end (sizes : ∀ r ∈ rs, r.length = width) :
    rs.flatten.length = rs.length * width := by
  induction rs with
  | nil => simp
  | cons ws rs ih =>
    simp only [List.flatten_cons, List.length_append, List.length_cons,
      sizes ws (.head _), ih (fun r h => sizes r (.tail _ h)), Nat.succ_mul, Nat.add_comm width]

/-- At the `k`th APPLY the counter is positive exactly when another
row remains. No rounding or partial final row on a valid span. -/
theorem apply_row (pos : 0 < width) (sizes : ∀ r ∈ rs, r.length = width) (k : Nat) :
    rs.flatten.length - k * width = (rs.length - k) * width ∧
    (0 < rs.flatten.length - k * width ↔ k < rs.length) := by
  rw [pc_end sizes, ← Nat.sub_mul]
  exact ⟨rfl, ⟨fun h => Nat.lt_of_sub_pos (Nat.pos_of_mul_pos_right h),
    fun h => Nat.mul_pos (Nat.sub_pos_of_lt h) pos⟩⟩

private theorem row_count (pos : 0 < width) (sizes : ∀ r ∈ rs, r.length = width) :
    rs.flatten.length / width = rs.length := by rw [pc_end sizes, Nat.mul_div_cancel _ pos]

private theorem encode_domain (n slot : Nat) :
    encode (rowDomain n slot) = domainsOut n slot ++ copies 4 (n+1) := by
  induction n generalizing slot with
  | zero => simp only [rowDomain, encode, domainsOut, Nat.add_comm slot 4, Nat.add_comm slot 5]; rfl
  | succ n ih =>
    rw [rowDomain, encode, domainsOut, ih, copies_succ 4 (n+1), Nat.add_comm slot 5]
    simp only [encode, List.append_assoc, List.cons_append, List.nil_append]

private theorem encode_digit (bs : List Bool) :
    encode (digitTerm bs) = variables bs ++ [1,3] ++ copies 6 bs.length := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    rw [digitTerm, encode, ih, List.length_cons, copies_succ]
    simp only [encode, variables, List.flatMap_cons, List.append_assoc,
      List.cons_append, List.nil_append]

private theorem field_eq {w : Nat} (fit : w < 2^64) :
    fieldOut w = encode (digitTerm (bits w)) ++ [6,0] := by
  have e : (if w = 0 then [] else scanWord w) = bits w := by
    split
    · subst w; rfl
    · exact scanWord_eq fit
  simp only [fieldOut, e, encode_digit, copies_succ, List.append_assoc]

private theorem encode_fields {ws : List Nat} (fit : ∀ w ∈ ws, w < 2^64) (f : Term) :
    encode (fieldsTerm f ws) = encode f ++ ws.flatMap fieldOut := by
  induction ws generalizing f with
  | nil => simp [fieldsTerm]
  | cons w ws ih =>
    change encode (fieldsTerm (.app f (digitTerm (bits w))) ws) = _
    rw [ih (fun v h => fit v (.tail _ h)), encode, List.flatMap_cons, field_eq (fit w (.head _))]
    simp only [List.append_assoc]

private theorem encode_body (fit : ∀ w ∈ rs.flatten, w < 2^64) :
    encode (bodyTerm rs) = rs.flatMap rowOut ++ [1,1] ++ copies 6 rs.length := by
  induction rs with
  | nil => rfl
  | cons ws rs ih =>
    rw [List.flatten_cons] at fit
    change encode (.app (fieldsTerm (.var 2) ws) (bodyTerm rs)) = _
    rw [encode, encode_fields (fun w h => fit w (List.mem_append_left _ h)),
      ih (fun w h => fit w (List.mem_append_right _ h)), List.length_cons, copies_succ]
    simp only [List.flatMap_cons, rowOut, encode, List.append_assoc]

/-- Exact agreement with the ordinary action grammar, including binder
indices, the reversed bit stack, every field and the trailing APPLYs. -/
theorem emit_eq_encode (pos : 0 < width) (sizes : ∀ r ∈ rs, r.length = width)
    (fit : ∀ w ∈ rs.flatten, w < 2^64) : emit width rs = encode (foldTerm width rs) := by
  rw [emit, row_count pos sizes, foldTerm]
  simp only [encode, encode_domain, encode_body fit, List.append_assoc, List.cons_append,
    List.nil_append, header]
  rfl

/-! ## Independent lengths and budget checks -/

/-- In actions, not words. Width four gives `43 + 10 * rows + 2 * bits`,
width one gives `34 + 4 * bytes + 2 * bits`. -/
def count (width : Nat) (rs : List (List Nat)) : Nat :=
  31 + 3 * width + (2 + 2 * width) * rs.length + 2 * (rs.flatten.map significant).sum

private theorem domains_length (n slot : Nat) : (domainsOut n slot).length = 4*n + 6 := by
  induction n generalizing slot with
  | zero => rfl
  | succ n ih => simp only [domainsOut, List.length_cons, ih]; omega

private theorem header_length (width : Nat) : (header width).length = 46 + 6*width := by
  simp only [header, List.length_append, List.length_cons, List.length_nil,
    domains_length, copies_length]
  omega

private theorem variables_length (bs : List Bool) : (variables bs).length = 2*bs.length := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    change (1 :: (if b then 4 else 5) :: variables bs).length = _
    simp only [List.length_cons, ih]
    omega

private theorem field_length {w : Nat} (fit : w < 2^64) :
    (fieldOut w).length = 4 + 4 * significant w := by
  rw [field_eq fit, encode_digit]
  simp only [List.length_append, List.length_cons, List.length_nil,
    variables_length, copies_length, bits_length]
  omega

private theorem fields_length {ws : List Nat} (fit : ∀ w ∈ ws, w < 2^64) :
    (ws.flatMap fieldOut).length = 4 * ws.length + 4 * (ws.map significant).sum := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    rw [List.flatMap_cons, List.length_append, field_length (fit w (.head _)),
      ih (fun v h => fit v (.tail _ h)), List.length_cons, List.map_cons, List.sum_cons]
    omega

private theorem rows_length (sizes : ∀ r ∈ rs, r.length = width)
    (fit : ∀ w ∈ rs.flatten, w < 2^64) :
    (rs.flatMap rowOut).length = (2 + 4*width) * rs.length + 4 * (rs.flatten.map significant).sum := by
  induction rs with
  | nil => simp
  | cons ws rs ih =>
    rw [List.flatten_cons] at fit
    rw [List.flatMap_cons, List.length_append,
      ih (fun r h => sizes r (.tail _ h)) (fun w h => fit w (List.mem_append_right _ h)),
      rowOut, List.length_append, fields_length (fun w h => fit w (List.mem_append_left _ h)),
      sizes ws (.head _), List.flatten_cons, List.map_append, List.sum_append,
      List.length_cons (a := ws), Nat.mul_succ]
    simp only [List.length_cons, List.length_nil]
    omega

theorem emit_length (pos : 0 < width) (sizes : ∀ r ∈ rs, r.length = width)
    (fit : ∀ w ∈ rs.flatten, w < 2^64) : (emit width rs).length = 2 * count width rs := by
  simp only [emit, count, List.length_append, List.length_cons, List.length_nil, header_length,
    rows_length sizes fit, copies_length, row_count pos sizes, Nat.add_mul, Nat.mul_assoc]
  omega

/-- One check at `bind_fold`, one per `image_row`, and one after each
nonzero `bit` scan. A zero field goes directly to `emit_zero`. -/
private def bitCharges (w : Nat) : List Nat :=
  if w = 0 then [] else [2 * (scanWord w).length]

private def rowCharges (width : Nat) (ws : List Nat) : List Nat :=
  (2 + 2*width) :: ws.flatMap bitCharges

private def charge (limit : Nat) : Nat → List Nat → Option Nat
  | n, [] => some n
  | n, c :: cs => if n+c > limit then none else charge limit (n+c) cs

def reserve (limit n width : Nat) (rs : List (List Nat)) : Option Nat :=
  charge limit n ((31 + 3*width) :: rs.flatMap (rowCharges width))

private theorem charge_eq (limit n c : Nat) (cs : List Nat) :
    charge limit n (c :: cs) = if n+c+cs.sum ≤ limit then some (n+c+cs.sum) else none := by
  induction cs generalizing n c with
  | nil =>
    rw [charge, List.sum_nil, Nat.add_zero]
    split
    · rw [ite_eq_right (by omega)]
    · rw [ite_eq_left (by omega)]; rfl
  | cons d ds ih =>
    rw [charge, List.sum_cons, ← Nat.add_assoc (n+c)]
    split
    · rw [ite_eq_right (by omega)]
    · exact ih _ _

private theorem bitCharges_sum {ws : List Nat} (fit : ∀ w ∈ ws, w < 2^64) :
    (ws.flatMap bitCharges).sum = 2 * (ws.map significant).sum := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    rw [List.flatMap_cons, List.sum_append, ih (fun v h => fit v (.tail _ h)),
      List.map_cons, List.sum_cons, Nat.mul_add]
    by_cases zero : w = 0
    · subst w; rfl
    simp [bitCharges, zero, scanWord_eq (fit w (.head _)), bits_length]

private theorem rowCharges_sum (width : Nat) (fit : ∀ w ∈ rs.flatten, w < 2^64) :
    (rs.flatMap (rowCharges width)).sum =
      (2 + 2*width) * rs.length + 2 * (rs.flatten.map significant).sum := by
  induction rs with
  | nil => simp
  | cons ws rs ih =>
    rw [List.flatten_cons] at fit
    rw [List.flatMap_cons, List.sum_append, ih (fun w h => fit w (List.mem_append_right _ h)),
      rowCharges, List.sum_cons, bitCharges_sum (fun w h => fit w (List.mem_append_left _ h)),
      List.length_cons, Nat.mul_succ, List.flatten_cons, List.map_append, List.sum_append]
    omega

/-- Checking each intermediate charge is equivalent to checking the total,
including exact exhaustion. `n` is the action count before this atom. -/
theorem reserve_eq (limit n width : Nat) (fit : ∀ w ∈ rs.flatten, w < 2^64) :
    reserve limit n width rs = if n + count width rs ≤ limit then some (n + count width rs) else none := by
  rw [reserve, charge_eq, rowCharges_sum width fit]
  simp only [count, Nat.add_assoc]

theorem reserve_iff {limit n final : Nat} (pos : 0 < width) (sizes : ∀ r ∈ rs, r.length = width)
    (fit : ∀ w ∈ rs.flatten, w < 2^64) :
    reserve limit n width rs = some final ↔
      final = n + (emit width rs).length / 2 ∧ final ≤ limit := by
  rw [reserve_eq limit n width fit, emit_length pos sizes fit,
    Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
  split
  · rename_i room
    constructor
    · intro eq
      cases eq
      exact ⟨rfl, room⟩
    · exact fun h => congrArg some h.1.symm
  · rename_i full
    exact iff_of_false (by nofun) fun ⟨eq,le⟩ => full (eq ▸ le)

end FormLang.Stage2.TermQuote
