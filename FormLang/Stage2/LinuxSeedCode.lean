import FormLang.Sys.Encode

/-! The fixed five-word x86-64 slots of `bootstrap/linux.form`, indexed by
**file byte offset**. A slot inverse extracts the four-word Form record,
not an x86 execution semantics. It only proposes a record. The wire decoder
checks *all* bytes again, including unused fields, displacements and NOPs. -/
namespace FormLang.Stage2.LinuxSeed
open Isa

/-- Canonical `Isa.encode` already excludes padding errors and negative zero.
The Linux backend does not support the ISA's sub-word operations. -/
def supported : Instr → Bool
  | .basic (.li a b) => decide (a ≤ 26 ∧ b < 2^64)
  | .basic (.add a b c) | .basic (.sub a b c) => decide (a ≤ 26 ∧ b ≤ 26 ∧ c ≤ 26)
  | .basic (.ld a b) | .basic (.st a b) => decide (a ≤ 26 ∧ b ≤ 26)
  | .basic .fence => true
  | .bz a d => decide (a ≤ 26 ∧ d.natAbs ≤ 131072)
  | .jmp d => decide (d.natAbs ≤ 131072)
  | _ => false

/-- The one-past-end target is the return slot, not the next module. -/
def inRange (pc count : Nat) : Instr → Bool
  | .bz _ d | .jmp d => decide (0 ≤ (pc : Int) + d ∧ (pc : Int) + d ≤ count)
  | _ => true

def checkCode (count : Nat) : Nat → List Instr → Bool
  | _, [] => true
  | pc, i :: is => supported i && inRange pc count i && checkCode count (pc+1) is

theorem checkCode_at {count pc code} (ok : checkCode count pc code = true)
    (k : Nat) (hk : k < code.length) :
    supported code[k] = true ∧ inRange (pc+k) count code[k] = true := by
  induction code generalizing pc k with
  | nil => simp at hk
  | cons i is ih =>
    simp only [checkCode, Bool.and_eq_true] at ok
    cases k with
    | zero => exact ok.1
    | succ k =>
      rw [List.getElem_cons_succ, show pc + (k+1) = pc+1+k by omega]
      exact ih ok.2 _ (by simpa using hk)

-- RBP points at register 12. The two disp8 fields are in bytes 3 and 7.
def disp (r : Nat) : Nat := (160 + 8*r) % 256
private def low (r : Nat) := disp r * 2^24
private def high (r : Nat) := disp r * 2^56
private def pair (a b : Nat) := 24078514378869576 + low a + high b

theorem disp_bank {r : Nat} (bound : r ≤ 26) :
    let delta : Int := if disp r < 128 then disp r else (disp r : Int) - 256
    96 + delta = 8 * (r : Int) ∧ 8 * r + 8 ≤ 216 := by
  unfold disp
  dsimp only
  split <;> omega

/-- rel32 starts at byte 20. Zero is a backward displacement of 20 bytes. -/
def relative (d : Int) : Nat :=
  if 0 < d then 40*d.toNat - 20 else 4294967296 - 20 - 40*(-d).toNat

def signed (u : Nat) : Int := if u < 2147483648 then u else (u : Int) - 4294967296

theorem relative_target {d : Int} (bound : d.natAbs ≤ 131072) (ip : Nat) :
    relative d < 2^32 ∧ (ip : Int) + 20 + signed (relative d) = ip + 40*d := by
  unfold signed relative
  split <;> split <;> omega

/-- SETUP, SKIP and ADVANCE in the emitter always write five whole words. -/
structure Slot where
  x : Nat
  y : Nat
  z : Nat
  u : Nat
  v : Nat

def Slot.words (s : Slot) := [s.x, s.y, s.z, s.u, s.v]

/-- Decimal constants follow the actual stores, not the disassembly comments.
`host` is true exactly for module IDs 20..63 in an admitted bundle. -/
def slot (host : Bool) (ip : Nat) : Instr → Slot
  | .basic (.li a b) =>
    ⟨13279022451876991120, b, 19572718149079184 + high a, 10416984888683007723, 0⟩
  | .basic (.add a b c) =>
    ⟨pair b c, 19572718153236808 + high a, 10416984888683009771, 0, 0⟩
  | .basic (.sub a b c) =>
    ⟨pair b c, 17818722931728984392, 19572719215528146 + high a, 10416984888683007723, 0⟩
  | .basic (.ld a b) =>
    ⟨10416984886262205256 + low b, 16830110169151060300,
      14340740259103375360 + (4294967296 + 365 - ip - 20), 10416837942546106696 + low a, 0⟩
  | .basic (.st a b) =>
    ⟨pair a b, 16830110169151060300, 14345241659707490304 + (4294967296 + 365 - ip - 20),
      if host then 16720023734452686653 else 10416984888683007723,
      if host then 10416984886257647616 + 4294967296 + 384 - ip - 36 else 0⟩
  | .basic .fence => ⟨10416984422064631311, 0, 0, 0, 0⟩
  | .bz a d => ⟨10430483281278765896 + low a, 9515983488232231056,
      10416846738634571776 + relative d, 0, 0⟩
  | .jmp d => ⟨10416984888683040912, 16830110758058627216,
      10416846738634571776 + relative d, 0, 0⟩
  | _ => ⟨0, 0, 0, 0, 0⟩

private def reg (d : Nat) := ((d + 96) % 256) / 8
private def regLo (x : Nat) := reg (x / 2^24 % 256)
private def regHi (x : Nat) := reg (x / 2^56 % 256)
private def branch (z : Nat) := (signed (z - 10416846738634571776) + 20) / 40

/-- Identify the MOV/MOV pair by bytes 4..6, then use the next opcode to
separate arithmetic from stores. Ignore fields checked by re-encoding. -/
def recover (x y z u : Nat) : Instr :=
  if x = 13279022451876991120 then .basic (.li (regHi z) y)
  else if x = 10416984422064631311 then .basic .fence
  else if x = 10416984888683040912 then .jmp (branch z)
  else if y = 9515983488232231056 then .bz (regLo x) (branch z)
  else if y = 16830110169151060300 then
    if x / 2^32 % 2^24 = 0x558b48 then .basic (.st (regLo x) (regHi x))
    else .basic (.ld (regLo u) (regLo x))
  else if y = 17818722931728984392 then .basic (.sub (regHi z) (regLo x) (regHi x))
  else .basic (.add (regHi y) (regLo x) (regHi x))

private theorem reg_disp {r} (bound : r ≤ 26) : reg (disp r) = r := by
  unfold reg disp
  omega

private theorem branch_relative {d : Int} (h : d.natAbs ≤ 131072) :
    branch (10416846738634571776 + relative d) = d := by
  have := (relative_target h 0).2
  rw [branch, Nat.add_sub_cancel_left]
  omega

private theorem pair_fields (a b : Nat) :
    pair a b ≠ 13279022451876991120 ∧ pair a b ≠ 10416984422064631311 ∧
    pair a b ≠ 10416984888683040912 ∧ pair a b / 2^32 % 2^24 = 0x558b48 ∧
    regLo (pair a b) = reg (disp a) ∧ regHi (pair a b) = reg (disp b) := by
  unfold pair low high regLo regHi
  have ha : disp a < 256 := Nat.mod_lt _ (by decide)
  have hb : disp b < 256 := Nat.mod_lt _ (by decide)
  refine ⟨?_, ?_, ?_, ?_, congrArg reg ?_, congrArg reg ?_⟩ <;> omega

private theorem fst_fields {v : Nat} (h : v = 10416984886262205256 ∨ v = 10430483281278765896)
    (a : Nat) : v + low a ≠ 13279022451876991120 ∧ v + low a ≠ 10416984422064631311 ∧
    v + low a ≠ 10416984888683040912 ∧ (v + low a) / 2^32 % 2^24 ≠ 0x558b48 ∧
    regLo (v + low a) = reg (disp a) := by
  unfold low regLo
  have ha : disp a < 256 := Nat.mod_lt _ (by decide)
  refine ⟨?_, ?_, ?_, ?_, congrArg reg ?_⟩ <;> omega

private theorem dest_fields (a : Nat) :
    19572718153236808 + high a ≠ 9515983488232231056 ∧
    19572718153236808 + high a ≠ 16830110169151060300 ∧
    19572718153236808 + high a ≠ 17818722931728984392 ∧
    regHi (19572718153236808 + high a) = reg (disp a) ∧
    regHi (19572719215528146 + high a) = reg (disp a) ∧
    regHi (19572718149079184 + high a) = reg (disp a) ∧
    regLo (10416837942546106696 + low a) = reg (disp a) := by
  unfold high low regHi regLo
  have ha : disp a < 256 := Nat.mod_lt _ (by decide)
  refine ⟨?_, ?_, ?_, congrArg reg ?_, congrArg reg ?_, congrArg reg ?_, congrArg reg ?_⟩ <;> omega

theorem recover_slot {i : Instr} (ok : supported i = true) (host : Bool) (ip : Nat) :
    let s := slot host ip i
    recover s.x s.y s.z s.u = i := by
  rcases i with (b | ⟨a, d⟩ | d)
  · cases b with
    | li a b =>
      simp only [supported, decide_eq_true_eq] at ok
      simp [slot, recover, dest_fields a, reg_disp ok.1]
    | add a b c | sub a b c =>
      simp only [supported, decide_eq_true_eq] at ok
      simp [slot, recover, pair_fields b c, dest_fields a, reg_disp ok.1,
        reg_disp ok.2.1, reg_disp ok.2.2]
    | ld a b =>
      simp only [supported, decide_eq_true_eq] at ok
      simp [slot, recover, fst_fields (.inl rfl) b, dest_fields a, reg_disp ok.1, reg_disp ok.2]
    | st a b =>
      simp only [supported, decide_eq_true_eq] at ok
      simp [slot, recover, pair_fields a b, reg_disp ok.1, reg_disp ok.2]
    | fence => rfl
    | ldw | stw => contradiction
  · simp only [supported, decide_eq_true_eq] at ok
    simp [slot, recover, fst_fields (.inr rfl) a, reg_disp ok.1, branch_relative ok.2]
  · simp only [supported, decide_eq_true_eq] at ok
    simp [slot, recover, branch_relative ok]

private theorem store_bounded (a b : Nat) (host : Bool) (ip : Nat) :
    (slot host ip (.basic (.st a b))).x ≠ 195 ∧
      ∀ w ∈ (slot host ip (.basic (.st a b))).words, w < 2^64 := by
  cases host <;> simp [slot, Slot.words, pair, low, high, disp] <;> omega

private theorem basic_bounded {b : Basic} (ok : supported (.basic b) = true) (host : Bool)
    (ip : Nat) : (slot host ip (.basic b)).x ≠ 195 ∧
      ∀ w ∈ (slot host ip (.basic b)).words, w < 2^64 := by
  cases b
  case st => exact store_bounded _ _ _ _
  all_goals simp [supported, slot, Slot.words, pair, low, high, disp] at ok ⊢ <;> omega

theorem slot_bounded {i : Instr} (ok : supported i = true) (host : Bool) (ip : Nat) :
    (slot host ip i).x ≠ 195 ∧ ∀ w ∈ (slot host ip i).words, w < 2^64 := by
  rcases i with (b | ⟨a, d⟩ | d)
  · exact basic_bounded ok host ip
  · simp only [supported, decide_eq_true_eq] at ok
    have := (relative_target ok.2 ip).1
    simp [slot, Slot.words, low, disp]; omega
  · simp only [supported, decide_eq_true_eq] at ok
    have := (relative_target ok ip).1
    simp [slot, Slot.words]; omega

def emitCode (host : Bool) : Nat → List Instr → List Nat
  | _, [] => []
  | ip, i :: is => (slot host ip i).words ++ emitCode host (ip+40) is

theorem emitCode_length (host ip code) :
    (emitCode host ip code).length = 5 * code.length := by
  induction code generalizing ip with
  | nil => rfl
  | cons i is ih => simp [emitCode, Slot.words, ih]; omega

theorem emitCode_at (host ip code) (k : Nat) (hk : k < List.length code) :
    ∃ l r, emitCode host ip code = l ++ (slot host (ip+40*k) code[k]).words ++ r ∧
      l.length = 5*k := by
  induction code generalizing ip k with
  | nil => simp at hk
  | cons i is ih =>
    cases k with
    | zero => exact ⟨[], _, rfl, rfl⟩
    | succ k =>
      obtain ⟨l,r,h,len⟩ := ih (ip+40) k (by simpa using hk)
      refine ⟨(slot host ip i).words ++ l, r, ?_, ?_⟩
      · rw [emitCode, h, List.getElem_cons_succ, show ip+40*(k+1) = ip+40+40*k by omega]
        simp only [List.append_assoc]
      · simp [Slot.words, len]; omega

theorem emitCode_bounded {count pc code} (ok : checkCode count pc code = true) (host ip) :
    ∀ w ∈ emitCode host ip code, w < 2^64 := by
  induction code generalizing pc ip with
  | nil => simp [emitCode]
  | cons i is ih =>
    simp only [checkCode, Bool.and_eq_true] at ok
    exact List.forall_mem_append.mpr ⟨(slot_bounded ok.1.1 host ip).2, ih ok.2 _⟩

/-- Stop only on a whole `ret` word at a slot boundary. A literal value
of 195 inside a slot cannot end the module. -/
def readCode : List Nat → List Instr × List Nat
  | 195 :: xs => ([], xs)
  | x :: y :: z :: u :: _ :: tail =>
    let (is, rest) := readCode tail
    (recover x y z u :: is, rest)
  | _ => ([], [])

theorem readCode_emit {count pc code} (ok : checkCode count pc code = true) (host ip tail) :
    readCode (emitCode host ip code ++ 195 :: tail) = (code, tail) := by
  induction code generalizing pc ip with
  | nil => rfl
  | cons i is ih =>
    simp only [checkCode, Bool.and_eq_true] at ok
    rw [emitCode, List.append_assoc]
    simp only [Slot.words, List.cons_append, List.nil_append]
    rw [readCode.eq_2 _ _ _ _ _ _ (slot_bounded ok.1.1 host ip).1, ih ok.2]
    simp only [recover_slot ok.1.1]

/-- Displacements taken directly from the packed words. The host-only CALL
is absent in a guest slot. These are byte-address identities, not execution. -/
theorem memory_targets {ip : Nat} (lo : 2560 ≤ ip) (hi : ip < 6400000) (a b : Nat)
    (host : Bool) :
    let load := slot host ip (.basic (.ld a b))
    let store := slot host ip (.basic (.st a b))
    (ip : Int) + 20 + signed (load.z % 2^32) = 0x16d ∧
    (ip : Int) + 20 + signed (store.z % 2^32) = 0x16d ∧
    (if host then store.u = 16720023734452686653 ∧
       (ip : Int) + 36 + signed (store.v % 2^32) = 0x180
     else store.u = 10416984888683007723 ∧ store.v = 0) := by
  have disp : 2147483648 ≤ 4294967296 + 365 - ip - 20 := by omega
  have ld : (14340740259103375360 + (4294967296 + 365 - ip - 20)) % 2^32 =
      4294967296 + 365 - ip - 20 := by omega
  have st : (14345241659707490304 + (4294967296 + 365 - ip - 20)) % 2^32 =
      4294967296 + 365 - ip - 20 := by omega
  have call : (10416984886257647616 + 4294967296 + 384 - ip - 36) % 2^32 =
      4294967296 + 384 - ip - 36 := by omega
  have port : 2147483648 ≤ 4294967296 + 384 - ip - 36 := by omega
  cases host <;> simp only [slot, ld, st, call, signed, Nat.not_lt.mpr disp, Nat.not_lt.mpr port,
    ite_false, Bool.false_eq_true, ite_true, true_and, and_true] <;> omega

end FormLang.Stage2.LinuxSeed
