import FormLang.Stage2.SimdGuestSafety
import FormLang.Stage2.HostPortTrace

/-!
# Slot 37 is independent of the incoming bank

The existing SIMD invocation can start with dirty homes. The nested
launcher clears them. Check which register values must agree at each row
of the shipped lowering, including both successors of every conditional.
A checked replay then needs only agreement on the lower host arena.
-/
namespace FormLang.Stage2.HostedCompile.VectorCall.Bank
open Isa
open LinuxSeed (guestWords)
open Backend.Rv64 (Safe ReachableSafe)
open ProofDriver (Same RAM)
open SimdGuest (program)
open SimdGuest.Address (High)
open HostPort (Trace Ordinary)

/-- (First PC with an assigned value, register). Each bit added by this
candidate schedule must be justified by the actual preceding instruction. -/
private def assigned (k : Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | (pc,r) :: rest => if k < pc then 0 else 2^r ||| assigned k rest

private def header (k : Nat) := assigned k
  [(1,22),(2,23),(10,0),(14,24),(49,1),(52,2),(57,3),(59,21),(63,25),
   (90,14),(102,15),(103,18),(104,16),(105,17),(165,5),(167,4),(168,6),(169,8),(170,7)]

/-- The two record paths each set width (9). Address (19) is local to
transfer. Finish can bypass the entire record loop and sets limit (20)
just before copying. No register is required at the terminal PC. -/
private def mask (k : Nat) : Nat :=
  if 901 ≤ k then 0
  else if k < 170 then header k
  else if 762 ≤ k then header 170 ||| (if 878 ≤ k then 2^20 else 0)
  else
    let row := assigned (min k 210) [(201,10),(204,11),(207,12),(210,13)]
    let width := if 228 ≤ k && (k < 391 || 409 ≤ k) then 2^9 else 0
    let addr := if 695 ≤ k && k < 742 then 2^19 else 0
    header 170 ||| row ||| width ||| addr

private def covers (haveBits needBits : Nat) : Bool := haveBits &&& needBits == needBits

private def check (k : Nat) : Instr → Bool
  | .basic (.li d _) => covers (mask k ||| 2^d) (mask (k+1))
  | .basic (.add d a b) | .basic (.sub d a b) =>
    (mask k).testBit a && (mask k).testBit b && covers (mask k ||| 2^d) (mask (k+1))
  | .basic (.ld d a) => (mask k).testBit a && covers (mask k ||| 2^d) (mask (k+1))
  | .basic (.st a b) =>
    (mask k).testBit a && (mask k).testBit b && covers (mask k) (mask (k+1))
  | .bz r d => (mask k).testBit r && covers (mask k) (mask (k+1)) &&
      covers (mask k) (mask (k+d).toNat)
  | .jmp d => covers (mask k) (mask (k+d).toNat)
  | _ => false

private def checks : Nat → List Instr → Bool
  | _, [] => true
  | k, i :: is => check k i && checks (k+1) is

-- One finite check of all 901 rows, including resolution of the actual
-- relative jumps. This evaluates no guest input or execution path.
set_option maxRecDepth 32768 in
set_option maxHeartbeats 1500000 in
private theorem certified : checks 0 (NamedControl.render SimdGuest.B.entry) = true := by
  decide +kernel

private theorem checks_at {k : Nat} {code : List Instr} (ok : checks k code = true)
    (i : Nat) (hi : i < code.length) : check (k+i) code[i] = true := by
  induction code generalizing i k with
  | nil => simp at hi
  | cons op ops ih =>
    rw [checks, Bool.and_eq_true] at ok
    cases i with
    | zero => exact ok.1
    | succ i =>
      rw [List.getElem_cons_succ,show k+(i+1) = k+1+i by omega]
      exact ih ok.2 _ (by simpa using hi)

private theorem checked {pc : Int} {i : Instr} (get : fetch program.code pc = some i) :
    check pc.toNat i = true := by
  obtain ⟨_,lt,eq⟩ := fetch_some get
  rw [List.getElem?_eq_getElem lt,Option.some.injEq] at eq
  subst i
  have h := checks_at certified _ lt
  rw [Nat.zero_add] at h
  exact h

variable {pc dst : Int} {s u t : MSt} {i : Instr} {before : RAM} {c : Cost Res}

private def Regs (bits : Nat) (r q : Nat → Nat) : Prop :=
  ∀ a, bits.testBit a = true → r a = q a

private theorem Regs.restrict {bits want : Nat} {r q : Nat → Nat}
    (h : Regs bits r q) (edge : covers bits want = true) : Regs want r q := by
  intro a ha
  have eq : bits &&& want = want := beq_iff_eq.mp edge
  have hit := congrArg (fun n : Nat => n.testBit a) eq
  simp only [Nat.testBit_and,ha,Bool.and_true] at hit
  exact h a hit

private structure Agree (before : RAM) (pc : Int) (s u : MSt) : Prop where
  regs : Regs (mask pc.toNat) s.regs u.regs
  low : Same s.mem u.mem
  high : ∀ a, guestWords ≤ a → u.mem a = before a

private theorem Agree.write {d x y : Nat} (h : Agree before pc s u)
    (edge : covers (mask pc.toNat ||| 2^d) (mask dst.toNat) = true) (same : x = y) :
    Agree before dst {s with regs := upd s.regs d x} {u with regs := upd u.regs d y} := by
  subst y
  refine ⟨Regs.restrict ?_ edge,h.low,h.high⟩
  intro a ha
  by_cases eq : a = d
  · simp only [upd,ite_eq_left eq]
  rw [Nat.testBit_or,Nat.testBit_two_pow_of_ne (Ne.symm eq),Bool.or_false] at ha
  simp only [upd,ite_eq_right eq,h.regs a ha]

private theorem basic {op : Basic} (h : Agree before pc s u) (safe : Safe guestWords (.basic op) s)
    (above : ∀ a b, Instr.basic op = .basic (.st a b) → 9999 < s.regs a)
    (ok : check pc.toNat (.basic op) = true) (lo : 0 ≤ pc) :
    Ordinary true (.basic op) u ∧ Agree before (pc+1) (execB op s) (execB op u) := by
  have fall : pc.toNat+1 = (pc+1).toNat := by omega
  cases op <;> simp only [check,Bool.and_eq_true,fall] at ok
  case li d v => exact ⟨⟨trivial,fun _ => trivial⟩,h.write ok rfl⟩
  case add d a b =>
    have sum : s.regs a + s.regs b = u.regs a + u.regs b := by rw [h.regs a ok.1.1,h.regs b ok.1.2]
    exact ⟨⟨trivial,fun _ => by rw [Safe,← sum]; exact safe⟩,h.write ok.2 sum⟩
  case sub d a b =>
    have sub : s.regs a - s.regs b = u.regs a - u.regs b := by rw [h.regs a ok.1.1,h.regs b ok.1.2]
    exact ⟨⟨trivial,fun _ => trivial⟩,h.write ok.2 sub⟩
  case ld d a =>
    have addr := h.regs a ok.1
    have read := (h.low _ safe).trans (congrArg u.mem addr)
    have bound : u.regs a < guestWords := by rw [← addr]; exact safe
    exact ⟨⟨trivial,fun _ => Nat.lt_trans bound (by decide)⟩,h.write ok.2 read⟩
  case st a b =>
    have addr := h.regs a ok.1.1
    have bound : u.regs a < guestWords := by rw [← addr]; exact safe
    refine ⟨⟨Nat.ne_of_gt (Nat.lt_of_lt_of_eq (above a b rfl) addr),
      fun _ => Nat.lt_trans bound (by decide)⟩,h.regs.restrict ok.2,?_,?_⟩
    · intro j hj
      simp only [execB,upd,addr,h.regs b ok.1.2,h.low j hj]
    · intro j hj
      simp only [execB,upd,ite_eq_right (show j ≠ u.regs a by omega),h.high j hj]
  all_goals contradiction

private theorem advance (h : Agree before pc s u) (get : fetch program.code pc = some i)
    (safe : Safe guestWords i s) (above : ∀ a b, i = .basic (.st a b) → 9999 < s.regs a) :
    Ordinary true i u ∧ (stepI i pc u).1 = (stepI i pc s).1 ∧
      Agree before (stepI i pc s).1 (stepI i pc s).2.1 (stepI i pc u).2.1 := by
  have ok := checked get
  have lo := (fetch_some get).1
  cases i with
  | basic op =>
    have both := basic h safe above ok lo
    exact ⟨both.1,rfl,both.2⟩
  | jmp d =>
    rw [check,Int.toNat_of_nonneg lo] at ok
    exact ⟨⟨trivial,fun _ => trivial⟩,rfl,h.regs.restrict ok,h.low,h.high⟩
  | bz r d =>
    simp only [check,Bool.and_eq_true,Int.toNat_of_nonneg lo] at ok
    simp only [stepI,h.regs r ok.1.1]
    refine ⟨⟨trivial,fun _ => trivial⟩,trivial,h.regs.restrict ?_,h.low,h.high⟩
    split
    · exact ok.2
    · rw [show (pc+1).toNat = pc.toNat+1 by omega]; exact ok.1.2

private theorem transfer (path : Steps program.code pc s dst t c)
    (safe : ReachableSafe program.code guestWords pc s) (high : High pc s)
    (h : Agree before pc s u) :
    ∃ v, Trace true program.code pc u dst v [] ∧ Agree before dst t v := by
  induction path generalizing u with
  | refl => exact ⟨_,.refl,h⟩
  | step get eq _ ih =>
    obtain ⟨above,there⟩ := SimdGuest.Address.step high get
    have next := advance h get (safe .refl get) above
    rw [eq] at next there
    obtain ⟨v,tail,post⟩ := ih (fun p f => safe (.step get eq p) f) there next.2.2
    exact ⟨v,.step get next.1 (by rw [next.2.1]; exact tail),post⟩

/-- Transport every reached row to a fresh bank. The lower arena agrees
with the first execution, while the upper half stays at the new input. -/
theorem fresh (path : Steps program.code 0 s dst t c)
    (safe : ReachableSafe program.code guestWords 0 s) (same : Same s.mem before) :
    ∃ v, Trace true program.code 0 ⟨fun _ => 0,before⟩ dst v [] ∧ Same t.mem v.mem ∧
      ∀ a, guestWords ≤ a → v.mem a = before a := by
  have init : Agree before 0 s ⟨fun _ => 0,before⟩ := by
    refine ⟨?_,same,fun _ _ => rfl⟩
    intro r hr
    change (0 : Nat).testBit r = true at hr
    simp at hr
  obtain ⟨v,tr,post⟩ := transfer path safe (SimdGuest.Address.initial _) init
  exact ⟨v,tr,post.low,post.high⟩

end FormLang.Stage2.HostedCompile.VectorCall.Bank
