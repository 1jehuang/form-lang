import FormLang.Stage2.RegisterGuestExprCapacity

/-!
# Frames for partial reductions at `atom`

`Delta` counts tokens, not bytes, and rows, not words. Its stack floor is
local to a reduction. In particular a nested operand must preserve the
three cells that were pushed by its parent, even if it pushes other frames.
-/
namespace FormLang.Stage2.RegisterGuest.ExprExec
open Isa SelfHost SelfHost.Stage1
open NamedParse (Names Row Token)
open NamedControl (MarkedRow erase)

/-- The operand parser never branches on the gap bit. Keep exactly the
observations it does make, including the separate literal payload. -/
def Text (d : Dict) (m : Nat → Nat) (p : Nat) : Row → Prop
  | [] => True
  | t :: ts => m p = tag d t ∧ (∀ v, t = .lit v → m (p+2) = v) ∧ Text d m (p+3) ts

variable {d : Dict} {ns vs : Names} {m m' : Nat → Nat} {p : Nat} {xs ys : Row}
  {s t u : St} {a b k n : Nat} {bs cs : List Basic}

theorem Text.ofTape {ts : MarkedRow} (h : Tape d m p ts) : Text d m p (erase ts) := by
  induction ts generalizing p with
  | nil => trivial
  | cons t ts ih => exact ⟨h.1.code, h.1.data, ih h.2⟩

theorem Text.append : Text d m p (xs ++ ys) ↔ Text d m p xs ∧ Text d m (p+3*xs.length) ys := by
  induction xs generalizing p with
  | nil => simp [Text]
  | cons t ts ih =>
    rw [List.cons_append,Text,Text,ih,List.length_cons,and_assoc,and_assoc]
    rw [show p+3+3*ts.length = p+3*(ts.length+1) by omega]

theorem Text.frame (h : Text d m p xs) (same : ∀ i, p ≤ i → m' i = m i) : Text d m' p xs := by
  induction xs generalizing p with
  | nil => trivial
  | cons t ts ih =>
    exact ⟨(same _ (by omega)).trans h.1, fun v hv => (same _ (by omega)).trans (h.2.1 v hv),
      ih h.2.2 (fun i lo => same i (by omega))⟩

/-- The lower bounds separate stack, output and input. The upper bound
on the output is checked separately, for each remaining suffix of code. -/
structure Env (d : Dict) (ns vs : Names) (s : St) : Prop where
  sym : Symbols d ns vs s.mem
  lo : 1500000 ≤ s.regs R.p
  pc : 10000 ≤ s.regs R.pc

abbrev Free (r : Fin 23) := r ∉ [R.p,R.pc,R.tmp,R.sp,R.left,R.op,R.item,R.dst]

structure Delta (s t : St) (floor n : Nat) (bs : List Basic) : Prop where
  p : t.regs R.p = s.regs R.p + 3*n
  pc : t.regs R.pc = s.regs R.pc + 4*bs.length
  regs : ∀ r, Free r → t.regs r = s.regs r
  code : At t.mem (s.regs R.pc) (assemble (bs.map Instr.basic))
  same : ∀ i, (i < floor ∨ 5248 ≤ i) → (i < s.regs R.pc ∨ t.regs R.pc ≤ i) → t.mem i = s.mem i

namespace Delta

theorem plain (p : t.regs R.p = s.regs R.p + 3*n) (pc : t.regs R.pc = s.regs R.pc)
    (regs : ∀ r, Free r → t.regs r = s.regs r) (mem : t.mem = s.mem) : Delta s t a n [] :=
  ⟨p, pc, regs, At_nil _ _, fun _ _ _ => congrFun mem _⟩

theorem mode (h : Delta s t a n bs) : t.regs R.mode = s.regs R.mode := h.regs _ (by decide)
theorem target (h : Delta s t a n bs) : t.regs R.target = s.regs R.target := h.regs _ (by decide)
theorem start (h : Delta s t a n bs) : t.regs R.start = s.regs R.start := h.regs _ (by decide)

theorem weaken (h : Delta s t a n bs) (le : b ≤ a) : Delta s t b n bs :=
  { h with same := fun i away => h.same i (by omega) }

theorem append (pre : Delta s t a n bs) (post : Delta t u a k cs)
    (lo : 10000 ≤ s.regs R.pc) : Delta s u a (n+k) (bs ++ cs) := by
  have p := pre.p
  have pc := pre.pc
  have last := post.pc
  refine ⟨by rw [post.p]; omega, by rw [List.length_append]; omega,
    fun r hr => (post.regs _ hr).trans (pre.regs _ hr), ?_, ?_⟩
  · rw [List.map_append,assemble,List.flatMap_append,At_append,← assemble,assemble_length,
      List.length_map,← pc]
    refine ⟨At_frame pre.code ?_, post.code⟩
    intro i low high
    rw [assemble_length,List.length_map] at high
    exact post.same i (.inr (by omega)) (.inl (by omega))
  · intro i stack away
    exact (post.same i stack (by omega)).trans (pre.same i stack (by omega))

theorem thenPlain (pre : Delta s t a n bs) (post : Delta t u a k [])
    (lo : 10000 ≤ s.regs R.pc) : Delta s u a (n+k) bs := by
  simpa only [List.append_nil] using pre.append post lo

theorem high (h : Delta s t a n bs) (room : t.regs R.pc < 75672) :
    ∀ i, 1500000 ≤ i → t.mem i = s.mem i := by
  intro i low
  exact h.same _ (.inr (by omega)) (.inr (by omega))

theorem env (h : Delta s t a n bs) (start : Env d ns vs s) (room : t.regs R.pc < 75672) :
    Env d ns vs t := by
  refine ⟨start.sym.frame (fun i lo _ => h.high room _ (by omega)), ?_, ?_⟩
  · rw [h.p]; exact Nat.le_trans start.lo (Nat.le_add_right _ _)
  · rw [h.pc]; exact Nat.le_trans start.pc (Nat.le_add_right _ _)

theorem text (h : Delta s t a n bs) (lo : 1500000 ≤ s.regs R.p) (room : t.regs R.pc < 75672)
    (tape : Text d s.mem (s.regs R.p + 3*n) xs) : Text d t.mem (t.regs R.p) xs := by
  rw [h.p]
  exact tape.frame fun i low => h.high room _ (by omega)

theorem look (h : Delta s t a n bs) (lo : 1500000 ≤ s.regs R.p) (room : t.regs R.pc < 75672) :
    t.mem (t.regs R.p) = s.mem (s.regs R.p + 3*n) := by
  rw [h.p]; exact h.high room _ (by omega)

end Delta

/-- Only this conjunction can redirect `write_value`, tested in the
caller frame (in particular, *after* the pop in the load case). -/
structure Select (s : St) (n base dest : Nat) (bind : Bool) : Prop where
  test : bind = true ↔ s.regs R.mode = 0 ∧ s.regs R.sp = 5200 ∧ s.regs R.op = 0 ∧
    s.mem (s.regs R.p + 3*n) = 10
  destEq : (if bind then s.regs R.target else base) = dest

variable {base dest : Nat} {bind : Bool}

theorem Select.here (sel : Select s n base dest bind) (out : Delta s t a n bs)
    (lo : 1500000 ≤ s.regs R.p) (room : t.regs R.pc < 75672)
    (sp : t.regs R.sp = s.regs R.sp) (op : t.regs R.op = s.regs R.op) :
    Select t 0 base dest bind := by
  refine ⟨?_, ?_⟩
  · rw [out.mode,sp,op,Nat.mul_zero,Nat.add_zero,out.look lo room]; exact sel.test
  · rw [out.target]; exact sel.destEq

theorem Select.internal (why : s.regs R.sp ≠ 5200 ∨ s.regs R.op ≠ 0 ∨
    s.mem (s.regs R.p + 3*n) ≠ 10) : Select s n base base false := by
  refine ⟨⟨by intro h; contradiction, ?_⟩, rfl⟩
  rintro ⟨_,sp,op,lf⟩
  rcases why with h | h | h
  · exact False.elim (h sp)
  · exact False.elim (h op)
  · exact False.elim (h lf)

/-- The pending arithmetic is live across a right operand. A first
operand has no pending operation, so its old left register is dead. -/
structure Reduced (s t : St) (n : Nat) (bs : List Basic) (src next : Nat) : Prop
    extends Delta s t (s.regs R.sp) n bs where
  sp : t.regs R.sp = s.regs R.sp
  op : t.regs R.op = s.regs R.op
  dst : t.regs R.dst = s.regs R.dst
  left : s.regs R.op ≠ 0 → t.regs R.left = s.regs R.left
  item : t.regs R.item = src
  tmp : t.regs R.tmp = next

/-- A computed result visits `write_value` whereas a bare name never does. -/
def written (bind : Bool) := if bind then B.next_line else B.combine

def endAt (bind : Bool) (held : Nat) := if held = 0 then B.combine else written bind

theorem internalEnd (held : Nat) : endAt false held = B.combine := by
  unfold endAt; split <;> rfl

end FormLang.Stage2.RegisterGuest.ExprExec
