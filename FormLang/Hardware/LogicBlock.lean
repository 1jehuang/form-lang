import FormLang.Hardware.Avx2Logic
import FormLang.Surface

/-! Straight-line AVX2 register logic. An artifact ends exactly at the
block boundary. Reject (do not skip) every unsupported or truncated byte.
Fetch mapping and ISA/OS availability are external preconditions. -/
namespace FormLang.Hardware.LogicBlock
open Avx2Logic RegisterFile

abbrev Bytes := List UInt8

private def push : Option Op → Option (List Op) → Option (List Op)
  | some op, some ops => some (op :: ops)
  | _, _ => none

def parse : Bytes → Option (List Op)
  | [] => some []
  | a :: b :: c :: d :: rest =>
    if a == 0xc4 then
      match rest with
      | [] => none
      | e :: tail => push (decode [a,b,c,d,e]) (parse tail)
    else push (decode [a,b,c,d]) (parse rest)
  | [_] | [_,_] | [_,_,_] => none

def assemble (ops : List Op) := ops.flatMap encode

private theorem prepend (o : Op) (bs : Bytes) :
    parse (encode o ++ bs) = List.cons o <$> parse bs := by
  have h := roundtrip o
  unfold encode at h ⊢
  split at h <;> rename_i test <;>
    simp only [test, ↓reduceIte, encode3, List.cons_append, List.nil_append] at h ⊢ <;>
    rw [parse.eq_def] <;> simp [h] <;>
    cases parse bs <;> rfl

theorem roundtrip_block (ops : List Op) : parse (assemble ops) = some ops := by
  induction ops with
  | nil => rfl
  | cons o ops ih =>
    change parse (encode o ++ assemble ops) = _
    rw [prepend, ih]; rfl

/-- This also bounds noncanonical encodings that use a redundant VEX3 byte. -/
theorem length_floor (bs : Bytes) (ops : List Op) (ok : parse bs = some ops) :
    4 * ops.length ≤ bs.length := by
  induction bs using parse.induct generalizing ops with
  | case1 => simp [parse] at ok; subst ops; decide
  | case2 => simp_all [parse]
  | case3 a b c d h e tail ih =>
    rw [parse, ite_eq_left h] at ok
    cases hd : decode [a,b,c,d,e] <;> cases hp : parse tail <;> simp [hd,hp,push] at ok
    subst ops; have := ih _ hp; simp; omega
  | case4 a b c d rest h ih =>
    rw [parse.eq_def] at ok
    simp only [h] at ok
    cases hd : decode [a,b,c,d] <;> cases hp : parse rest <;> simp [hd,hp,push] at ok
    subst ops; have := ih _ hp; simp; omega
  | case5 => simp_all [parse]
  | case6 => simp_all [parse]
  | case7 => simp_all [parse]

def run (f : Features) (bs : Bytes) (s : Vectors) : Option Vectors :=
  if enabled f then (parse bs).map (fun ops => ops.foldl effect s) else none

theorem run_assembled (f : Features) (hf : enabled f) (ops : List Op) (s : Vectors) :
    run f (assemble ops) s = some (ops.foldl effect s) := by
  simp [run,hf,roundtrip_block]

inductive Resource where | instructions | bytes deriving DecidableEq

def counts (i b : Nat) : Cost Resource := ⟨fun | .instructions => i | .bytes => b⟩

def price (ops : List Op) := counts ops.length (assemble ops).length

/-- The function emits a block; conditions can inspect the existing output
buffer, not the future runtime inputs. Prices describe emitted code. -/
abbrev iface : Iface Resource where
  Op := Op
  St := List Op
  step o prev := (prev ++ [o], price [o])

def emits (ok : List Op → Prop) (prev next : List Op) : Prop :=
  ∃ ops, next = prev ++ ops ∧ ok ops

def emit : List Op → Prog Op (List Op)
  | [] => .skip
  | o :: os => .seq (.op o) (emit os)

private theorem empty_price : (0 : Cost Resource) = price [] := by
  apply Cost.ext; funext r; cases r <;> rfl

private theorem add_price (xs ys : List Op) : price (xs ++ ys) = price xs + price ys := by
  apply Cost.ext; funext r; cases r <;> simp [price, counts, assemble]

theorem emit_spec (ops prev : List Op) :
    post iface (emit ops) prev = prev ++ ops ∧ cost iface (emit ops) prev = price ops := by
  induction ops generalizing prev with
  | nil => simp [emit, post, cost, exec]; exact empty_price
  | cons o os ih =>
    rw [emit, post_seq, cost_seq, (ih _).1, (ih _).2]
    exact ⟨List.append_assoc prev [o] os, (add_price [o] os).symm⟩

private def Accounts (prev next : List Op) (c : Cost Resource) : Prop :=
  ∃ ops, next = prev ++ ops ∧ c = price ops

private theorem compose {s t u a b} (left : Accounts s t a) (right : Accounts t u b) :
    Accounts s u (a+b) := by
  obtain ⟨xs,rfl,rfl⟩ := left
  obtain ⟨ys,rfl,rfl⟩ := right
  exact ⟨xs ++ ys, List.append_assoc .., (add_price ..).symm⟩

private theorem accounting (p : Prog Op (List Op)) (s : List Op) :
    Accounts s (post iface p s) (cost iface p s) := by
  induction p generalizing s with
  | skip => exact ⟨[], (List.append_nil _).symm, empty_price⟩
  | op o => exact ⟨[o],rfl,rfl⟩
  | seq p q a b => exact compose (a s) (b _)
  | ite c p q a b =>
    simp only [post,cost,exec] at *
    split
    · exact a s
    · exact b s
  | rep n p ih =>
    induction n generalizing s with
    | zero => exact ⟨[], (List.append_nil _).symm, empty_price⟩
    | succ n step => exact compose (ih s) (step _)

/-- Lift a lower bound for *all* correct logic blocks to all Form generators. -/
def certify (ok : List Op → Prop) (ops : List Op) (good : ok ops)
    (floor : ∀ other, ok other → price ops ≤ price other) : Fn iface .full where
  body := emit ops
  spec := emits ok
  costFn _ := price ops
  lowerBound _ := price ops
  spec_ok s := ⟨ops, (emit_spec ops s).1, good⟩
  cost_exact s := (emit_spec ops s).2
  lb_valid := by
    intro p hp s
    obtain ⟨xs, h, hx⟩ := hp s
    obtain ⟨ys, h', hy⟩ := accounting p s
    have eq := List.append_cancel_left (h.symm.trans h')
    rw [hy, ← eq]
    exact floor xs hx
  certificate := fun _ _ => rfl

end FormLang.Hardware.LogicBlock
