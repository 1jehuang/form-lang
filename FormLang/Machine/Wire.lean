import FormLang.Machine.RVPhysical

namespace FormLang.Machine.Wire
open Isa

/-- Low byte first, without a header or alignment bytes. -/
def le : Nat → Nat → List UInt8
  | 0, _ => []
  | n+1, x => UInt8.ofNat x :: le n (x / 256)

def value : List UInt8 → Nat
  | [] => 0
  | b :: bs => b.toNat + 256 * value bs

theorem value_le (n x : Nat) (h : x < 256 ^ n) : value (le n x) = x := by
  induction n generalizing x with
  | zero => simp at h; simp [le, value, h]
  | succ n ih =>
    rw [Nat.pow_succ] at h
    rw [le, value, ih _ ((Nat.div_lt_iff_lt_mul (by decide)).mpr h)]
    exact Nat.mod_add_div x 256

theorem le_value (bs : List UInt8) :
    le bs.length (value bs) = bs ∧ value bs < 256 ^ bs.length := by
  induction bs with
  | nil => decide
  | cons b bs ih =>
    have hb := b.toNat_lt
    rw [List.length_cons, value, le, Nat.pow_succ]
    have hd : (b.toNat + 256 * value bs) / 256 = value bs := by omega
    have hm : UInt8.ofNat (b.toNat + 256 * value bs) = b := by
      apply UInt8.toNat_inj.mp
      change (b.toNat + 256 * value bs) % 256 = b.toNat
      omega
    rw [hd, hm, ih.1]
    exact ⟨rfl, by omega⟩

def words : List UInt8 → Option (List Nat)
  | [] => some []
  | a::b::c::d::e::f::g::h::xs => (words xs).map (value [a,b,c,d,e,f,g,h] :: ·)
  | _ => none

def Fits (ws : List Nat) := ∀ w ∈ ws, w < 256 ^ 8

def encode (p : List Instr) := ((assemble p).flatMap (le 8)).toArray

/-- The scalar ISA decoder alone tolerates arbitrary unused operands and
noncanonical signs. Require exact row equality before admitting its result. -/
def decode (f : Array UInt8) : Option (List Instr) := do
  let ws ← words f.toList
  let p ← decodeAll ws
  if assemble p = ws then some p else none

theorem words_sound {bs ws} (ok : words bs = some ws) :
    Fits ws ∧ ws.flatMap (le 8) = bs := by
  induction bs using words.induct generalizing ws with
  | case1 => simp [words] at ok; subst ws; simp [Fits]
  | case2 a b c d e f g h xs ih =>
    rw [words, Option.map_eq_some_iff] at ok
    obtain ⟨ys, hy, rfl⟩ := ok
    obtain ⟨fits, inv⟩ := ih hy
    obtain ⟨head, bound⟩ := le_value [a,b,c,d,e,f,g,h]
    change le 8 _ = _ at head
    constructor
    · exact List.forall_mem_cons.mpr ⟨bound, fits⟩
    · rw [List.flatMap_cons, head, inv]; rfl
  | _ => simp [words] at ok

theorem words_complete {ws} (fits : Fits ws) : words (ws.flatMap (le 8)) = some ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    obtain ⟨hw, ht⟩ := List.forall_mem_cons.mp fits
    change (words (ws.flatMap (le 8))).map (value (le 8 w) :: ·) = _
    rw [ih ht, value_le _ _ hw]; rfl

theorem decode_encode {p} (fits : Fits (assemble p)) : decode (encode p) = some p := by
  simp [decode, encode, words_complete fits, decode_assemble]

theorem decode_iff {f p} : decode f = some p ↔ Fits (assemble p) ∧ encode p = f := by
  constructor
  · intro ok
    simp only [decode, bind, Option.bind_eq_some_iff] at ok
    obtain ⟨ws, hw, q, _, h⟩ := ok
    split at h <;> simp_all only [Option.some.injEq, reduceCtorEq]
    subst q
    subst ws
    obtain ⟨fits, inv⟩ := words_sound hw
    exact ⟨fits, by simp [encode, inv]⟩
  · rintro ⟨fits, rfl⟩; exact decode_encode fits

theorem encode_injective {p q} (hp : Fits (assemble p)) (hq : Fits (assemble q))
    (eq : encode p = encode q) : p = q := by
  have h := decode_encode hp
  rw [eq, decode_encode hq] at h
  exact Option.some.inj h.symm

theorem decode_size {f p} (ok : decode f = some p) : f.size = 32 * p.length := by
  rw [← (decode_iff.mp ok).2]
  clear ok
  induction p with
  | nil => rfl
  | cons i p ih =>
    obtain ⟨a,b,c,d,h⟩ := encode_eq i
    have len (w : Nat) : (le 8 w).length = 8 := rfl
    simp only [encode, assemble, List.size_toArray, List.flatMap_cons, h,
      List.flatMap_append, List.flatMap_nil, List.length_append, len,
      List.length_nil, List.length_cons] at ih ⊢
    omega

-- Maximum literal fixture from NamedParse, followed by malformed controls.
example : decode #[0,0,0,0,0,0,0,0, 0,0,0,0,0,0,0,0,
    255,255,255,255,255,255,255,255, 0,0,0,0,0,0,0,0] =
    some [.basic (.li 0 18446744073709551615)] := by rfl

example : decode (([10,0,0,0].flatMap (le 8)).toArray) = none := by rfl
example : decode (([0,0,1,1].flatMap (le 8)).toArray) = none := by rfl
example : decode (([7,1,0,0].flatMap (le 8)).toArray) = none := by rfl
example : decode (([5,0,0,0].flatMap (le 8) ++ [0]).toArray) = none := by rfl

end FormLang.Machine.Wire
