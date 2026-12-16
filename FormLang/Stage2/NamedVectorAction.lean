import FormLang.Stage2.NamedVectorNames
import FormLang.Stage2.NamedControlLex
import FormLang.Simd

/-!
# Vector statements and their exact token spelling

A right side is a single vector operation, not a recursive SIMD expression.
Only an address has scalar expression syntax. Both scalar and vector names
are resolved here, before code generation. The gap bit matters inside a
shift, but not before its first punctuation byte or either operand.
-/
namespace FormLang.Stage2.NamedVector
open NamedParse NamedScalar
open NamedControl (MarkedRow gap erase)
open Simd (Bin)

inductive Rhs (n m : Nat) where
  | mov (a : Fin m)
  | complement (a : Fin m)
  | reg (a : Fin n)
  | lit (v : Fin (2^64))
  | load (addr : Expr n true)
  | bin (f : Bin) (a b : Fin m)

inductive Action (n m : Nat) where
  | assign (d : Fin m) (rhs : Rhs n m)
  | store (addr : Expr n true) (a : Fin m)

def signs : Bin → Row
  | .add => [.sym 43] | .sub => [.sym 45] | .mul => [.sym 42]
  | .band => [.sym 38] | .bor => [.sym 124] | .bxor => [.sym 94]
  | .shl => [.sym 60, .sym 60] | .shr => [.sym 62, .sym 62]

def address (ns : Names) (a : Expr ns.length true) : Row :=
  expression ns (b := true) (.load a)

def rhsTokens (ns vs : Names) : Rhs ns.length vs.length → Row
  | .mov a => [.name (vs.get a)]
  | .complement a => [.sym 126, .name (vs.get a)]
  | .reg a => [.name (ns.get a)]
  | .lit v => [.lit v.val]
  | .load a => address ns a
  | .bin f a b => .name (vs.get a) :: (signs f ++ [.name (vs.get b)])

def tokens (ns vs : Names) : Action ns.length vs.length → Row
  | .assign d rhs => .name (vs.get d) :: .sym 61 :: rhsTokens ns vs rhs
  | .store addr a => address ns addr ++ [.sym 61, .name (vs.get a)]

variable {n m : Nat} {ns vs : Names}

private def readBin : Row → Option Bin
  | [.sym 43] => some .add | [.sym 45] => some .sub | [.sym 42] => some .mul
  | [.sym 38] => some .band | [.sym 124] => some .bor | [.sym 94] => some .bxor
  | [.sym 60, .sym 60] => some .shl | [.sym 62, .sym 62] => some .shr
  | _ => none

private theorem readBin_iff (ts : Row) (f : Bin) : readBin ts = some f ↔ ts = signs f := by
  constructor
  · unfold readBin; split <;> intro h <;> cases h <;> rfl
  · rintro rfl; cases f <;> rfl

private def second (vs : Names) (ts : Row) : Option (Bin × Fin vs.length) :=
  match ts.reverse with
  | .name x :: rest => (readBin rest.reverse).bind fun f => (resolve vs x).map (f, ·)
  | _ => none

private theorem second_iff (unique : vs.Nodup) (ts : Row) (f : Bin) (b : Fin vs.length) :
    second vs ts = some (f, b) ↔ ts = signs f ++ [.name (vs.get b)] := by
  constructor
  · intro h
    unfold second at h
    split at h
    · rename_i eq
      obtain ⟨op, ok, more⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨i, hit, pair⟩ := Option.map_eq_some_iff.mp more
      cases pair
      rw [← (readBin_iff _ _).mp ok, ← (resolve_iff unique _ _).mp hit, ← List.reverse_inj, eq]
      simp
    · contradiction
  · rintro rfl
    simp [second, -List.get_eq_getElem, (readBin_iff _ f).mpr rfl, (resolve_iff unique _ b).mpr rfl]

/-- The outer brackets select the transfer mode. They do not generate a
scalar load or consume a stack frame. -/
private def readAddress (ns : Names) (ts : Row) : Option (Expr ns.length true) :=
  (readExpr ns ts).bind fun e => match e with
    | .load a => some a
    | _ => none

private theorem address_iff (unique : ns.Nodup) (ts : Row) (a : Expr ns.length true) :
    readAddress ns ts = some a ↔ ts = address ns a := by
  constructor
  · intro h
    obtain ⟨e, ok, hit⟩ := Option.bind_eq_some_iff.mp h
    cases e <;> try contradiction
    cases hit
    exact (readExpr_iff unique _ _).mp ok
  · rintro rfl
    rw [readAddress, address, (readExpr_iff unique _ _).mpr rfl]; rfl

private def readRhs (ns vs : Names) (ts : Row) : Option (Rhs ns.length vs.length) :=
  match ts with
  | .name x :: rest =>
    match resolve vs x with
    | none => if rest = [] then (resolve ns x).map Rhs.reg else none
    | some a => if rest = [] then some (.mov a)
                else (second vs rest).map fun (op, b) => .bin op a b
  | [.lit k] => if h : k < 2^64 then some (.lit ⟨k, h⟩) else none
  | [.sym 126, .name x] => (resolve vs x).map Rhs.complement
  | .sym 91 :: _ => (readAddress ns ts).map Rhs.load
  | _ => none

private theorem readRhs_sound (ok : Declared ns vs) {ts : Row} {rhs : Rhs ns.length vs.length}
    (h : readRhs ns vs ts = some rhs) : ts = rhsTokens ns vs rhs := by
  unfold readRhs at h
  split at h
  · split at h
    · split at h
      · rename_i empty
        obtain ⟨i, hit, rfl⟩ := Option.map_eq_some_iff.mp h
        rw [empty, (resolve_iff ok.scalars.1 _ _).mp hit]; rfl
      · contradiction
    · rename_i hit
      rw [(resolve_iff ok.bank.1 _ _).mp hit]
      split at h
      · rename_i empty; cases h; rw [empty]; rfl
      · obtain ⟨⟨op, b⟩, read, rfl⟩ := Option.map_eq_some_iff.mp h
        rw [(second_iff ok.bank.1 _ _ _).mp read]; rfl
  · split at h
    · cases h; rfl
    · contradiction
  · obtain ⟨i, hit, rfl⟩ := Option.map_eq_some_iff.mp h
    rw [(resolve_iff ok.bank.1 _ _).mp hit]; rfl
  · obtain ⟨a, hit, rfl⟩ := Option.map_eq_some_iff.mp h
    exact (address_iff ok.scalars.1 _ _).mp hit
  · contradiction

private theorem readRhs_tokens (ok : Declared ns vs) (rhs : Rhs ns.length vs.length) :
    readRhs ns vs (rhsTokens ns vs rhs) = some rhs := by
  have hit (i : Fin vs.length) := (resolve_iff ok.bank.1 _ i).mpr rfl
  cases rhs with
  | mov a | complement a => simp [readRhs, rhsTokens, -List.get_eq_getElem, hit]
  | reg i =>
    have miss : ns.get i ∉ vs := fun h => (ok.bank.2.2 _ h).2 (List.get_mem _ _)
    simp [readRhs, rhsTokens, -List.get_eq_getElem, (resolve_none _ _).mpr miss,
      (resolve_iff ok.scalars.1 _ i).mpr rfl]
  | lit k => simp [readRhs, rhsTokens, k.isLt]
  | load a =>
    change (readAddress ns (address ns a)).map Rhs.load = _
    rw [(address_iff ok.scalars.1 _ _).mpr rfl]; rfl
  | bin f a b => simp [readRhs, rhsTokens, -List.get_eq_getElem, hit, (second_iff ok.bank.1 _ f b).mpr rfl]

private def readStore (ns vs : Names) (ts : Row) : Option (Action ns.length vs.length) :=
  match ts.reverse with
  | .name x :: .sym 61 :: rest => (readAddress ns rest.reverse).bind fun addr =>
      (resolve vs x).map (Action.store addr)
  | _ => none

def readTokens (ns vs : Names) (ts : Row) : Option (Action ns.length vs.length) :=
  match ts with
  | .name x :: .sym 61 :: rest => (resolve vs x).bind fun d =>
      (readRhs ns vs rest).map (Action.assign d)
  | .sym 91 :: _ => readStore ns vs ts
  | _ => none

theorem readTokens_iff (ok : Declared ns vs) (ts : Row) (a : Action ns.length vs.length) :
    readTokens ns vs ts = some a ↔ ts = tokens ns vs a := by
  constructor
  · intro h
    unfold readTokens at h
    split at h
    · obtain ⟨i, hit, more⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨rhs, read, rfl⟩ := Option.map_eq_some_iff.mp more
      rw [(resolve_iff ok.bank.1 _ _).mp hit, readRhs_sound ok read]; rfl
    · unfold readStore at h
      split at h
      · rename_i eq
        obtain ⟨addr, read, more⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨i, hit, rfl⟩ := Option.map_eq_some_iff.mp more
        rw [tokens, ← (address_iff ok.scalars.1 _ _).mp read, ← (resolve_iff ok.bank.1 _ _).mp hit,
          ← List.reverse_inj, eq]; simp
      · contradiction
    · contradiction
  · rintro rfl
    cases a with
    | assign d rhs =>
      simp [tokens, readTokens, -List.get_eq_getElem, (resolve_iff ok.bank.1 _ d).mpr rfl, readRhs_tokens ok]
    | store addr i =>
      change readStore ns vs (address ns addr ++ [.sym 61, .name (vs.get i)]) = _
      simp [readStore, -List.get_eq_getElem, (address_iff ok.scalars.1 _ addr).mpr rfl,
        (resolve_iff ok.bank.1 _ i).mpr rfl]

/-- In `d = a << b` and `d = a >> b` token 4 (zero-based) must be tight. -/
def Action.shift : Action n m → Bool
  | .assign _ (.bin .shl ..) | .assign _ (.bin .shr ..) => true
  | _ => false

def Spells (ns vs : Names) (ts : MarkedRow) (a : Action ns.length vs.length) : Prop :=
  erase ts = tokens ns vs a ∧ gap ts = false ∧ (a.shift = true → gap (ts.drop 4) = false)

def readAction (ns vs : Names) (ts : MarkedRow) : Option (Action ns.length vs.length) :=
  (readTokens ns vs (erase ts)).filter fun a => !gap ts && !(a.shift && gap (ts.drop 4))

theorem readAction_iff (ok : Declared ns vs) (ts : MarkedRow) (a : Action ns.length vs.length) :
    readAction ns vs ts = some a ↔ Spells ns vs ts a := by
  rw [readAction, Option.filter_eq_some_iff, readTokens_iff ok, Spells]
  cases a.shift <;> simp

theorem readAction_reject (ok : Declared ns vs) (ts : MarkedRow) :
    readAction ns vs ts = none ↔ ¬∃ a, Spells ns vs ts a := by
  simp [Option.eq_none_iff_forall_ne_some, readAction_iff ok]

end FormLang.Stage2.NamedVector
