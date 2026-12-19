import FormLang.Machine.Sites

/-! Static names are hints only, not evidence of mapped code or data. -/
namespace FormLang.Machine.ExecNames
open Proc BootElf

def byte (f : File) (p : Nat) := (f[p]?.getD 0).toNat
def half (f : File) (p : Nat) := byte f p + 256 * byte f (p+1)
def wide (f : File) (p : Nat) := word f p + 2^32 * word f (p+4)
def count (f : File) := half f 60
def shdr (f : File) (i : Nat) := wide f 40 + 64*i
def off (f : File) (s : Nat) := wide f (s+24)
def len (f : File) (s : Nat) := wide f (s+32)
def strings (f : File) (s : Nat) := shdr f (word f (s+40))

def headerOK (f : File) : Bool := decide (
  64 ≤ f.size ∧ word f 0 = 0x464c457f ∧ half f 4 = 0x102 ∧ byte f 6 = 1 ∧
  half f 16 = 2 ∧ half f 18 = 62 ∧ word f 20 = 1 ∧ half f 52 = 64 ∧
  half f 58 = 64 ∧ 64 ≤ wide f 40 ∧ count f < 0xff00 ∧ shdr f (count f) ≤ f.size)

def tables (f : File) := (List.range (count f)).filter fun i => word f (shdr f i + 4) == 2

def validTables (f : File) (i : Nat) : Bool :=
  let s := shdr f i
  let t := strings f s
  decide (0 < i ∧ i < count f ∧ s+64 ≤ f.size ∧ word f (s+4) = 2 ∧
    wide f (s+56) = 24 ∧ len f s ≥ 24 ∧ len f s % 24 = 0 ∧
    64 ≤ off f s ∧ off f s + len f s ≤ f.size ∧
    0 < word f (s+40) ∧ word f (s+40) < count f ∧ t+64 ≤ f.size ∧
    word f (t+4) = 3 ∧ 64 ≤ off f t ∧ 0 < len f t ∧ off f t + len f t ≤ f.size ∧
    byte f (off f t) = 0 ∧ byte f (off f t + len f t - 1) = 0)

def terminator (f : File) (p : Nat) : Nat → Nat
  | 0 => p
  | n+1 => if byte f p = 0 then p else terminator f (p+1) n

def cstring (f : File) (t k : Nat) : Option String :=
  let p := off f t + k
  let q := terminator f p (len f t - k)
  if p ≤ q ∧ q < off f t + len f t ∧ q < f.size ∧ byte f q = 0 ∧
      (f.extract p q).all (· != 0) = true then
    String.fromUTF8? ⟨f.extract p q⟩
  else none

def recordOK (f : File) (s p : Nat) : Bool :=
  let idx := half f (p+6)
  p+24 ≤ off f s + len f s && (idx < count f || idx == 0xfff1) &&
    (cstring f (strings f s) (word f p)).isSome

def entryAt (f : File) (s p : Nat) : Option (String × Nat) :=
  if 0 < half f (p+6) ∧ half f (p+6) < count f ∧ byte f (p+4) % 16 < 3 then
    (cstring f (strings f s) (word f p)).bind fun name =>
      if name = "" then none else some (name, wide f (p+8))
  else none

def positions (f : File) (s : Nat) :=
  (List.range (len f s / 24)).map fun j => off f s + 24*j

def read (f : File) : Except String (List (String × Nat)) :=
  if headerOK f then
    match tables f with
    | [i] =>
      let s := shdr f i
      if validTables f i && (positions f s).all (recordOK f s) then
        .ok ((positions f s).filterMap (entryAt f s))
      else .error "invalid static symbol or string table"
    | _ => .error "expected one static symbol table"
  else .error "invalid ELF64 executable section header"

def resolve (xs : List (String × Nat)) (name : String) : Option Nat :=
  match xs.lookup name with
  | none => none
  | some a => if xs.all (fun x => x.1 != name || x.2 == a) then some a else none

theorem resolve_sound {xs name a} (h : resolve xs name = some a) :
    (name,a) ∈ xs ∧ ∀ b, (name,b) ∈ xs → b = a := by
  unfold resolve at h
  split at h <;> try contradiction
  rename_i b hb
  split at h <;> try contradiction
  rename_i hall
  cases h
  constructor
  · obtain ⟨l,r,e,_⟩ := List.lookup_eq_some_iff.mp hb
    simp [e]
  · intro c hc
    simpa using List.all_eq_true.mp hall _ hc

theorem read_sound {f xs name a} (h : read f = .ok xs) (hm : (name,a) ∈ xs) :
    headerOK f = true ∧ ∃ i j q : Nat,
      let s := shdr f i
      let t := strings f s
      let p := off f s + 24*j
      let start := off f t + word f p
      tables f = [i] ∧ validTables f i = true ∧ j < len f s / 24 ∧
      p+24 ≤ off f s + len f s ∧ p+24 ≤ f.size ∧
      0 < half f (p+6) ∧ half f (p+6) < count f ∧ a = wide f (p+8) ∧
      start ≤ q ∧ q < off f t + len f t ∧ q < f.size ∧ byte f q = 0 ∧
      (f.extract start q).all (· != 0) = true ∧
      String.fromUTF8? ⟨f.extract start q⟩ = some name := by
  unfold read at h
  split at h
  rotate_left
  · cases h
  refine ⟨by assumption, ?_⟩
  split at h
  rotate_left
  · cases h
  rename_i i hi
  dsimp only at h
  split at h
  rotate_left
  · cases h
  rename_i ok
  cases h
  obtain ⟨ht,ha⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨p,hp,he⟩ := List.mem_filterMap.mp hm
  have hr := List.all_eq_true.mp ha p hp
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hp
  simp only [recordOK, Bool.and_eq_true, decide_eq_true_eq] at hr
  unfold validTables at ht
  have bound := of_decide_eq_true ht
  unfold entryAt at he
  split at he
  rotate_left
  · cases he
  rename_i hd
  obtain ⟨n,hn,hv⟩ := Option.bind_eq_some_iff.mp he
  split at hv
  · cases hv
  cases hv
  unfold cstring at hn
  dsimp only at hn
  split at hn
  rotate_left
  · cases hn
  rename_i hc
  exact ⟨i,j,_,hi,ht,List.mem_range.mp hj,hr.1.1,
    Nat.le_trans hr.1.1 bound.2.2.2.2.2.2.2.2.1,hd.1,hd.2.1,rfl,
    hc.1,hc.2.1,hc.2.2.1,hc.2.2.2.1,hc.2.2.2.2,hn⟩

end FormLang.Machine.ExecNames
