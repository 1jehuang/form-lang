import FormLang.Stage2.LinuxPackDigits

/-! A word-preserving, non-aliasing physical layout for the observed
buffers. Only translated *accesses* need hits. `Patch` describes both the
physical word frame and the byte frame inside partially written qwords.
It does not require pre-zeroed destinations. -/
namespace FormLang.Stage2.LinuxPack
open Backend.X64 (XSt cell putB_lt)
open Backend.Rv64 (le)
open Isa (getB putB)
open Artifact (Bytes)
open HostPacking (Width)

/-- `phys` is applied only to aligned virtual byte addresses. It need not
preserve order or adjacency across pages. Unobserved cells may be assigned
arbitrary distinct names, independent of whether they are mapped. -/
structure Layout where
  phys : Nat → Nat
  aligned : ∀ a, phys (cell a) % 8 = 0
  distinct : ∀ {a b}, phys (cell a) = phys (cell b) → cell a = cell b

def Layout.ptr (p : Layout) (a : Nat) := p.phys (cell a) + a%8

@[simp] theorem Layout.offset (p : Layout) (a : Nat) : p.ptr a % 8 = a%8 := by
  rw [Layout.ptr,Nat.add_mod,p.aligned]; simp

@[simp] theorem Layout.base (p : Layout) (a : Nat) : cell (p.ptr a) = p.phys (cell a) := by
  rw [cell,Layout.offset,Layout.ptr,Nat.add_sub_cancel]

def byte (p : Layout) (x : XSt) (a : Nat) := digit (x.m.mem (p.phys (cell a))) (a%8)

def Holds (p : Layout) (x : XSt) (a : Nat) (bs : Bytes) : Prop :=
  ∀ i b, bs[i]? = some b → byte p x (a+i) = b

variable {p : Layout} {x y z : XSt} {a k v : Nat} {bs cs : Bytes}

theorem Holds.nil (p x a) : Holds p x a [] := by simp [Holds]

theorem Holds.append : Holds p x a (bs ++ cs) ↔
    Holds p x a bs ∧ Holds p x (a+bs.length) cs := by
  constructor
  · intro h
    constructor
    · intro i b hi
      apply h
      rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hi).choose,hi]
    · intro i b hi
      rw [Nat.add_assoc]
      apply h
      rw [List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,hi]
  · rintro ⟨l,r⟩ i b hi
    by_cases lt : i < bs.length
    · rw [List.getElem?_append_left lt] at hi
      exact l i b hi
    · rw [List.getElem?_append_right (by omega)] at hi
      rw [show a+i = a+bs.length+(i-bs.length) by omega]
      exact r _ b hi

theorem Holds.unique (h : Holds p x a bs) (g : Holds p x a cs) (len : bs.length = cs.length) :
    bs = cs := by
  apply List.ext_getElem len
  intro i hi hj
  exact (h _ _ (List.getElem?_eq_getElem hi)).symm.trans (g _ _ (List.getElem?_eq_getElem hj))

theorem Holds.congr (h : Holds p x a bs) (mem : y.m.mem = x.m.mem) : Holds p y a bs := by
  intro i b hi
  rw [byte,mem]; exact h i b hi

theorem Holds.field (p : Layout) (x : XSt) {a k} (inside : a%8+k ≤ 8) :
    Holds p x a (le (getB (x.m.mem (p.phys (cell a))) (a%8) k) k) := by
  intro i b hi
  have lt := (List.getElem?_eq_some_iff.mp hi).choose
  rw [le_length] at lt
  rw [le_at _ _ _ lt,Option.some.injEq,digit_field _ _ _ _ lt] at hi
  rw [byte,show cell (a+i) = cell a by unfold cell; omega,
    show (a+i)%8 = a%8+i by omega,hi]

theorem Holds.read_field (h : Holds p x a (le v k)) (hw : Width k) (hv : v < 256^k)
    (inside : a%8+k ≤ 8) : getB (x.m.mem (p.phys (cell a))) (a%8) k = v :=
  le_injective hw (Nat.mod_lt _ (Nat.pow_pos (by decide))) hv
    ((Holds.field p x inside).unique h (by simp))

structure Patch (p : Layout) (x y : XSt) (a : Nat) (bs : Bytes) : Prop where
  wrote : Holds p y a bs
  outside : ∀ b, b < a ∨ a+bs.length ≤ b → byte p y b = byte p x b
  frame : ∀ q, (∀ b, a ≤ b → b < a+bs.length → q ≠ p.phys (cell b)) → y.m.mem q = x.m.mem q
  fits : ∀ q, x.m.mem q < 2^64 → y.m.mem q < 2^64

theorem Patch.empty (p x a) : Patch p x x a [] :=
  ⟨.nil p x a,fun _ _ => rfl,fun _ _ => rfl,fun _ => id⟩

theorem Patch.before (h : Patch p y z a bs) (mem : y.m.mem = x.m.mem) : Patch p x z a bs := by
  refine ⟨h.wrote,?_,?_,?_⟩
  · intro b away; rw [h.outside b away,byte,mem]; rfl
  · intro q away; rw [h.frame q away,mem]
  · intro q fit; exact h.fits q (by rw [mem]; exact fit)

theorem Patch.after (h : Patch p x y a bs) (mem : z.m.mem = y.m.mem) : Patch p x z a bs := by
  refine ⟨h.wrote.congr mem,?_,?_,?_⟩
  · intro b away; rw [byte,mem]; exact h.outside b away
  · intro q away; rw [mem,h.frame q away]
  · intro q fit; rw [mem]; exact h.fits q fit

theorem Patch.keeps {b} (h : Patch p x y a bs) (src : Holds p x b cs)
    (apart : b + cs.length ≤ a ∨ a + bs.length ≤ b) : Holds p y b cs := by
  intro i v hi
  have lt := (List.getElem?_eq_some_iff.mp hi).choose
  rw [h.outside _ (by omega)]
  exact src _ _ hi

theorem Patch.append (h : Patch p x y a bs) (g : Patch p y z (a+bs.length) cs) :
    Patch p x z a (bs ++ cs) := by
  refine ⟨Holds.append.mpr ⟨g.keeps h.wrote (.inl (Nat.le_refl _)),g.wrote⟩,?_,?_,?_⟩
  · intro b away
    rw [List.length_append] at away
    rw [g.outside _ (by omega),h.outside _ (by omega)]
  · intro q away
    rw [List.length_append] at away
    rw [g.frame q (fun b lo hi => away b (by omega) (by omega)),
      h.frame q (fun b lo hi => away b lo (by omega))]
  · intro q fit; exact g.fits q (h.fits q fit)

theorem Patch.store (inside : a%8+k ≤ 8) (pos : 0 < k)
    (mem : y.m.mem = X86.upd x.m.mem (p.phys (cell a))
      (putB (x.m.mem (p.phys (cell a))) (a%8) k v)) : Patch p x y a (le v k) := by
  refine ⟨?_,?_,?_,?_⟩
  · have view := Holds.field p y inside
    rw [mem,X86.upd,ite_eq_left rfl,field_put,le_low] at view
    exact view
  · intro b away
    rw [le_length] at away
    rw [byte,byte,mem,X86.upd]
    split
    · rename_i same
      have eq := p.distinct same
      rw [same]
      exact digit_put_away _ _ _ _ _ (by unfold cell at eq; omega)
    · rfl
  · intro q outside
    rw [le_length] at outside
    rw [mem,X86.upd,ite_eq_right (outside a (Nat.le_refl _) (by omega))]
  · intro q fit
    rw [mem,X86.upd]
    split
    · rename_i eq
      rw [eq] at fit
      exact putB_lt fit inside
    · exact fit

theorem mapped_read (hit : Hit a (p.ptr a) false x.m) (inside : a%8+k ≤ 8)
    (hw : Width k) (hv : v < 256^k) (h : Holds p x a (le v k)) :
    ∃ y, read x a k = some (v,y) ∧ Dry x y ∧ y.m.reg = x.m.reg := by
  have rd := read_hit (x := x) (k := k) hit (by simpa using inside)
  rw [p.base,p.offset,h.read_field hw hv inside] at rd
  exact ⟨_,rd,⟨⟨rfl,fun _ _ _ _ _ _ _ => rfl,fun h => h,fun h => h⟩,rfl⟩,rfl⟩

theorem mapped_write (hit : Hit a (p.ptr a) true x.m) (inside : a%8+k ≤ 8)
    (pos : 0 < k) (v : Nat) :
    ∃ y, write x a k v = some y ∧ Stable x y ∧ y.m.reg = x.m.reg ∧ Patch p x y a (le v k) := by
  have st := write_hit (x := x) (k := k) (v := v) hit (by simpa using inside)
  rw [p.base,p.offset] at st
  refine ⟨_,st,⟨rfl,fun _ _ _ _ _ _ _ => rfl,fun h => h,fun h => h⟩,rfl,?_⟩
  exact Patch.store inside pos rfl

end FormLang.Stage2.LinuxPack
