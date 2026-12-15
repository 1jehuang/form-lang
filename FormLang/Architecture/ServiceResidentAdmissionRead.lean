import FormLang.Architecture.ServiceResidentAdmissionCode
import FormLang.Sys.KResidentFraming

/-! Read one submitted row without requiring any particular unused bytes.
The owner is the row number, never a field of the packet. This projection
uses the linked operands and the fixed octet order, not a C or CPU trace. -/
namespace FormLang.Architecture.ServiceResidentWitnessElf.Admission
open Backend.X64 Sys.KService Sys.KServiceSession Sys.KResident
open Scrub.Low (byte)

def octet (x : XSt) (a : Nat) := UInt8.ofNat (byte x a)

theorem octet_nat (x : XSt) (a : Nat) : (octet x a).toNat = byte x a := by
  simp only [octet,UInt8.toNat_ofNat',byte,Isa.getB]
  exact Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))

def read (x : XSt) (a : Nat) : Nat → Bytes
  | 0 => []
  | n+1 => octet x a :: read x (a+1) n

theorem read_length (x : XSt) (a n : Nat) : (read x a n).length = n := by
  induction n generalizing a <;> simp_all [read]

theorem read_byte (x : XSt) (a n j : Nat) (hj : j < n) :
    (read x a n)[j]? = some (octet x (a+j)) := by
  induction n generalizing a j with
  | zero => omega
  | succ n ih =>
    cases j with
    | zero => rfl
    | succ j => rw [read,List.getElem?_cons_succ,ih _ j (by omega),show a+1+j = a+(j+1) by omega]

/-- The scale operand gives successive bit positions 0,8,...,56. -/
def little (scale : Nat) (x : XSt) (a : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => byte x a + 2^scale * little scale x (a+1) n

private theorem cut (x : XSt) (a w n : Nat) :
    getLE w (read x a (w+n)) = some (little 8 x a w,read x (a+w) n) := by
  induction w generalizing a with
  | zero => simp [getLE,little]
  | succ w ih =>
    rw [Nat.succ_add,read,getLE,ih]
    simp only [little,Option.map_some,octet_nat,show a+1+w = a+(w+1) by omega]

private theorem fields (x : XSt) (a w n : Nat) : little 8 x a w < 256^w ∧
    read x a (w+n) = putLE w (little 8 x a w) ++ read x (a+w) n :=
  getLE_iff.mp (cut x a w n)

private theorem encoding (q : Request) : Wire.encode q = putLE 8 q.epoch ++
    (if q.cancel then 1 else 0) :: q.input :: (putLE 2 q.code.length ++ q.code) := rfl

private theorem strip {n a b : Nat} {xs ys : Bytes} (ha : a < 256^n) (hb : b < 256^n)
    (eq : putLE n a ++ xs = putLE n b ++ ys) : a = b ∧ xs = ys := by
  have r := getLE_putLE n a xs ha
  rw [eq,getLE_putLE _ _ _ hb] at r
  exact Prod.mk.inj (Option.some.inj r.symm)

private theorem decode_fields (i e n : Nat) (f a : UInt8) (code : Bytes)
    (he : e < 256^8) (hn : n < 256^2) (bound : code.length ≤ 256) :
    Wire.decode i (putLE 8 e ++ f :: a :: (putLE 2 n ++ code)) =
      if n = code.length ∧ f.toNat ≤ 1 then some ⟨i,e,a,code,f == 1⟩ else none := by
  split
  · next good =>
      apply Wire.decode_iff.mpr
      refine ⟨rfl,⟨he,bound⟩,?_⟩
      have flag : (if (f == 1) then (1 : UInt8) else 0) = f := by
        by_cases one : f = 1
        · simp [one]
        · have ne : f.toNat ≠ 1 := fun e => one (UInt8.toNat_inj.mp e)
          have zero : f = 0 := UInt8.toNat_inj.mp (show f.toNat = 0 by omega)
          simp [zero]
      rw [encoding]; simp only [flag,good.1]
  · next bad =>
      cases d : Wire.decode i _ with
      | none => rfl
      | some q =>
        obtain ⟨_,fit,eq⟩ := Wire.decode_iff.mp d
        rw [encoding] at eq
        obtain ⟨_,tail⟩ := strip fit.1 he eq
        obtain ⟨flag,tail⟩ := List.cons.inj tail
        obtain ⟨_,tail⟩ := List.cons.inj tail
        have len := fit.2
        obtain ⟨size,payload⟩ := strip (show q.code.length < 256^2 by omega) hn tail
        apply False.elim; apply bad
        rw [← flag,← size,← payload]
        refine ⟨rfl,?_⟩; cases q.cancel <;> decide

variable {x : XSt} {f : Frame}

def start (i : Nat) := 0x11c100 + 271*i

def outer (s : SlotOps) (x : XSt) (i : Nat) :=
  byte x (s.low + s.stride*i) + 2^s.shift * byte x (s.high + s.stride*i)

def inner (s : SlotOps) (x : XSt) (i : Nat) :=
  byte x (s.sizeLow + s.payloadStride*i) + 2^s.sizeShift * byte x (s.sizeHigh + s.payloadStride*i)

/-- A successful outer receive, *not* a promise about the inner decoder. -/
structure Row (x : XSt) (f : Frame) : Prop where
  owner : f.owner < 16
  size : f.packet.length ≤ 268
  tag : byte x (start f.owner) = 1
  count : byte x (start f.owner + 1) + 256*byte x (start f.owner + 2) = f.packet.length
  payload : read x (start f.owner + 3) f.packet.length = f.packet

def parse (s : SlotOps) (x : XSt) (i : Nat) : Option Request :=
  let n := outer s x i
  if byte x (s.tag+s.stride*i) ≠ s.packet ∨ n < s.header ∨ s.header+s.capacity < n then none
  else
    let p := s.base+s.payloadStride*i
    let len := inner s x i
    let flag := octet x (p+s.flag)
    if len = n-s.header ∧ flag.toNat ≤ s.flagMax then
      some ⟨i,little s.scale x p s.rounds,octet x (p+s.arg),read x (p+s.code) len,flag == 1⟩
    else none

private theorem header (x : XSt) (i : Nat) (n : Nat) (small : n ≤ 256) :
    let p := start i + 3
    let len := inner slotLayout x i
    let flag := octet x (p+8)
    Wire.decode i (read x p (12+n)) =
      if len = n ∧ flag.toNat ≤ 1 then some ⟨i,little 8 x p 8,octet x (p+9),
        read x (p+12) len,flag == 1⟩ else none := by
  intro p len flag
  have ep := fields x p 8 (2+(2+n))
  have sz := fields x (p+10) 2 n
  have l : little 8 x (p+10) 2 = len := by
    change byte x (p+10) + 256*(byte x (p+10+1)+256*0) = _
    rw [Nat.mul_zero,Nat.add_zero]
    simp only [len,p,start,inner,slotLayout]
    rw [show 0x11c100+271*i+3+10 = 0x11c10d+271*i by omega,
      show 0x11c10d+271*i+1 = 0x11c10e+271*i by omega]
    rfl
  rw [l] at sz
  rw [show 12+n = 8+(2+(2+n)) by omega,ep.2]
  rw [show 2+(2+n) = (2+n)+1+1 by omega,read,read]
  change Wire.decode i (putLE 8 (little 8 x p 8) ++ flag :: octet x (p+9) :: read x (p+10) (2+n)) = _
  rw [sz.2,decode_fields _ _ _ _ _ _ ep.1 sz.1 (by rw [read_length]; exact small),read_length]
  split
  · next good => rw [good.1]
  · rfl

/-- The guard comparisons (including a short, long or malformed inner
packet) agree with the wire decoder on the full 268-byte outer domain. -/
theorem guard_wire (row : Row x f) : parse (slotOps resident) x f.owner = f.decode := by
  have count : outer slotLayout x f.owner = f.packet.length := by
    simp only [outer,slotLayout]
    have eq := row.count
    unfold start at eq
    rw [show 0x11c101+271*f.owner = 0x11c100+271*f.owner+1 by omega,
        show 0x11c102+271*f.owner = 0x11c100+271*f.owner+2 by omega]
    exact eq
  have base : slotLayout.base + slotLayout.payloadStride*f.owner = start f.owner+3 := by
    simp only [start,slotLayout]; omega
  have tag : byte x (slotLayout.tag+slotLayout.stride*f.owner) = slotLayout.packet := row.tag
  have bound := row.size
  rw [resident_slot,parse,count,tag]
  by_cases short : f.packet.length < 12
  · have none : f.decode = none := by
      cases ok : f.decode with
      | none => rfl
      | some q =>
        obtain ⟨_,_,eq⟩ := Wire.decode_iff.mp ok
        rw [← eq] at short
        change q.code.length + 12 < 12 at short
        omega
    rw [none,ite_eq_left (.inr (.inl short))]
  · have shape : f.packet = read x (start f.owner+3) (12+(f.packet.length-12)) := by
      rw [Nat.add_sub_of_le (by omega)]; exact row.payload.symm
    rw [ite_eq_right (by simp only [slotLayout]; omega),base,Frame.decode,
      congrArg (Wire.decode f.owner) shape,header _ _ _ (by omega)]
    rfl

#print axioms guard_wire
end FormLang.Architecture.ServiceResidentWitnessElf.Admission
