import FormLang.Architecture.ServiceResidentNonceLoop
import FormLang.Architecture.ServiceResidentNonceInput
import FormLang.Architecture.ServiceResidentAbortWork

/-! Only completed input operations consume data. Polls use absolute sample
indices. The last completed byte falls through to the packed comparison. -/
namespace FormLang.Architecture.ServiceResidentWitnessElf.Nonce
open Backend.X64 ServiceResidentPacked ServiceResident.Raw
open ServicePilotWirePoll (Status)

def bill (st : Status) (i j : Nat) (ok : Bool) (c : Nat) :=
  8*(j-i) + 6*c + if ok then 0 else extra st j

def land (x : XSt) (r j : Nat) (ok : Bool) (k ax : Nat) : S :=
  if ok then {beginAt x r j ax k 0x3f8 true with pc := 0x11e25b} else failed x r j k

variable {x : XSt} {st d : Status} {i j : Nat} {ys : List Traffic.Op} {ok : Bool}

private theorem after_store (x : XSt) (a : List UInt8) (b : UInt8) (i k v : Nat) :
    let z := write x 0x11b408 (a ++ [b])
    stored (write x 0x11b408 a) a.length i k v b =
      if a.length+1 = 8 then land z (a.length+1) i true k (Hello.sampled v b)
      else beginAt z (a.length+1) i (Hello.sampled v b) k 0x3f8 false := by
  dsimp only
  rw [write_append]
  unfold stored
  by_cases h : a.length+1 = 8
  · rw [ite_eq_left h, ite_eq_left h, h]; rfl
  · rw [ite_eq_right h, ite_eq_right h, beq_eq_false_iff_ne.mpr h]; rfl

private theorem advance (st : Status) (ok : Bool) (n : Nat) {i k j : Nat}
    (ik : i ≤ k) (kj : k ≤ j) :
    bill st i j ok (n+1) = 8*(k-i)+6 + bill st k j ok n := by
  unfold bill
  omega

theorem walk (t : Text x.m.mem) (a c : List UInt8) (ax cx dx : Nat) (z : Bool)
    (eq : a.length+c.length = 8) (ne : c ≠ [])
    (p : Traffic.Walk st i (Traffic.receive c) j ok ys)
    (src : a ++ c.take ys.length = window d 0 (a.length + ys.length)) :
    ∃ k v, run st d (bill st i j ok ys.length)
        (beginAt (write x 0x11b408 a) a.length i ax cx dx z) =
      some (land (write x 0x11b408 (a ++ c.take ys.length)) (a.length+ys.length) j ok k v) := by
  induction c generalizing a i ax cx dx z ys with
  | nil => contradiction
  | cons b c ih =>
    rw [List.length_cons] at eq
    have keep := t.written (x := x) (bs := a) (by omega)
    change Traffic.Walk st i (.rx b :: Traffic.receive c) j ok ys at p
    cases p with
    | stop poll =>
      obtain ⟨k,path⟩ := refused keep d a.length ax cx dx z rfl rfl poll
      simp only [List.length_nil,List.take_zero,List.append_nil,Nat.add_zero]
      exact ⟨k,0,path⟩
    | @move _ k _ _ _ _ ys poll tail =>
      rw [List.length_cons,List.take_succ_cons] at src ⊢
      have val := at_byte (d := d) a b _ src.symm
      rw [← val] at poll
      obtain ⟨f,m,one⟩ := received keep d a.length ax cx dx z (by omega) poll
      rw [val,after_store] at one
      have lt := (ServiceResident.Abort.bounds rfl poll).1
      have rest : k ≤ j := by
        obtain ⟨_,_,_,e,_⟩ := ServiceResident.Abort.cost tail
        omega
      rw [advance st ok _ (Nat.le_of_lt lt) rest]
      by_cases last : c = []
      · subst c
        change Traffic.Walk st k [] j ok ys at tail
        cases tail
        rw [ite_eq_left (show a.length+1 = 8 by simpa using eq)] at one
        rw [List.length_nil,List.take_zero,show bill st j j true 0 = 0 by simp [bill],Nat.add_zero]
        exact ⟨_,_,one⟩
      · have len := List.length_pos_iff.mpr last
        rw [ite_eq_right (show a.length+1 ≠ 8 by omega)] at one
        have ext : (a ++ [b]).length = a.length+1 := by simp
        have sz : (a ++ [b]).length + ys.length = a.length+(ys.length+1) := by omega
        have kept : (a ++ [b]) ++ c.take ys.length = a ++ b :: c.take ys.length := by simp
        obtain ⟨k',v,path⟩ := ih (a ++ [b]) (Hello.sampled m b) f 0x3f8 false
          (by omega) last tail (by rw [kept,sz]; exact src)
        rw [kept,sz,ext] at path
        exact ⟨_,_,join one path⟩

#print axioms walk
end FormLang.Architecture.ServiceResidentWitnessElf.Nonce
