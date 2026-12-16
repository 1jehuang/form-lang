import FormLang.Architecture.ServiceResidentHelloPoll
import FormLang.Architecture.ServiceResidentHelloMiss
import FormLang.Architecture.ServiceResidentHelloWrite

/-! Iterate the compiled back edge symbolically. Only a miss before the
last allowed sample returns to the IN sequence. No enumeration of fuel. -/
namespace FormLang.Architecture.ServiceResidentWitnessElf.Hello
open ServicePilotWirePoll (Status)

variable {m : Prime.Mem} {st : Status} {i j n : Nat}

theorem skip (t : Text m) (a : List UInt8) (ax cx dx : Nat) (z : Bool)
    (q : Traffic.Quiet st true i n) (lt : n < 1000000) :
    ∃ x d f, run m st (2+8*n) (beginAt a i ax cx dx z) =
      some (polling a (i+n) (1000000-n) x d f) := by
  induction n with
  | zero => exact ⟨_,_,_,begin_run t st a i ax cx dx z⟩
  | succ n ih =>
    obtain ⟨x,d,f,path⟩ := ih (fun k h => q k (by omega)) (by omega)
    obtain ⟨good,quiet⟩ := q n (by omega)
    have r := miss (k := 1000000-n) t a x d f (by omega) good quiet
    rw [Nat.mul_succ, ← Nat.add_assoc, Nat.sub_succ, ← Nat.add_assoc]
    exact ⟨_,_,_,join path r⟩

theorem sent (t : Text m) (a : List UInt8) (b : UInt8) (c : List UInt8)
    (eq : bytes = a ++ b :: c) (ax cx dx : Nat) (z : Bool) (p : Traffic.Poll st i (.tx b) j true) :
    ∃ k, run m st (8*(j-i)+6) (beginAt a i ax cx dx z) = some (sentByte a b j k c.isEmpty) := by
  obtain ⟨n,lt,rfl,q,ok⟩ := success p
  obtain ⟨x,d,f,path⟩ := skip t a ax cx dx z q lt
  have r := hit t a (1000000-n) x d f ok
  rw [show 8*(i+n+1-i)+6 = 2+8*n+6+6 by omega]
  exact ⟨_,join (join path r) (write_byte t st a b c eq _ _ _)⟩

theorem refused (t : Text m) (a : List UInt8) (b : UInt8) (ax cx dx : Nat) (z : Bool)
    (p : Traffic.Poll st i (.tx b) j false) :
    ∃ k, run m st (8*(j-i) + if st (j-1) &&& 0x1e = 0 then 4 else 0)
      (beginAt a i ax cx dx z) = some (failed a j k) := by
  rcases failure p with ⟨rfl,q,last⟩ | ⟨n,lt,rfl,q,bad⟩
  · have before : Traffic.Quiet st true i 999999 := fun r h => q r (by omega)
    obtain ⟨x,d,f,path⟩ := skip t a ax cx dx z before (by decide)
    obtain ⟨clean,quiet⟩ := q 999999 (by decide)
    rw [ite_eq_left last,show 8*(i+1000000-i)+4 = 2+8*999999+10 by omega]
    exact ⟨0,join path (exhaust t a x d f clean quiet)⟩
  · obtain ⟨x,d,f,path⟩ := skip t a ax cx dx z q lt
    rw [ite_eq_right bad,show 8*(i+n+1-i)+0 = 2+8*n+6 by omega]
    rw [Nat.add_sub_cancel] at bad
    exact ⟨_,join path (error_ret t a _ x d f bad)⟩

#print axioms skip
#print axioms sent
#print axioms refused
end FormLang.Architecture.ServiceResidentWitnessElf.Hello
