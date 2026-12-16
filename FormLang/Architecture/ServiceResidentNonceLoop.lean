import FormLang.Architecture.ServiceResidentNonceSense
import FormLang.Architecture.ServiceResidentNoncePoll
import FormLang.Architecture.ServiceResidentNonceStore

/-! Run every quiet sample at its actual index. The error path has a
separate short JMP, unlike the TX loop. Its last sample costs one more
instruction than an ordinary pass through the poll back edge. -/
namespace FormLang.Architecture.ServiceResidentWitnessElf.Nonce
open Backend.X64
open ServicePilotWirePoll (Status)
variable {x : XSt} {st : Status} {i j n : Nat}

theorem skip (t : Text x.m.mem) (d : Status) (r ax cx dx : Nat) (z : Bool)
    (q : Traffic.Quiet st false i n) (lt : n < 1000000) :
    ∃ a b f, run st d (2+8*n) (beginAt x r i ax cx dx z) =
      some (polling x r (i+n) (1000000-n) a b f) := by
  induction n with
  | zero => exact ⟨_,_,_,begin_run t st d r i ax cx dx z⟩
  | succ n ih =>
    obtain ⟨a,b,f,path⟩ := ih (fun k h => q k (by omega)) (by omega)
    obtain ⟨good,quiet⟩ := q n (by omega)
    have v := miss (k := 1000000-n) t d r a b f (by omega) good quiet
    rw [Nat.mul_succ, ← Nat.add_assoc, Nat.sub_succ, ← Nat.add_assoc]
    exact ⟨_,_,_,join path v⟩

theorem received (t : Text x.m.mem) (d : Status) (r ax cx dx : Nat) (z : Bool)
    (lt : r < 8) (p : Traffic.Poll st i (.rx (d r)) j true) :
    ∃ k a, run st d (8*(j-i)+6) (beginAt x r i ax cx dx z) =
      some (stored x r j k a (d r)) := by
  obtain ⟨n,bnd,rfl,q,ok⟩ := success p
  obtain ⟨a,b,f,path⟩ := skip t d r ax cx dx z q bnd
  have v := hit t d r (1000000-n) a b f ok
  rw [show 8*(i+n+1-i)+6 = 2+8*n+6+6 by omega]
  exact ⟨_,_,join (join path v) (store_byte t st d r _ _ _ lt)⟩

def extra (st : Status) (j : Nat) : Nat := if st (j-1) &&& 0x1e = 0 then 4 else 1

theorem refused (t : Text x.m.mem) (d : Status) (r ax cx dx : Nat) (z : Bool)
    {op : Traffic.Op} (fixed : op.waits = false) (rx : op.transmit = false)
    (p : Traffic.Poll st i op j false) :
    ∃ k, run st d (8*(j-i) + extra st j) (beginAt x r i ax cx dx z) = some (failed x r j k) := by
  have cases' := fixedFailure fixed p
  rw [rx] at cases'
  unfold extra
  rcases cases' with ⟨rfl,q,last⟩ | ⟨n,lt,rfl,q,bad⟩
  · have before : Traffic.Quiet st false i 999999 := fun r h => q r (by omega)
    obtain ⟨a,b,f,path⟩ := skip t d r ax cx dx z before (by decide)
    obtain ⟨good,quiet⟩ := q 999999 (by decide)
    rw [ite_eq_left last,show 8*(i+1000000-i)+4 = 2+8*999999+10 by omega]
    exact ⟨0,join path (exhaust t d r a b f good quiet)⟩
  · obtain ⟨a,b,f,path⟩ := skip t d r ax cx dx z q lt
    rw [ite_eq_right bad,show 8*(i+n+1-i)+1 = 2+8*n+7 by omega]
    rw [Nat.add_sub_cancel] at bad
    exact ⟨_,join path (error_ret t d r _ a b f bad)⟩

#print axioms skip
#print axioms received
#print axioms refused
end FormLang.Architecture.ServiceResidentWitnessElf.Nonce
