import FormLang.Architecture.ServiceResidentEnrollField

namespace FormLang.Architecture.ServiceResidentWitnessElf.Enroll
open Backend.X64 Sys.KResident
open ServicePilotWirePoll (Status)

theorem Field.remains {q : Field} {c : Core} {n : Nat} (t : Text c.base.m.mem)
    (span : q.Span c (n+1)) (b : UInt8) :
    Text (q.move c b).base.m.mem ∧ q.Span (q.move c b) n := by
  cases q <;> simp only [Span, move] at span ⊢ <;> constructor
  all_goals first | exact t | (apply Text.byte t; omega) | omega

theorem Field.source {q : Field} {c : Core} {b : UInt8} {bs : Bytes} (tx : q.tx = true)
    (mem : ServiceLoader.block (Prime.image c.base.m.mem) (q.addr c) (bs.length+1) = b::bs)
    (d : Status) : q.data c d = b ∧
      ServiceLoader.block (Prime.image (q.move c b).base.m.mem) (q.addr (q.move c b)) bs.length = bs := by
  simp only [ServiceLoader.block, List.ofFn_succ, Fin.val_zero, Nat.add_zero, Fin.val_succ,
    List.cons.injEq] at mem
  cases q <;> simp only [Field.tx, Bool.false_eq_true] at tx
  all_goals simpa only [data, Field.tx, ite_true, move, addr, ServiceLoader.block, Nat.add_assoc,
    Nat.add_comm 1] using mem

#print axioms Field.remains
#print axioms Field.source

end FormLang.Architecture.ServiceResidentWitnessElf.Enroll
