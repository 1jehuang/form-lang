import FormLang.Architecture.ServiceResidentHelloReceipt
import FormLang.Architecture.ServiceResidentHelloWalk
import FormLang.Architecture.ServiceResidentHelloChain

/-! A greeting receipt is indexed by the prefix actually transmitted. A
failure consumes its own final status and zero input bytes. It does not
predict, or require the arrival of, any later request. -/
namespace FormLang.Architecture.ServiceResidentWitnessElf.Hello
open ServicePilotWirePoll (Status)
open Backend.X64 ServiceResidentWipe

/-- Instruction count from CALL through arrival at nonce intake, or through
failed RET, the verified terminal scrub and the first debug OUT. -/
def price (st : Status) (j : Nat) (pass : Bool) (n : Nat) :=
  1419 + bill st j pass n + if pass then 0 else 20523

def terminal (x : XSt) (p : Prime.S) (u : S) (pass : Bool) : State :=
  if pass then .serial p u else .scrub p u (Scrub.final resident (returned x p u).r false)

structure Evidence (x : XSt) (p : Prime.S) (st : Status) (i : Nat) (pass : Bool)
    (ys : List Traffic.Op) (u : S) : Prop where
  walk : Traffic.Walk st 0 (Traffic.send bytes) i pass ys
  steps : run p.mem st (bill st i pass ys.length) (start p) = some u
  writes : u.sent = Traffic.stream true ys
  endAt : Ends i pass u
  size : i ≤ 7000000
  online : pass = true → ys = Traffic.send bytes ∧ 1517 ≤ price st i pass ys.length ∧
    price st i pass ys.length ≤ 56001461
  failure : pass = false → ys.length < 7 ∧ 21950 ≤ price st i pass ys.length ∧
    price st i pass ys.length ≤ 56021982 ∧ ServiceResident.Callee x (returned x p u) ∧
    ServiceResidentBus.Certified (returned x p u) u.pc false 20523

variable {x : XSt} {mem cpu plan} {p : Prime.S} {st : Status} {i : Nat} {pass : Bool}
  {ys : List Traffic.Op} {u : S}

theorem evidence (boot : Startup.Run mem cpu plan x) (set : Prime.Setup x p)
    (walk : Traffic.Walk st 0 (Traffic.send bytes) i pass ys) : ∃ u, Evidence x p st i pass ys u := by
  obtain ⟨s,path,out,last⟩ := execute set walk
  obtain ⟨online,bad⟩ := bound walk
  refine ⟨s,walk,path,out,last,?_,?_,?_⟩
  · obtain ⟨j,ok,zs,trace,_,hi,_⟩ := ServiceResident.Abort.finite st 0 _ (Traffic.send_fixed bytes)
    obtain ⟨rfl,rfl,rfl⟩ := trace.unique walk
    cases ok
    · have := (bad rfl).1
      simp only [Bool.false_eq_true, ↓reduceIte] at hi
      omega
    · have := (online rfl).1
      rw [this,Traffic.send,List.length_map,length] at hi
      simpa using hi
  · intro live
    obtain ⟨eq,lo,hi⟩ := online live
    unfold price
    rw [ite_eq_left live]
    exact ⟨eq,by omega⟩
  · intro fail
    obtain ⟨lt,lo,hi⟩ := bad fail
    obtain ⟨pc,sp,ax⟩ := last.rejected fail
    have mapped := shutdown (s := s) boot set sp ax
    rw [pc]
    unfold price
    rw [ite_eq_right (Bool.eq_false_iff.mp fail)]
    exact ⟨lt,by omega,by omega,mapped⟩

#print axioms evidence
end FormLang.Architecture.ServiceResidentWitnessElf.Hello
