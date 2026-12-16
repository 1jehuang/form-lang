import FormLang.Architecture.ServiceResidentGateTrace

namespace FormLang.Architecture.ServiceResidentWitnessElf.Gate
open Backend.X64
open Dispatch.Low (Hit Stable touch)
open Sys.KReady.X64 (addr view)
open Sys.Kernel (CUR)
open Sys.KResident hiding Bytes
open Sys.KReady.Progress (Call Round Rounds)
open BootByteWalk (Bytes)

/-- Lift the already scheduled sweep. No replay from a fresh queue: even the
text for the next probe comes from the previous completion. -/
theorem sweep {ram f nonce last x cs es y ops a k}
    (s : Controller.Sweep ram f nonce last x cs es y ops a k) (text : Text x.m.mem) :
    Serving ram f nonce last x cs es y (a + 1 + 18*cs.length) k ∧ Text y.m.mem := by
  induction s with
  | stop _ miss =>
    refine ⟨?_,text.frame miss.call.frame⟩
    simpa only [List.length_nil,Nat.mul_zero,Nat.add_zero,Nat.add_right_comm 22 _ 1]
      using Serving.idle (ram := ram) (f := f) (nonce := nonce) miss
  | @step x u v z m c cs e es j s t ops a b k _ pick who d _ ih =>
    have sp := pick.frame.sp.symm.trans d.before.sp
    obtain ⟨q,r,leaf,ra,g,o,eq,linked,map,trail⟩ := returned text sp pick
    obtain ⟨more,keep⟩ := ih ((text.frame pick.frame).delivered d)
    have done : Accepted (exec1 .ret r) u e.frame.owner :=
      ⟨linked,map,g,o.trans who,eq,trail⟩
    have ticks : 22+16*c.probes+a+1+18*(c::cs).length =
        40+16*c.probes+(a+1+18*cs.length) := by rw [List.length_cons]; omega
    rw [ticks]
    exact ⟨.hit pick who ⟨q,r,leaf,ra,done⟩ d more,keep⟩

/-- Only later turns use intake. The initial sweep is already loaded. -/
inductive Following (ram : Bytes) (f : Controller.Inputs) (h : Header) :
    State → XSt → List Batch → List Round → List Entry → XSt → Nat → Nat → Prop where
  | stop {s x} : Controller.Live ram h.nonce s.count (bank s.accounts) [] x →
      Following ram f h s x [] [] [] x 0 0
  | turn {s x y z b bs es r rs a j k} :
      Batch.Valid h s b →
      Serving ram f h.nonce r.last (Controller.intake x b) r.hits (play s b).entries y
        (price [r]) j →
      Following ram f h (play s b).after y bs rs es z a k →
      Following ram f h s x (b::bs) (r::rs) ((play s b).entries ++ es) z (price [r]+a) (j+k)

theorem one (r : Round) :
    price [r] = Scheduler.cost (r.hits ++ [r.last])+1+18*r.hits.length := by
  simp only [price,List.flatMap_cons,List.flatMap_nil,List.append_nil,Round.calls,
    List.length_append,List.length_cons,List.length_nil]
  omega

theorem more (r : Round) (rs : List Round) : price (r::rs) = price [r] + price rs := by
  simp only [price,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.length_append,
    Scheduler.cost_append]
  omega

theorem follow {ram f h s x bs rs es z ops a k}
    (path : Controller.Loop ram f h s x bs rs es z ops a k) (text : Text x.m.mem) :
    Following ram f h s x bs rs es z (price rs) k ∧ Text z.m.mem := by
  induction path with
  | stop live _ => exact ⟨.stop live,text⟩
  | @turn s x y z b bs es r rs ops a j k t _ ih =>
    have start := text.intake t.valid t.cursor t.before.pending
    obtain ⟨hits,ty⟩ := sweep t.path.steps start
    obtain ⟨next,last⟩ := ih ty
    rw [more]
    rw [← one] at hits
    exact ⟨.turn t.valid hits next,last⟩

#print axioms sweep
#print axioms one
#print axioms more
#print axioms follow

end FormLang.Architecture.ServiceResidentWitnessElf.Gate
