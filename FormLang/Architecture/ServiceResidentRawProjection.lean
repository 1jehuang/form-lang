import FormLang.Architecture.ServiceResidentRawLift

/-! Every resident outcome has a proposed plan. For interrupted paths the
plan may be padded only beyond the fault. Padding never enters the walk. -/
namespace FormLang.Architecture.ServiceResident.Raw
open Backend.X64 Sys.KResident ServiceResidentWitnessElf
open ServiceResidentWitnessElf.Traffic (Op Walk)
open ServicePilotWirePoll (Status)
open Sys.KReady.Progress (Round)

variable {ram : BootByteWalk.Bytes} {x y v : XSt} {f : Controller.Inputs} {h : Header}
  {input output : Bytes} {bs : List Batch} {rs : List Round} {es pre post : List Entry}
  {s : State} {k : Nat} {b : Batch} {e : Entry} {status : Status} {i j : Nat} {xs : List Op}
variable {raw wire bad : Bytes} {front ops : List Op} {d : Nat → UInt8} {pass : Bool}

variable {limit : Nat} {tag : Tag}

private theorem finish (l : Last h s ops .rejected) (n : Nat) :
    ∃ rest t, Script h s (n+1) (ops ++ rest) t ∧ (pass = true → rest = [] ∧ t = .rejected) := by
  exact ⟨[],.rejected,by rw [List.append_nil]; exact .last l,fun _ => ⟨rfl,rfl⟩⟩

theorem Reason.planned (r : Reason ram x f h es s y k status i j xs ops pass) (n : Nat) :
    ∃ rest t, Script h s (n+1) (ops ++ rest) t ∧ (pass = true → rest = [] ∧ t = .rejected) := by
  cases r with
  | stop => exact ⟨[],.stopped,by rw [List.append_nil]; exact .last .stop,by simp⟩
  | mask fit off _ => exact finish (.mask fit (mt (subset fit).mpr off)) n
  | size bad _ => exact finish (.size bad) n
  | @interrupted b _ ok source _ =>
    rcases source with rfl | ⟨_,_,_,_,_,rfl,w,len⟩
    · obtain ⟨_,_,tail⟩ := Script.fill h (play s b).after n
      exact ⟨_,_,.next ok tail,by simp⟩
    · exact finish (.echo ok w len) n
  | duringEcho ok a len _ => exact finish (.echo ok a.trace len) n
  | echo ok a len => exact finish (.echo ok a.trace len) n

private theorem extend (c : ResidentPoll.Cursor ram x f h status bs es s y k i front)
    (eq : Traffic.schedule h bs = front ++ Abort.drain s) (more : bs.length < limit)
    (t : Script h s (limit-bs.length-1+1) ops tag) : Start limit (front ++ ops) tag := by
  have e : bs.length + (limit-bs.length-1+1) = limit := by omega
  exact e ▸ lift c eq t

theorem Result.planned (r : Result ram x f status limit j xs tag) :
    ∃ ops t, Start limit ops t ∧ See status ops t j xs tag := by
  cases r with
  | opening bad =>
    cases bad with
    | @malformed _ pass fit path _ _ _ _ =>
      exact ⟨_,_,.bad fit,.inl ⟨pass,path,by cases pass <;> rfl⟩⟩
    | @interrupted h ok m _ =>
      obtain ⟨rest,_,t⟩ := Script.fill h h.start limit
      exact ⟨_,_,.good ok t,.inl ⟨false,m.run.cut rest,rfl⟩⟩
  | online endAt c eq =>
    have plan := lift c eq.close .horizon
    rw [Nat.add_zero,endAt,List.append_nil] at plan
    exact ⟨_,_,plan,.inl ⟨true,c.moved,rfl⟩⟩
  | waiting more c eq idle =>
    exact ⟨_,_,extend c eq.close more (.last .stop),
      .inr ⟨rfl,c.moved,idle,0,_,rfl⟩⟩
  | @failed _ bs _ _ _ _ _ _ _ _ more c eq loss =>
    obtain ⟨_,_,pass,_,m,r⟩ := loss
    obtain ⟨rest,_,t,final⟩ := r.planned (limit-bs.length-1)
    refine ⟨_,_,extend c eq.close more t,.inl ⟨pass,c.moved.append ?_,?_⟩⟩
    · cases pass
      · exact m.run.cut rest
      · rw [(final rfl).1,List.append_nil]
        exact m.run
    · cases pass
      · rfl
      · exact (final rfl).2.symm
  | stopped more done =>
    obtain ⟨_,_,_,_,_,_,_,_,_,c,eq,_⟩ := done.endState
    have plan := extend c eq more (.last .stop)
    rw [← eq] at plan
    exact ⟨_,_,plan,.inl ⟨true,done.walk,rfl⟩⟩

#print axioms Reason.planned
#print axioms Result.planned
end FormLang.Architecture.ServiceResident.Raw
