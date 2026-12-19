import FormLang.Stage2.HostedProofHeading
import FormLang.Stage2.HostedProofPacket
import FormLang.Stage2.HostedProofGuards
import FormLang.Stage2.HostedProofRestore
import FormLang.Stage2.HostedProofReportError
import FormLang.Stage2.HostedProofOrder

/-! One complete parser/checker decision in the hosted caller. A failure
already reaches `halt` with the exact diagnostic in the shared memory.
Only a full commit can reach `accepted` and its optional report loop. -/
namespace FormLang.Stage2.HostedProof
open ProofDriver ProofJobs

variable {h : RAM} {j : Job} {a n : Nat} {s : St}

/-- The parser's reset and packet are obtained by executing both scans and
all applicable copies. In particular no separate staging premise is needed. -/
theorem Next.invoke (pre : Next h a n s) (ctx : Context h j a n) :
    ∃ t e, Run B.next_job s B.invoke t [e] ∧ Reset e ∧ Invoke h j a n t ∧ SameResults s.mem t.mem := by
  obtain ⟨u,head,payload,names⟩ := Heading.next ctx pre
  obtain ⟨t,e,body,reset,ready,copied⟩ := Packet.payload ctx payload
  exact ⟨t,e,Run.silentThen head body,reset,ready,names.trans copied⟩

/-- No constraint on the replies. In the two-event case the checker has
not been called. Even with a positive checker flag, a partial term commit
is a four-event failure, not an accepted job. -/
theorem Next.decide (pre : Next h a n s) (io : Ports) (ctx : Context h j a n) :
    (∃ t es f, attempt h io j = some f ∧ Run B.next_job s B.halt t es ∧
      Stopped h j a n f t ∧ Ordered h io a [j] es) ∨
    ∃ t r p u c, attempt h io j = none ∧ Run B.next_job s B.accepted t [r,p,u,c] ∧
      Active h j a n t ∧ Reset r ∧ ParseCall h io j p ∧ Reset u ∧ CheckCall h io j c ∧
      SameResults (Guards.mark h io s.mem j) t.mem := by
  obtain ⟨x,r,start,reset,ready,prepared⟩ := pre.invoke ctx
  obtain ⟨y,p,parser,⟨ok,first,stage,recorded⟩ | ⟨bad,first,parseErr⟩ | ⟨bad,first,stop⟩⟩ :=
    Guards.invoke io ctx ready
  · have path : Run B.next_job s B.stage y [r,p] := Run.trans start first
    obtain ⟨z,u,c,clear,checker,retained,⟨done,second,live⟩ | ⟨fail,second,checkErr⟩ | ⟨fail,second,stop⟩⟩ :=
      Restore.stage io ctx ok stage
    · exact .inr ⟨z,r,p,u,c,done,Run.trans path second,live,reset,parser,clear,checker,
        ((Guards.mark_frame h io j prepared).trans recorded).trans retained⟩
    · obtain ⟨t,report,stop⟩ := Report.check_error ctx checkErr
      have err := attempt_check ok fail
      exact .inl ⟨t,[r,p,u,c],_,err,Run.trans path (Run.thenSilent second report),stop,
        .decline ctx.valid ok (by simp [err]) reset parser clear checker⟩
    · exact .inl ⟨z,[r,p,u,c],_,fail,Run.trans path second,stop,
        .decline ctx.valid ok (by simp [fail]) reset parser clear checker⟩
  · obtain ⟨t,report,stop⟩ := Report.parse_error ctx parseErr
    exact .inl ⟨t,[r,p],_,attempt_parse bad,Run.trans start (Run.thenSilent first report),stop,
      .reject ctx.valid (by omega) reset parser⟩
  · exact .inl ⟨y,[r,p],_,attempt_frame bad,Run.trans start first,stop,
      .reject ctx.valid (by omega) reset parser⟩

end FormLang.Stage2.HostedProof
