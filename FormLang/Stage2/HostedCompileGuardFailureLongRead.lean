import FormLang.Stage2.HostedCompileNestedFile

/-! An overlong sibling path is *not* rejected by the compiler. It issues
command 20. The file service rejects the request before packing a path or
making a syscall, so exactly the same return RAM works for every packet
family. In particular no `ReadCall` or mount observation is needed here. -/
namespace FormLang.Stage2.HostedCompile.Resolve
open HostedFile (ReadReplies WriteReplies)
open SiblingFile (before event)
open ProofDriver (RAM)

structure LongRead (ev : Event) : Prop where
  command : ev.command = 20
  reading : ev.before 50000 = 2
  rejected : HostPath.request ev.before = none
  nested : ∀ (rd : ReadReplies) (wr : WriteReplies), ∃ f, FileCall ev rd wr f []

theorem LongRead.reject {m : RAM} (reading : m 50000 = 2)
    (bad : HostPath.request (before m) = none) :
    ∃ reply, LongRead (event m reply) ∧ reply 50005 = 0 ∧
      ∀ i, HostedFile.Caller i → reply i = m i := by
  obtain ⟨t,steps,fail,frame⟩ := HostedFile.Header.reject ⟨fun _ => 0,before m⟩ bad
  have zero : t.mem 50005 = 0 := congrArg HostedFile.Report.pass fail
  refine ⟨t.mem,⟨rfl,reading,bad,?_⟩,zero,fun i off =>
    (frame i off).trans (SiblingFile.before_frame m i off)⟩
  intro rd wr
  refine ⟨t,rfl,steps,?_,rfl⟩
  change HostedFile.Post (before m) rd wr t []
  refine ⟨?_,?_,by simp,fun i off _ => frame i off,by simp,by simp,?_,?_⟩
  · rw [HostedFile.actions,bad]; exact .nil
  · rw [HostedFile.result,bad]; exact fail
  · simp [bad]
  · simp [zero]

end FormLang.Stage2.HostedCompile.Resolve
