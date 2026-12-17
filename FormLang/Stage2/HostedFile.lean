import FormLang.Stage2.HostedFileWriteSites
import FormLang.Stage2.HostedFileService
import FormLang.Stage2.HostedFileSource
import FormLang.Stage2.HostPortLower

/-!
# Slot 20: a checked invocation of `bootstrap/files.form`

All request words, initial registers, scratch and bounded reply packets
are arbitrary. The guest itself selects the reached prefix and writes the
report, with a safe source path and the same events in the checked lowered
trace. Physical port execution, the meaning of OS observations and atomic
filesystem effects are separate contracts, not consequences of `Allowed`.
-/
namespace FormLang.Stage2.HostedFile
open HostPort
open Artifact (Bytes)
open HostPath (Parts)

private theorem prefix_packs (m : Mem) (a : Parts) (bs : Bytes) :
    ∀ op ∈ Header.packs m a ++ Write.narrowActions m bs, IsPack op := by
  refine List.forall_mem_append.mpr ⟨Header.only_packs _ _,?_⟩
  simp only [Write.narrowActions]
  split <;> simp [IsPack]

theorem output_run (s : St) (fits : Fits s) (rd : ReadReplies) (wr : WriteReplies)
    {a : Parts} (req : HostPath.request s.mem = some a) (write : 2 < s.mem 50000) :
    ∃ t es, Run B.entry s B.halt t es ∧ Post s.mem rd wr t es := by
  have no := Nat.not_le.mpr write
  cases Write.prepare s fits req write with
  | bad bad steps records status keeps =>
    refine ⟨_,_,steps,?_,?_,fun i off => (keeps i off).before,fun i off _ => (keeps i off).frame,
      ?_,?_,fun _ _ read => False.elim (no read),fun read => False.elim (no read)⟩
    · simp only [actions,req,ite_eq_right no,bad,List.append_nil]; exact records
    · simp only [result,req,ite_eq_right no,bad]; exact status
    · intro _ _ _ he cmd; exact False.elim (records.no_sys (Header.only_packs _ _) he cmd)
    · intro _ _ prep; rw [bad] at prep; contradiction
  | @ok u pre bs ready head prefixRecords kept =>
    obtain ⟨t,fs,tail,records,status,frame,sites⟩ := ready.directory wr
    have protectedWord (i) (off : Caller i) := (kept i off).trans (frame i off)
    have late (e : Event) (he : e ∈ pre ++ fs) (cmd : e.command = 4) :
        Paths s.mem a e ∧ Write.Contents a bs wr e := by
      rcases List.mem_append.mp he with early | later
      · exact False.elim (prefixRecords.no_sys (prefix_packs _ _ _) early cmd)
      · exact sites e later cmd
    refine ⟨_,_,head.trans tail,?_,?_,fun i off => (protectedWord i off).before,
      fun i off _ => (protectedWord i off).frame,?_,?_,fun _ _ read => False.elim (no read),
      fun read => False.elim (no read)⟩
    · simp only [actions,req,ite_eq_right no,ready.prep,Write.actions,← List.append_assoc]
      exact prefixRecords.append records
    · simp only [result,req,ite_eq_right no,ready.prep]; exact status
    · intro b lookup e he cmd
      cases Option.some.inj (req.symm.trans lookup)
      exact (late e he cmd).1
    · intro b file prep e he cmd
      cases Option.some.inj (ready.prep.symm.trans prep)
      exact (late e he cmd).2

/-- Total checked source execution for a family of returning responses.
Even the unused input/output packet family need satisfy no success guard. -/
theorem run (s : St) (fits : Fits s) (rd : ReadReplies) (wr : WriteReplies) :
    ∃ t es, Run B.entry s B.halt t es ∧ Post s.mem rd wr t es := by
  cases req : HostPath.request s.mem with
  | none => exact reject s rd wr req
  | some a =>
    by_cases read : s.mem 50000 ≤ 2
    · exact input_run s rd wr req read
    · exact output_run s fits rd wr req (Nat.lt_of_not_ge read)

/-- The lowered trace executes exactly the slot extracted by verification.
No execution, successful guard, user-supplied action list or post-state is
required as an input. The view preserves the entire final memory. -/
theorem verified_run {seed : Bytes} (verified : LinuxSeed.verify seed = true)
    (x : Isa.MSt) (fits : Fits (NamedScalar.view 21 x)) (rd : ReadReplies) (wr : WriteReplies) :
    NamedControl.Admitted source.raw program ∧ LinuxSeed.extract seed 20 = some program.code ∧
    ∃ y es, HostPort.Trace true program.code 0 x program.code.length y es ∧
      HostPort.Contract (fun _ => Allowed) es ∧ Post x.mem rd wr (NamedScalar.view 21 y) es := by
  obtain ⟨admitted,get⟩ := verified_code verified
  obtain ⟨t,es,steps,post⟩ := run (NamedScalar.view 21 x) fits rd wr
  have lower : NamedControl.lower B.entry = some program.code := admitted.lowered
  obtain ⟨y,trace,view⟩ := SafePath.lower steps lower fits post.returned.replies
  exact ⟨admitted,get,_,_,trace,post.contract,view.symm ▸ post⟩

end FormLang.Stage2.HostedFile
