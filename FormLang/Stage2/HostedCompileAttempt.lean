import FormLang.Stage2.ImportsGuestSafeNative
import FormLang.Stage2.HostedCompileInvariant
import FormLang.Stage2.HostedCompileNormalize

/-!
# One real resolver attempt

The caller issued both commands. In particular even the empty tail cell
for slot 9 comes from the reset, not the pre-call buffer. The two words
read by the caller and the exposed serial data are those of the fetched
execution. The bound on a whole request is proved on that same reply.
-/
namespace FormLang.Stage2.HostedCompile
open SelfHost SelfHost.Stage1 ProofDriver
open LinuxExec.Staging (window)
open LinuxExec (view)
open LinuxSeed (guestWords)
open ProofImports (File Snapshot)
open ProofInbox (cursor records)

variable {files : List File} {xs : List Nat} {a : Nat} {m g : RAM} {s : St}

namespace Resolve
open HostedProof (reply Reset Guest Dispatch guest_reply reply_low)
open Assemble (counter)

variable {i : Nat} {t : St}
open ProofInbox (Path Root suffix cursor records wire Batch ReadCall ReadRounds observations)
open SiblingName (Apart)
open ProofJobs (Cells)
open Artifact (Bytes)

variable {seed : Bytes} {q : Path} {r : Root} {u : St} {more : List File}
open ProofImports (stems)

variable {src imp root : Cells} {e : ProofInbox.Metadata.Inputs} {world : ProofInbox.Directory}
  {es fs : List Event} {obs : ProofInbox.Observations}

open ProofImports (publish run)

abbrev answer (files : List File) := publish (run true files)

structure Attempt (seed : Bytes) (q : Path) (r : Root) (files : List File)
    (s t : St) (es : List Event) : Prop extends Held t q r files where
  path : Run B.resolve s branch t es
  localCalls : Locals seed es
  commands : es.map HostPort.Event.command = [1,9]
  status : t.regs R.code = (answer files).1
  count : t.regs R.w = (answer files).2.length
  boundSize : (answer files).2.length ≤ 786434
  payload : At t.mem 17825792 (answer files).2
  oldError : t.mem 75 = 26
  args : Arguments s t

def received (s : St) (files : List File) (g : RAM) :=
  readback (returned s files g) (answer files).1 (answer files).2.length

private theorem untouched (s : St) (files : List File) (g : RAM) (j : Fin 23)
    (ok : live j ∨ j = R.left ∨ j = R.free) : (received s files g).regs j = s.regs j := by
  have dif : j ≠ R.w ∧ j ≠ R.code ∧ j ≠ R.p ∧ j ≠ R.dst := by
    refine ⟨?_,?_,?_,?_⟩ <;> rintro rfl <;> revert ok <;> unfold live <;> decide
  simpa only [received,readback,setReg,HostPort.setReg,ite_eq_right dif.1,ite_eq_right dif.2.1]
    using regs s files g j dif.2.2.1 dif.2.2.2

private theorem preserve (h : Held s q r files) (snap : Snapshot true files) (g : RAM) :
    Held (received s files g) q r files := by
  have keep (i : Nat) (hi : i < 16777216) (nz : i ≠ 75) (off : i ≠ 9999) :
      (received s files g).mem i = s.mem i := by
    exact (low s files g hi off).trans (by rw [marked,Isa.upd,ite_eq_right nz])
  refine ⟨h.toFixed.keep (fun j hj => untouched s files g j (.inl hj)) ?_,At_frame h.data ?_,
    (untouched _ _ _ _ (.inr (.inr rfl))).trans h.free,(untouched _ _ _ _ (.inr (.inl rfl))).trans h.left⟩
  · intro i allowed
    unfold protectedCell at allowed
    exact keep i (by omega) (by omega) (by omega)
  · intro a lo hi
    have size : 400000 + (records files).length < 2497152 := room snap
    exact keep a (by omega) (by omega) (by omega)

theorem attempt (ok : LinuxSeed.verify seed = true) (h : Held s q r files)
    (snap : Snapshot true files) :
    ∃ t es, Attempt seed q r files s t es := by
  obtain ⟨y,done⟩ := ImportsGuest.verified_execute ok (Budget.entry _) snap (fresh snap)
  obtain ⟨_,_,addr,steps⟩ := done.steps
  have back := Returned.sparse (Large.fits (a := 2700000) (small snap)) addr steps
  let g := (view window y).mem
  have pre := h.input snap
  obtain ⟨a,b,path,rst,dispatch⟩ := invoke pre g
  have saved := preserve h snap g
  have base : (returned s files g).regs R.base = 17301504 :=
    (regs _ _ _ _ (by decide) (by decide)).trans h.base
  have same := guest s files g
  have width : (answer files).2.length ≤ 786434 := done.toReply.width
  have read := load base same (code := (answer files).1) (count := (answer files).2.length)
    done.status done.size
  refine ⟨received s files g,[a,b],saved,path.thenSilent read,?_,?_,rfl,rfl,width,
    map_span same (a := 1048576) done.data (by omega),low s files g (i := 75) (by decide) (by decide),?_⟩
  · intro ev hit
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
    rcases hit with rfl | rfl
    · exact .reset rst
    · exact back.served dispatch
  · simp only [List.map_cons,List.map_nil,rst.command,dispatch.command]
  · intro i cell
    unfold DriverWord at cell
    exact (low s files g (i := i) (by omega) (by omega)).trans
      (by rw [marked,Isa.upd,ite_eq_right (by omega)])

end Resolve
end FormLang.Stage2.HostedCompile
