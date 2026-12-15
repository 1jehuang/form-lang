import FormLang.Architecture.ServiceResidentCallsPaid
import FormLang.Architecture.ServiceResidentWitnessImage

/-! Concrete non-vacuity on the resident ELF: one capture, two turns,
three owners, five frames and two invocations. The first invocation exhausts
its owner's balance on invalid code. The second runs an empty program at zero
fuel after a cancellation by another owner. Neither cancellation nor rejection
counts as a native call. -/
namespace FormLang.Architecture.ServiceResidentWitnessElf
open Backend.X64 Sys.KService
open Sys.KResident (Header Batch Entry Session play bank oracle oracle_iff)
open ServicePilotRecurring (counter Cleared)
open ServiceResidentCalls (Schedule Replay work reply)

private def head : Header := ⟨1,7,[(0,⟨0,0⟩),(1,⟨0,1⟩),(2,⟨0,0⟩)]⟩
private def first : Batch := ⟨3,[(0,[]),(1,Wire.encode ⟨1,0,0,[255],false⟩)]⟩
private def second : Batch := ⟨7,[(0,Wire.encode ⟨0,0,41,[],false⟩),
  (1,Wire.encode ⟨1,1,0,[1],false⟩),(2,Wire.encode ⟨2,0,0,[],true⟩)]⟩

private def firstTurn := play head.start first
private def secondTurn := play firstTurn.after second
private def log := firstTurn.entries ++ secondTurn.entries

private theorem capture : ∃ src dst, Session src dst head [first,second] log secondTurn.after := by
  have header : head.Valid := ⟨by decide,by decide,by decide,by decide,by decide +kernel,
    by simp [head,Sys.KResident.fits]⟩
  have a : first.Valid head head.start := ⟨by decide,by decide,by decide,by decide +kernel,
    by simp [first]; decide,by decide +kernel⟩
  have b : second.Valid head firstTurn.after := ⟨by decide,by decide,by decide,by decide +kernel,
    by simp [second]; decide,by decide +kernel⟩
  have run := Session.run header (.turn a (.turn b (.stop _)))
  rw [List.append_nil] at run
  exact ⟨_,_,run⟩

private theorem projection :
    log.map (fun e => (e.frame.owner,e.response)) =
      [(0,.rejected),(1,.invalid),(2,.cancelled),(0,.result 41),(1,.rejected)] ∧
    log.filterMap reply = [.invalid,.result 41] ∧
    (log.filterMap work).map (fun q => (q.owner,q.code.length)) = [(1,1),(0,0)] ∧
    log.map Entry.charge = [0,1,0,0,0] := by decide +kernel

/-- No image checks, successful guest paths, oracle acceptance or admissible
requests are hypotheses. Only the small *wire* log is evaluated concretely. -/
theorem mixed_calls (ram : BootByteWalk.Bytes) (x : XSt) (f : Schedule) :
    ∃ src dst h a b es last y n, oracle src = some dst ∧ Session src dst h [a,b] es last ∧
      Replay resident ram f x (bank h.accounts) es (bank last.accounts) y n ∧
      es.map (fun e => (e.frame.owner,e.response)) =
        [(0,.rejected),(1,.invalid),(2,.cancelled),(0,.result 41),(1,.rejected)] ∧
      es.filterMap reply = [.invalid,.result 41] ∧
      (es.filterMap work).map (fun q => (q.owner,q.code.length)) = [(1,1),(0,0)] ∧
      es.map Entry.charge = [0,1,0,0,0] ∧ counter y = 2 ∧ 6 ≤ n ∧ n ≤ 251 ∧ Cleared y := by
  obtain ⟨src,dst,run⟩ := capture
  obtain ⟨y,n,p,count,_⟩ := ServiceResidentCalls.session resident_image ram x f run
  obtain ⟨entries,answers,requests,charge⟩ := projection
  have calls : (log.filterMap work).length = 2 := by
    simpa using congrArg List.length requests
  have lo := p.result.cost.1
  have hi := p.cost
  rw [calls] at lo count
  rw [charge,calls] at hi
  refine ⟨src,dst,head,first,second,log,secondTurn.after,y,n,oracle_iff.mpr ⟨_,_,_,_,run⟩,run,p,
    entries,answers,requests,charge,count,lo,hi,p.result.clean ?_⟩
  intro empty
  rw [empty] at calls
  contradiction

#print axioms mixed_calls

end FormLang.Architecture.ServiceResidentWitnessElf
