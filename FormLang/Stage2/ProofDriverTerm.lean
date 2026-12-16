import FormLang.Stage2.ProofDriver
import FormLang.Stage2.TermGuestCarry

/-! Bridge from actual Linux checker calls (including slot 11) to slot 21.
Even without knowing whether the module or this term job will succeed,
`term_result` relates each physical commit or failure index to the exact
counted action frame saved by the caller. -/
namespace FormLang.Stage2.ProofDriver
open Artifact (Bytes)
open LinuxSeed
open LinuxExec (Entry view Steps returnIP)

/-- Exact input and output RAM of each reached call, from CALL entry to
RET. The only arithmetic safety cut is on the named term program. -/
def Executed (bs : Bytes) (h : RAM) (io : Ports) : Prop :=
  ∀ j, Called h io j → ∃ w x start n y,
    Entry w x ∧ Same (view w x).mem (restore h (frame h io j)) ∧
    (j.kind = 3 → Backend.Rv64.ReachableSafe TermGuest.program.code guestWords 0 (view w x)) ∧
    address bs (parser j.kind + 1) = some (imageBase + start) ∧
    Steps bs w.env start x returnIP y n ∧ Same (checked h io j) (view w y).mem

/-- The native alternative checks the ADD carry flags over the same `n`
primitive instructions from the same entry. Only slot 11 requires this
extra check. There is no abstract Form address-safety premise here. -/
def CheckedCalls (bs : Bytes) (h : RAM) (io : Ports) : Prop :=
  ∀ j, Called h io j → ∃ w x start n y,
    Entry w x ∧ Same (view w x).mem (restore h (frame h io j)) ∧
    (j.kind = 3 → TermGuest.checkAdds bs w.env n start x = true) ∧
    address bs (parser j.kind + 1) = some (imageBase + start) ∧
    Steps bs w.env start x returnIP y n ∧ Same (checked h io j) (view w y).mem

variable {bs : Bytes} {h : RAM} {io : Ports} {j : ProofJobs.Job}

theorem CheckedCalls.executed (calls : CheckedCalls bs h io) (verified : verify bs = true) :
    Executed bs h io := by
  intro j reached
  obtain ⟨w,x,start,n,y,entry,same,adds,addr,steps,out⟩ := calls j reached
  refine ⟨w,x,start,n,y,entry,same,?_,addr,steps,out⟩
  intro term
  rw [term] at addr
  exact TermGuest.safe_of_check verified entry addr steps (adds term)

/-- The address is read from the parser/checker pair in the actual job.
Even a shorter successful commit prefix cannot change the RAM that the
caller uses to decide the count guard. -/
theorem Executed.returned (calls : Executed bs h io) (verified : verify bs = true) :
    Returned bs h io := by
  constructor
  · intro j reached _
    obtain ⟨w,x,start,n,y,entry,same,_,addr,steps,out⟩ := calls j reached
    exact ⟨w,x,entry,same,start,n,y,addr,steps,(out _ (by decide)).symm⟩
  · intro j reached term flag
    obtain ⟨w,x,start,n,y,entry,same,safe,addr,steps,out⟩ := calls j reached
    rw [term] at addr
    obtain ⟨u,left,path,_,agrees⟩ := TermGuest.accept_of_return verified entry (safe term) addr steps
      ((out _ (by decide)).symm.trans flag)
    exact ⟨_,u,left,same,path,fun a hi => (out a hi).trans (agrees a hi)⟩

theorem CheckedCalls.returned (calls : CheckedCalls bs h io) (verified : verify bs = true) :
    Returned bs h io := (calls.executed verified).returned verified

private theorem counted_words {m : RAM} {w : ProofJobs.Cells} (here : SelfHost.At m 524288 w)
    (len : w[0]?.getD 0 + w[0]?.getD 0 + 1 = w.length) : TermHeap.words m = w := by
  have header : m 524288 = w[0]?.getD 0 := by
    cases w with
    | nil => contradiction
    | cons => exact (SelfHost.Stage1.At_cons.mp here).1
  apply List.ext_getElem
  · rw [TermHeap.words,List.length_cons,TermHeap.pairs_length,header]; omega
  · intro i hi hj
    exact (TermHeap.words_at m i hi).symm.trans (here i hj)

private theorem take_pairs {i n : Nat} (m : RAM) (pc : Nat) (bound : i ≤ n) :
    (TermHeap.pairs m pc n).take (2*i) = TermHeap.pairs m pc i := by
  induction i generalizing pc n with
  | zero => rfl
  | succ i ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [Nat.mul_succ,TermHeap.pairs,TermHeap.pairs,List.take_succ_cons,List.take_succ_cons,
        ih _ (Nat.le_of_succ_le_succ bound)]

/-- From just an *attempted* checker call. Rejection reports the number
of commits in an actual prefix plus one. On acceptance the returned table
length, number of commit opcodes, job heading and status word agree. No
source preflight or assumed table size is needed for these conclusions. -/
theorem Executed.term_result (calls : Executed bs h io) (verified : verify bs = true)
    (reached : Called h io j) (term : j.kind = 3) :
    let words := frame h io j
    let result := checked h io j
    ∃ m, Same m (restore h words) ∧ TermHeap.profile m = ProofTerms.mode (large (h 12012)) ∧
      TermHeap.words m = words ∧
      ((result 524287 = 0 ∧ attempt h io j = some ⟨4,3,0,result 524286⟩ ∧
        result 524286 ≤ 16385 ∧ ∃ i, 2*i ≤ words.tail.length ∧
          result 524286 = (TermKernel.commits (words.tail.take (2*i))).length + 1) ∨
       (result 524287 = 1 ∧ result 524286 = j.names.length ∧ attempt h io j = none ∧
        ∃ u left ds, Same result u.mem ∧ TermHeap.Verified m u left ds ∧ ds.length = j.names.length)) := by
  obtain ⟨w,x,start,n,y,entry,same,safe,addr,steps,out⟩ := calls j reached
  rw [term] at addr
  obtain ⟨t,post,answer⟩ := TermGuest.verified_return verified entry (safe term) addr steps
  have result : Same (checked h io j) t.mem := fun i hi => (out i hi).trans (post.ram i hi)
  obtain ⟨⟨_,size⟩,_,_,_,len,_,commits⟩ := (term_guard term).mp (precheck_iff.mp reached.2).2.2
  have room : 524288 + (frame h io j).length ≤ guestWords := by unfold guestWords; omega
  have wire := counted_words (same.input room) len
  refine ⟨_,same,?_,wire,?_⟩
  · rw [ProofTerms.profile_iff,same _ (by decide),checker_fresh.selected,large,beq_iff_eq]
  rcases answer with ⟨zero,limit,i,hi,index⟩ | ⟨u,left,path,agrees⟩
  · have bit := (result _ (by decide)).trans zero
    refine .inl ⟨bit,by simp [attempt,reached.2,bit,term],
      Nat.le_trans (Nat.le_of_eq (result 524286 (by decide))) limit,i,?_,?_⟩
    · rw [←wire,TermHeap.words,List.tail_cons,TermHeap.pairs_length]; omega
    · rw [←wire,TermHeap.words,List.tail_cons,take_pairs _ _ hi]
      exact (result _ (by decide)).trans index
  · obtain ⟨ds,verifiedHeap⟩ := path.sound
    have count := congrArg List.length verifiedHeap.kinds
    rw [List.length_map,wire,commits] at count
    rw [agrees] at result
    have bit := (result _ (by decide)).trans verifiedHeap.flag
    have size := (result _ (by decide)).trans (verifiedHeap.count.trans count)
    exact .inr ⟨bit,size,attempt_iff.mpr ⟨reached.2,bit,fun _ => size⟩,u,left,ds,result,verifiedHeap,count⟩

/-- Keeping the observed call as data fixes the particular execution in
which a residual carry would have to occur. No reading of skipped jobs. -/
structure Invocation where
  window : LinuxExec.Window
  initial : LinuxExec.State
  start : Nat
  count : Nat
  final : LinuxExec.State

def NativeCalls (bs : Bytes) (h : RAM) (io : Ports) (record : ProofJobs.Job → Invocation) : Prop :=
  ∀ j, Called h io j →
    let r := record j
    Entry r.window r.initial ∧ Same (view r.window r.initial).mem (restore h (frame h io j)) ∧
    address bs (parser j.kind + 1) = some (imageBase + r.start) ∧
    Steps bs r.window.env r.start r.initial returnIP r.final r.count ∧
    Same (checked h io j) (view r.window r.final).mem

def Carry (bs : Bytes) (h : RAM) (io : Ports) (record : ProofJobs.Job → Invocation) : Prop :=
  ∃ j, Called h io j ∧ j.kind = 3 ∧
    let r := record j
    TermGuest.Wrapped bs r.window.env r.start r.initial r.count r.final

variable {record : ProofJobs.Job → Invocation}

/-- No arithmetic-safety, guest-bit, or parser-success hypothesis. The only
alternative to discharging all checker obligations is an actual x86 ADD
with carry, including its prefix and suffix within the reached slot 11. -/
theorem NativeCalls.checked_or_wrapped (calls : NativeCalls bs h io record) :
    CheckedCalls bs h io ∨ Carry bs h io record := by
  by_cases bad : Carry bs h io record
  · exact .inr bad
  left
  intro j reached
  obtain ⟨entry,input,addr,steps,out⟩ := calls j reached
  refine ⟨_,_,_,_,_,entry,input,?_,addr,steps,out⟩
  intro term
  rw [← Bool.not_eq_false]
  exact fun fail => bad ⟨j,reached,term,TermGuest.wrap_of_check steps fail⟩

theorem NativeCalls.authorize_or_wrapped {big : Bool} {files : ProofGate.Files} {p : ProofSource.Plan}
    (calls : NativeCalls bs h io record) (verified : verify bs = true) (profile : large (h 12012) = big)
    (src : ProofGate.From big files p) (input : Input h p.emit) :
    (authorize h io p = true ↔ verdict h io = 1 ∧
      ProofGate.replay big files (snapshot h) (transcript h io p.emit.language) = true) ∨
      Carry bs h io record := by
  rcases calls.checked_or_wrapped with checked | wrapped
  · exact .inl (authorize_iff verified profile src input (checked.returned verified))
  · exact .inr wrapped

end FormLang.Stage2.ProofDriver
