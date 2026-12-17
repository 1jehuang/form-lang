import FormLang.Stage2.ImportsGuestExecution
import FormLang.Stage2.ImportsGuestLinux
import FormLang.Stage2.LinuxExecStage

/-!
# Slot 9 on the verified private Linux frame

`Native` records the actual fetched call and the response in decoded
terminal RAM. At this layer `Safe` is the explicit operand/address
obligation of the instruction transfer. It is not a termination or
result assumption. Staging witnesses the input boundary, not the host
launcher, device reset, file reads or ordinary CALL instruction.
-/
namespace FormLang.Stage2.ImportsGuest
open ProofJobs ProofImports SelfHost SelfHost.Stage1
open LinuxSeed (verify address imageBase guestWords)
open LinuxExec (Window Entry State view stage returnIP Steps)

variable {bs : Artifact.Bytes} {w : Window} {x y z : LinuxExec.State} {files : List File}
  {imports root : Cells} {t : St} {start ip n : Nat}

private theorem frame_fits (ok : Snapshot true files) : ∀ c ∈ frame files, c < 2^64 := by
  have field (xs : Cells) (valid : Bytes xs) : ∀ c ∈ xs ++ [0], c < 2^64 :=
    List.forall_mem_append.mpr ⟨fun c hc => Nat.lt_of_le_of_lt (valid c hc).2 (by decide),
      List.forall_mem_singleton.mpr (by decide)⟩
  intro c hc
  rcases List.mem_append.mp hc with member | last
  · obtain ⟨f,hf,row⟩ := List.mem_flatMap.mp member
    rw [List.append_assoc] at row
    obtain ⟨left,right⟩ := ok.bytes f hf
    exact List.forall_mem_append.mpr ⟨field _ left,field _ right⟩ c row
  · rw [List.mem_singleton.mp last]; decide

/-- Concrete qword staging on any Linux entry, including the final zero
which is supplied by the cleared arena on the production host path. -/
def install (w : Window) (x : LinuxExec.State) (files : List File) :=
  stage w (stage w x 2700000 (frame files)) 524284 [524288]

theorem installed (entry : Entry w x) (ok : Snapshot true files) :
    Entry w (install w x files) ∧ Input (named w (install w x files)) files := by
  have limit : (frame files).length ≤ 2097152 := ok.span
  have room : 2700000 + (frame files).length ≤ guestWords := by unfold guestWords; omega
  obtain ⟨staged,data⟩ := entry.staged room (frame_fits ok)
  have placed := staged.rel.store (a := 524284) (by decide) (UInt64.ofNat 524288)
  refine ⟨placed.toEntry,(placed.ram _ (by decide)).trans ?_,At_frame data ?_⟩
  · change Isa.upd (view w (stage w x 2700000 (frame files))).mem 524284
      (UInt64.ofNat 524288).toNat 524284 = 524288
    rw [Isa.upd,ite_eq_left rfl]
    decide
  · intro i lo hi
    exact (placed.ram i (by omega)).trans (ite_eq_right (by omega))

structure Native (bs : Artifact.Bytes) (w : Window) (x y : LinuxExec.State) (files : List File) :
    Prop extends Reply (named w y) (run true files) where
  fetched : ∃ t, Invocation bs w x y t ∧ Reply t (run true files)

theorem Invocation.native (call : Invocation bs w x y t) (out : Reply t (run true files)) :
    Native bs w x y files := by
  have bound := out.width
  exact ⟨⟨⟨(call.ram _ (by decide)).trans out.status,(call.ram _ (by decide)).trans out.size,
    call.at_mem out.data (by unfold guestWords; omega)⟩,out.batchBound⟩,t,call,out⟩

namespace Native

theorem steps (done : Native bs w x y files) :
    ∃ start n, address bs 9 = some (imageBase+start) ∧ Steps bs w.env start x returnIP y n := by
  obtain ⟨t,call,_⟩ := done.fetched
  obtain ⟨a,k,_,_,addr,_,_,path,_⟩ := call.execution
  exact ⟨a,k+1,addr,path⟩

theorem endpoint (done : Native bs w x y files) (ok : verify bs = true)
    (addr : address bs 9 = some (imageBase+start)) (competing : Steps bs w.env start x ip z n)
    (stop : LinuxExec.Boundary ip) : returnIP = ip ∧ y = z := by
  obtain ⟨t,call,_⟩ := done.fetched
  exact call.endpoint ok addr competing stop

theorem result (done : Native bs w x y files) (closed : Resolved true files imports root) :
    Result (named w y) imports root := by
  have out := done.toPublished
  rw [run_iff.mpr closed] at out
  exact out

end Native

/-- Forward existence from pre-call data, for all semantic outcomes. -/
theorem verified_execute_of_safe (ok : verify bs = true) (entry : Entry w x) (safe : Safe w x)
    (snap : Snapshot true files) (input : Input (named w x) files) :
    ∃ y, Native bs w x y files := by
  obtain ⟨t,path,out⟩ := execute snap input
  obtain ⟨y,call⟩ := verified_run ok entry safe path
  exact ⟨y,call.native out⟩

theorem verified_resolved_of_safe (ok : verify bs = true) (entry : Entry w x) (safe : Safe w x)
    (closed : Resolved true files imports root) (input : Input (named w x) files) :
    ∃ y t, Invocation bs w x y t ∧ Result (named w y) imports root := by
  obtain ⟨y,done⟩ := verified_execute_of_safe ok entry safe closed.snapshot input
  obtain ⟨t,call,_⟩ := done.fetched
  exact ⟨y,t,call,done.result closed⟩

theorem verified_return_of_safe (ok : verify bs = true) (entry : Entry w x) (safe : Safe w x)
    (snap : Snapshot true files) (input : Input (named w x) files)
    (addr : address bs 9 = some (imageBase+start)) (steps : Steps bs w.env start x returnIP y n) :
    Native bs w x y files := by
  obtain ⟨z,done⟩ := verified_execute_of_safe ok entry safe snap input
  exact (done.endpoint ok addr steps (.inl rfl)).2 ▸ done

end FormLang.Stage2.ImportsGuest
