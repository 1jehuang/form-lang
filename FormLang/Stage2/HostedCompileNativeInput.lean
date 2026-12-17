import FormLang.Stage2.HostedCompileGuest
import FormLang.Stage2.ProofBudgetMemory
import FormLang.Stage2.RegisterGuestResult
import FormLang.Stage2.LinuxExecDecision

/-!
# Physical decisions on exactly the fresh compiler and assembler requests

Both inputs are counted copies into zero RAM, not new stage operations.
The following cell supplies a NUL. An earlier one ends the visible input,
even if the caller has copied more cells. The response is the view of the
terminal physical state, including for rejected or truncated texts.
-/
namespace FormLang.Stage2.HostedCompile
open ProofDriver (RAM Same Invocation write write_at write_out)
open ProofDriver.Budget (start)
open LinuxExec.Staging (window)
open LinuxExec (State Steps view returnIP)
open LinuxSeed (address imageBase guestWords verify)
open RegisterGuest (visible visible_input visibility)
open SelfHost SelfHost.Stage1

variable {seed : Artifact.Bytes} {xs : List Nat} {s : St} {m : RAM}

abbrev sourceRAM (xs : List Nat) := write (fun _ => 0) 524288 xs

/-- A canonical execution is enough to construct an invocation replayable
at the actual command site. -/
theorem Returned.sparse {slot a n : Nat} {y : State}
    (fits : ∀ i, i < guestWords → m i < 2^64)
    (addr : address seed slot = some (imageBase+a))
    (ran : Steps seed window.env a (start m) returnIP y n) :
    Returned seed slot m (view window y).mem := by
  refine ⟨⟨window,start m,a,n,y⟩,ProofDriver.Budget.entry _,ProofDriver.Budget.fresh _,?_,
    addr,ran,fun _ _ => rfl⟩
  intro i hi
  exact (ProofDriver.Budget.word m hi).trans (Nat.mod_eq_of_lt (fits i hi))

theorem source_fits (fits : ∀ c ∈ xs, c < 2^64) (i : Nat) (_ : i < guestWords) :
    sourceRAM xs i < 2^64 := by
  by_cases hit : 524288 ≤ i ∧ i < 524288 + xs.length
  · obtain ⟨j,hj,rfl⟩ : ∃ j, j < xs.length ∧ i = 524288+j := ⟨i-524288,by omega,by omega⟩
    rw [sourceRAM,write_at j hj]
    exact fits _ (List.getElem_mem _)
  rw [sourceRAM,write_out (by omega)]
  decide

theorem source_input (len : xs.length ≤ 131072) (fits : ∀ c ∈ xs, c < 2^64) :
    At (view window (start (sourceRAM xs))).mem 524288 (xs ++ [0]) := by
  have frame : At (sourceRAM xs) 524288 (xs ++ [0]) := by
    exact At_append.mpr ⟨write_at,At_cons.mpr ⟨write_out (.inr (Nat.le_refl _)),At_nil _ _⟩⟩
  refine At_frame frame ?_
  intro i lo hi
  rw [List.length_append,List.length_singleton] at hi
  have small : i < guestWords := by unfold guestWords; omega
  exact (ProofDriver.Budget.word _ small).trans (Nat.mod_eq_of_lt (source_fits fits i small))

theorem Assemble.decision (ok : verify seed = true) (len : xs.length ≤ 131072)
    (fits : ∀ c ∈ xs, c < 2^64) :
    ∃ g, Returned seed 8 (sourceRAM xs) g ∧ RegisterGuest.Report (visible xs) g := by
  obtain ⟨_,_,call,report⟩ := RegisterGuest.verified_decision ok (ProofDriver.Budget.entry _)
    (source_input len fits)
  obtain ⟨_,_,_,_,addr,_,_,steps,_⟩ := call.execution
  exact ⟨_,Returned.sparse (source_fits fits) addr steps,report⟩

theorem Raw.decision (ok : verify seed = true) (len : xs.length ≤ 131072)
    (small : ∀ c ∈ xs, c < 2^32) :
    ∃ g, Returned seed 7 (sourceRAM xs) g ∧ NativeBootstrap.Compilation (visible xs) g := by
  have fits : ∀ c ∈ xs, c < 2^64 := fun c h => Nat.lt_trans (small c h) (by decide)
  obtain ⟨_,_,shape⟩ := visibility xs
  have lengths := congrArg List.length shape
  simp only [List.length_append,List.length_singleton] at lengths
  have input : NativeBootstrap.Loaded (visible xs) (view window (start (sourceRAM xs))) :=
    ⟨(visibility xs).1,by unfold Resource.maxText; omega,
      visible_input (source_input len fits)⟩
  obtain ⟨_,_,_,_,addr,steps,_,report⟩ := LinuxExec.verified_decision ok (ProofDriver.Budget.entry _)
    input (fun c h => small c (List.takeWhile_subset _ h))
  exact ⟨_,Returned.sparse (source_fits fits) addr steps,report⟩

theorem visible_all (clean : ∀ c ∈ xs, c ≠ 0) : visible xs = xs := by
  induction xs with
  | nil => rfl
  | cons c xs ih =>
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp clean
    simp [visible,head,show xs.takeWhile (· != 0) = xs from ih tail]

end FormLang.Stage2.HostedCompile
