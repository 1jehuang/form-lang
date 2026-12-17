import FormLang.Stage2.HostedCompileNativeInput
import FormLang.Stage2.ProofInboxCursor
import FormLang.Stage2.ImportsGuestNative

/-!
# Large-arena inputs to the two source guests of slot 23

The selector is written below both buffers. Slot 9 sees the extra zero
at the first *uncopied* location, from reset. Slot 16 sees the copied
pair of terminated sections. Neither guest needs any assumption on the
contents of the caller's old guest window.
-/
namespace FormLang.Stage2.HostedCompile
open SelfHost SelfHost.Stage1 ProofDriver
open LinuxExec.Staging (window)
open LinuxExec (view)
open LinuxSeed (guestWords)
open ProofImports (File Snapshot)
open ProofInbox (cursor records)

variable {files : List File} {xs : List Nat} {a : Nat} {m g : RAM} {s : St}

namespace Large

def input (a : Nat) (xs : List Nat) := write (Isa.upd (fun _ => 0) 524284 524288) a xs

theorem fits (small : ∀ c ∈ xs, c < 2^64) (i : Nat) (_ : i < guestWords) : input a xs i < 2^64 := by
  by_cases hit : a ≤ i ∧ i < a + xs.length
  · obtain ⟨j,hj,rfl⟩ : ∃ j, j < xs.length ∧ i = a+j := ⟨i-a,by omega,by omega⟩
    rw [input,write_at j hj]
    exact small _ (List.getElem_mem _)
  rw [input,write_out (by omega),Isa.upd]; split <;> decide

theorem actual (small : ∀ c ∈ xs, c < 2^64) :
    Same (view window (Budget.start (input a xs))).mem (input a xs) := fun i hi =>
  (Budget.word _ hi).trans (Nat.mod_eq_of_lt (fits small i hi))

theorem fields (lo : 524284 < a) (hi : a + xs.length < guestWords)
    (small : ∀ c ∈ xs, c < 2^64) :
    let m := (view window (Budget.start (input a xs))).mem
    m 524284 = 524288 ∧ At m a (xs ++ [0]) := by
  have same := actual (a := a) small
  have addr : At (input a xs) a (xs ++ [0]) := by
    refine At_append.mpr ⟨write_at,At_cons.mpr ⟨?_,At_nil _ _⟩⟩
    rw [input,write_out (.inr (Nat.le_refl _)),Isa.upd,ite_eq_right (by omega)]
  refine ⟨(same 524284 (by decide)).trans ?_,At_frame addr ?_⟩
  · rw [input,write_out (.inl lo)]; rfl
  intro i _ bound
  rw [List.length_append,List.length_singleton] at bound
  exact same i (by omega)

theorem terminated (xs : List Nat) (ok : ProofImports.Bytes xs) : ∀ c ∈ xs ++ [0], c < 2^64 :=
  List.forall_mem_append.mpr ⟨fun c hit => Nat.lt_of_le_of_lt (ok c hit).2 (by decide),
    List.forall_mem_singleton.mpr (by decide)⟩

end Large

namespace Resolve

abbrev input (files : List File) := Large.input 2700000 (records files)

theorem room (snap : Snapshot true files) : (cursor files).free < 2497152 := by
  have span : (records files ++ [0]).length ≤ 2097152 := snap.span
  simp only [List.length_append,List.length_singleton] at span
  change 400000 + (records files).length < _
  omega

theorem positive (snap : Snapshot true files) : 400000 < (cursor files).free := by
  have more := snap.nonempty
  cases files with
  | nil => exact (more rfl).elim
  | cons f fs => simp [cursor,records]; omega

theorem small (snap : Snapshot true files) : ∀ c ∈ records files, c < 2^64 := by
  intro c hc
  obtain ⟨f,hf,row⟩ := List.mem_flatMap.mp hc
  rw [List.append_assoc] at row
  obtain ⟨left,right⟩ := snap.bytes f hf
  exact List.forall_mem_append.mpr ⟨Large.terminated _ left,Large.terminated _ right⟩ c row

theorem fresh (snap : Snapshot true files) :
    ImportsGuest.Input (ImportsGuest.named window (Budget.start (input files))) files := by
  have size : 400000 + (records files).length < 2497152 := room snap
  obtain ⟨large,data⟩ := Large.fields (a := 2700000) (by decide)
    (by unfold guestWords; omega) (small snap)
  exact ⟨large,data⟩

end Resolve
end FormLang.Stage2.HostedCompile
