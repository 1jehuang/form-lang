import FormLang.Stage2.LinuxExecMemory

/-! Concrete non-vacuity witnesses for the guest-call preconditions.
`stage` also works on any existing `Entry` and uses only ordinary qword
stores to the guest arena. This constructs a permitted initial state. It
does not claim execution of the host loader or launcher. -/
namespace FormLang.Stage2.LinuxExec
open Hardware MemoryAccess LinuxSeed
open SelfHost (At)

def stage (w : Window) (x : State) : Nat → List Nat → State
  | _, [] => x
  | a, v :: vs =>
    let y := stage w x (a+1) vs
    {y with mem := w.put y.mem (arena a) (UInt64.ofNat v).toNat}

theorem Entry.staged {w x a vs} (entry : Entry w x) (room : a + vs.length ≤ guestWords)
    (fits : ∀ v ∈ vs, v < 2^64) :
    Entry w (stage w x a vs) ∧ At (view w (stage w x a vs)).mem a vs := by
  induction vs generalizing a with
  | nil => exact ⟨entry,fun _ hi => by simp at hi⟩
  | cons v vs ih =>
    rw [List.length_cons] at room
    rw [List.forall_mem_cons] at fits
    obtain ⟨tail,data⟩ := ih (a := a+1) (by omega) fits.2
    have stored := tail.rel.store (a := a) (by omega) (UInt64.ofNat v)
    refine ⟨stored.toEntry,?_⟩
    intro i hi
    rw [List.length_cons] at hi
    refine (stored.ram (a+i) (by omega)).trans ?_
    cases i with
    | zero =>
      change Isa.upd _ a _ a = v
      rw [Isa.upd, ite_eq_left rfl, UInt64.toNat_ofNat', Nat.mod_eq_of_lt fits.1]
    | succ i =>
      change Isa.upd _ a _ (a+(i+1)) = _
      rw [Isa.upd, ite_eq_right (by omega), List.getElem_cons_succ,
        show a+(i+1) = a+1+i by omega]
      exact data i (by omega)

namespace Staging

/-- One permitted data translation. Neighboring virtual bytes are *not*
contiguous in RAM. The private bank straddles a virtual page boundary. -/
def stack := 0x21000fd0
def phys (a : Nat) := 2*a + 1
def env : Env := ⟨2^47,2^48,fun a => some ⟨phys a,true,true,.ram⟩⟩
def ps (a : Nat) := List.range' (phys a) 8 2

private theorem span {a} (h : Owned stack a ∨ a = stack) : a+8 ≤ 2^47 ∧ a % 8 = 0 := by
  rcases h with own | rfl
  · cases own <;> simp only [bank,stack,arena,guestBase,guestWords] at * <;> omega
  · decide

private theorem translated {a} (k : Access) (h : Owned stack a ∨ a = stack) :
    resolve env k a 8 = .ok (ps a) := by
  apply (resolve_ok_iff ..).mpr
  refine ⟨List.length_range',?_⟩
  intro i hi
  unfold ps at hi ⊢
  rw [List.getElem_range']
  rw [List.length_range'] at hi
  have bound := (span h).1
  have va : ¬a+i ≥ 2^47 := by omega
  have pa : ¬phys (a+i) ≥ 2^48 := by unfold phys; omega
  have eq : phys (a+i) = phys a + 2*i := by unfold phys; omega
  rw [← eq]
  cases k <;> simp [check,env,va,pa] <;> rfl

def window : Window where
  env := env
  sp := stack
  above := by decide
  canonical := by decide
  ps := ps
  read := fun _ h => translated .read h
  write := fun _ h => translated .write (.inl h)
  distinct := fun _ _ => List.nodup_range' 2
  apart := by
    intro a b ha hb diff p hpb hpa
    obtain ⟨i,hi,e⟩ := List.mem_range'.mp hpb
    obtain ⟨j,hj,d⟩ := List.mem_range'.mp hpa
    have left := (span (.inl ha)).2
    have right := (span hb).2
    unfold phys at e d
    omega

def initial (ram : Ram) : State where
  reg := fun r => UInt64.ofNat (match r with
    | .rsp => stack | .rbp => stack+104 | .r14 => guestWords | .r15 => guestBase | _ => 42)
  mem := encode ram (imageBase+returnIP) (ps stack)
  df := false
  cf := true
  zf := true

theorem entry (ram : Ram) : Entry window (initial ram) := by
  refine ⟨rfl,rfl,rfl,rfl,rfl,?_⟩
  change MemoryAccess.decode (encode ram _ (ps stack)) (ps stack) = _
  rw [ps, YmmMemory.decode_encode _ _ _ (List.nodup_range' 2), List.length_range']
  decide

/-- One and the same translation works for every such staged input, with
arbitrary prior RAM. There is no assumption of a successful guest run. -/
theorem input {a : Nat} {vs : List Nat} (room : a + vs.length ≤ guestWords)
    (fits : ∀ v ∈ vs, v < 2^64) (ram : Ram) :
    Entry window (stage window (initial ram) a vs) ∧
      At (view window (stage window (initial ram) a vs)).mem a vs :=
  (entry ram).staged room fits

end Staging
end FormLang.Stage2.LinuxExec
