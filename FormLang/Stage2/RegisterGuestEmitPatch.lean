import FormLang.Stage2.RegisterGuestWireLink
import FormLang.Stage2.RegisterGuestEmitTables

/-! Execute `row` up to `opcode`. Index loads take place after the sign
store, so the proof checks nonaliasing for both the current instruction
and every legal target. A missing label halts before either store. -/
namespace FormLang.Stage2.RegisterGuest.Emit
open Isa SelfHost SelfHost.Stage1
open NamedControl (ptr)
open Wire (Row)

variable {s t : St} {k i last : Nat} {r : Row} {d : Dict} {tab addr : NamedControl.Table}

structure Patched (s t : St) (inst : Instr) : Prop where
  pc : t.regs R.pc = s.regs R.pc
  p : t.regs R.p = s.regs R.p
  cursor : t.regs R.cursor = s.regs R.cursor
  start : t.regs R.start = s.regs R.start
  data : At t.mem (s.regs R.p) (encode inst)
  same : ∀ a, a ≠ s.regs R.p + 1 → a ≠ s.regs R.p + 2 → t.mem a = s.mem a

private theorem clear {inst : Instr} {a b c : Nat} (ok : Wire.Clear inst)
    (enc : encode inst = [7,a,b,c]) : a = 0 := by
  cases inst with
  | basic x => cases x <;> simp [encode] at enc
  | bz => simp [encode] at enc
  | jmp j =>
    have eq : j = 2 := ok
    subst j
    exact (List.cons.inj (List.cons.inj enc).2).1.symm

private theorem fixed {inst : Instr} (more : s.regs R.p ≠ s.regs R.pc)
    (ok : Wire.Clear inst) (data : At s.mem (s.regs R.p) (encode inst)) :
    ∃ t, Run B.row s B.opcode t ∧ Patched s t inst := by
  by_cases op : s.mem (s.regs R.p) = 7
  · have zero : s.mem (s.regs R.p+1) = 0 := by
      obtain ⟨tag,a,b,c,enc⟩ := encode_eq inst
      rw [enc,At_cons,At_cons] at data
      rw [← data.1,op] at enc
      exact data.2.1.trans (clear ok enc)
    have jump : ¬ s.mem (s.regs R.p) ≠ 7 := fun ne => ne op
    exact ⟨setReg s R.name (s.mem (s.regs R.p+1)),Run.no (decide_eq_false more)
      (Run.no (decide_eq_false jump) (Run.assign (Run.yes (l := .opcode)
        (decide_eq_true zero) Run.refl))),⟨rfl,rfl,rfl,rfl,data,fun _ _ _ => rfl⟩⟩
  · exact ⟨s,Run.no (decide_eq_false more) (Run.yes (l := .opcode) (decide_eq_true op) Run.refl),
      ⟨rfl,rfl,rfl,rfl,data,fun _ _ _ => rfl⟩⟩

private def looked (s : St) : St :=
  let name := s.mem (s.regs R.p+1)
  setReg (setReg s R.name name) R.target (s.mem (name+4))

/-- The suffix beginning just after the target load, before its zero test. -/
private def choose : Cursor :=
  .branch ⟨.reg R.target,.eq,.lit 0⟩ Label.halt.bytes ::
  .branch ⟨.reg R.target,.lt,.reg R.p⟩ Label.backward.bytes :: B.forward

private theorem lookup {x : NamedParse.Bytes} (more : s.regs R.p ≠ s.regs R.pc)
    (data : At s.mem (s.regs R.p) [7,d x,0,0]) (tag : 2000000 ≤ d x)
    (value : s.mem (d x+4) = tab x) :
    Run B.row s choose (looked s) ∧ (looked s).regs R.target = tab x := by
  rw [At_cons,At_cons] at data
  have op : ¬ s.mem (s.regs R.p) ≠ 7 := fun ne => ne data.1
  have nz : s.mem (s.regs R.p+1) ≠ 0 := by rw [data.2.1]; omega
  refine ⟨Run.no (decide_eq_false more) (Run.no (decide_eq_false op)
    (Run.assign (Run.no (decide_eq_false nz) (Run.assign Run.refl)))),?_⟩
  change s.mem (s.mem (s.regs R.p+1)+4) = _
  rw [data.2.1,value]

private def put (s : St) (sign mag : Nat) :=
  store (store s (s.regs R.p+1) sign) (s.regs R.p+2) mag

private theorem put_ok {inst : Instr} {sign mag name : Nat}
    (data : At s.mem (s.regs R.p) [7,name,0,0]) (enc : encode inst = [7,sign,mag,0]) :
    Patched s (put (looked s) sign mag) inst := by
  have p : (looked s).regs R.p = s.regs R.p := rfl
  have same (a) (one : a ≠ s.regs R.p+1) (two : a ≠ s.regs R.p+2) :
      (put (looked s) sign mag).mem a = s.mem a := by
    rw [put,store_mem,store_mem,p,ite_eq_right two,ite_eq_right one]; rfl
  refine ⟨rfl,rfl,rfl,rfl,?_,same⟩
  rw [enc,At_cons,At_cons,At_cons,At_cons]
  rw [At_cons,At_cons,At_cons,At_cons] at data
  refine ⟨(same _ (by omega) (by omega)).trans data.1,?_,?_,
    (same _ (by omega) (by omega)).trans data.2.2.2.1,At_nil _ _⟩
  · rw [put,store_mem,store_mem,p,ite_eq_right (show s.regs R.p+1 ≠ s.regs R.p+2 by omega),
      ite_eq_left rfl]
  · rw [put,store_mem,p,show s.regs R.p+1+1 = s.regs R.p+2 from rfl,ite_eq_left rfl]

private theorem indices (sign : Nat) (idx : Indexed s.mem last)
    (p : s.regs R.p = ptr k) (dest : s.regs R.target = ptr i) (atRow : k < last)
    (within : i ≤ last) :
    let u := store s (s.regs R.p+1) sign
    u.mem (s.regs R.p + 100000) = k ∧ u.mem (s.regs R.target + 100000) = i := by
  dsimp only
  rw [store_mem,store_mem,p,dest,ite_eq_right (by unfold ptr; omega),ite_eq_right (by unfold ptr; omega)]
  exact ⟨idx _ (Nat.le_of_lt atRow),idx _ within⟩

private theorem backward (idx : Indexed s.mem last)
    (p : s.regs R.p = ptr k) (dest : s.regs R.target = ptr i) (atRow : k < last)
    (within : i ≤ last) : Run B.backward s B.opcode (put s 1 (k-i)) := by
  let u := store s (s.regs R.p+1) 1
  have path : Run B.backward s B.opcode (put s 1
      (u.mem (s.regs R.p+100000) - u.mem (s.regs R.target+100000))) :=
    Run.store (Run.store (Run.label Run.refl))
  obtain ⟨a,b⟩ := indices 1 idx p dest atRow within
  unfold u at path
  rwa [a,b] at path

private theorem forward (idx : Indexed s.mem last)
    (p : s.regs R.p = ptr k) (dest : s.regs R.target = ptr i) (atRow : k < last)
    (within : i ≤ last) : Run B.forward s B.opcode (put s 0 (i-k)) := by
  let u := store s (s.regs R.p+1) 0
  have path : Run B.forward s B.opcode (put s 0
      (u.mem (s.regs R.target+100000) - u.mem (s.regs R.p+100000))) :=
    Run.store (Run.store (Run.jump (l := .opcode) Run.refl))
  obtain ⟨a,b⟩ := indices 0 idx p dest atRow within
  unfold u at path
  rwa [a,b] at path

theorem patch (pc : s.regs R.pc = ptr last) (p : s.regs R.p = ptr k)
    (atRow : k < last) (idx : Indexed s.mem last)
    (data : At s.mem (s.regs R.p) (r.cells d))
    (label : ∀ x, r = .ref x → 2000000 ≤ d x ∧ s.mem (d x+4) = tab x)
    (proper : r.Proper tab addr last) (hit : r.bound tab = true) :
    ∃ t, Run B.row s B.opcode t ∧ Patched s t (r.instr addr k) := by
  have more : s.regs R.p ≠ s.regs R.pc := by rw [p,pc]; unfold ptr; omega
  cases r with
  | fixed inst => exact fixed more proper data
  | ref x =>
    obtain ⟨tag,value⟩ := label x rfl
    obtain ⟨path,target⟩ := lookup more data tag value
    have nz : tab x ≠ 0 := of_decide_eq_true hit
    obtain ⟨dest,within⟩ := proper nz
    have go : (looked s).regs R.target ≠ 0 := target ▸ nz
    have dest' := target.trans dest
    have enc := (NamedControl.patch_rows atRow within).2
    by_cases lt : addr x < k
    · have dir : (looked s).regs R.target < (looked s).regs R.p := by
        change _ < s.regs R.p; rw [dest',p]; unfold ptr; omega
      rw [ite_eq_left lt] at enc
      exact ⟨_,path.trans (Run.no (decide_eq_false go) (Run.yes (l := .backward)
        (decide_eq_true dir) (backward idx p dest' atRow within))),put_ok data enc⟩
    · have dir : ¬ (looked s).regs R.target < (looked s).regs R.p := by
        change ¬ _ < s.regs R.p; rw [dest',p]; unfold ptr; omega
      rw [ite_eq_right lt] at enc
      exact ⟨_,path.trans (Run.no (decide_eq_false go) (Run.no
        (decide_eq_false dir) (forward idx p dest' atRow within))),put_ok data enc⟩

theorem missing (more : s.regs R.p ≠ s.regs R.pc) (data : At s.mem (s.regs R.p) (r.cells d))
    (label : ∀ x, r = .ref x → 2000000 ≤ d x ∧ s.mem (d x+4) = tab x)
    (miss : r.bound tab ≠ true) :
    ∃ t, Run B.row s B.halt t ∧ t.mem = s.mem ∧ t.regs R.cursor = s.regs R.cursor ∧
      t.regs R.start = s.regs R.start := by
  cases r with
  | fixed => exact False.elim (miss rfl)
  | ref x =>
    obtain ⟨tag,value⟩ := label x rfl
    obtain ⟨path,target⟩ := lookup more data tag value
    have zero : tab x = 0 := by simpa [Row.bound] using miss
    exact ⟨_,path.trans (Run.yes (l := .halt) (decide_eq_true (target.trans zero)) Run.refl),
      rfl,rfl,rfl⟩

end FormLang.Stage2.RegisterGuest.Emit
