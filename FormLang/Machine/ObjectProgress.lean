import FormLang.Machine.Arena

namespace FormLang.Machine.ObjectProgress
open Obj Isa Proc
variable {file : Bytes} {C : List Instr} {m : Mode} {c : Call} {o : Result}
  {l : Locations} {obj : ByteArray} {sym : String}

private theorem cover {header} (a : Certificate file C header m o l) (n : Nat)
    {pc s t} (bound : pc ≤ C.length) (rel : Rel c m s t) (D : Defined C m c pc s) :
    ∃ q z k, Path C m c pc s q z k ∧ (n ≤ k ∨ q = C.length) := by
  induction n generalizing pc s t with
  | zero => exact ⟨_,_,_,.refl,.inl (Nat.zero_le _)⟩
  | succ n ih =>
    by_cases e : pc = C.length
    · exact ⟨_,_,_,.refl,.inr e⟩
    have lt : pc < C.length := by omega
    have rd := List.getElem?_eq_getElem lt
    have sep := D .refl rd
    obtain ⟨hi,_,_,r⟩ := a.row rd sep rel
    obtain ⟨q,z,k,path,h⟩ := ih hi r (fun p => D (.step rd sep p))
    have pos := cost_pos m C[pc]
    exact ⟨q,z,_,.step rd sep path,by omega⟩

private theorem shorter {n k p t} (le : n ≤ k) (h : run file k 0 c.caller = some (p,t)) :
    ∃ q u, run file n 0 c.caller = some (q,u) := by
  rw [← Nat.add_sub_of_le le,run_add] at h
  cases e : run file n 0 c.caller with
  | none => simp [e] at h
  | some x => exact ⟨x.1,x.2,rfl⟩

/-- At exactly the pre-RET exit count the run still succeeds. The proof
    applies to either admitted entry sequence without changing its cost. -/
private theorem steps {header} (a : Certificate file C header m o l)
    (base : linear c.caller header = linear c.caller (lead m c.gp))
    (D : Defined C m c 0 (inputs m c)) (n : Nat) :
    (∃ p t, run file n 0 c.caller = some (p,t)) ∨
    ∃ k < n, ∃ r, Exit file 0 c.caller k r ∧
      ∃ z j, Path C m c 0 (inputs m c) C.length z j ∧
        k = header.length + j + (epilogue m o).length ∧ Returned c m o z r := by
  have init := entry_correct a.mode c
  obtain ⟨q,z,j,path,h⟩ := cover a n (Nat.zero_le _) init D
  rcases h with le | rfl
  · obtain ⟨u,b,_⟩ := a.body path init
    left
    apply shorter (Nat.le_trans le (Nat.le_add_left j header.length)) (p := l q) (t := u)
    rw [run_add,scanned a.entry,base]
    exact b
  · obtain ⟨r,ex,out⟩ := a.forward base path
    by_cases lt : header.length + j + (epilogue m o).length < n
    · exact .inr ⟨_,lt,r,ex,z,j,path,rfl,out⟩
    obtain ⟨_,_,_,exec,_⟩ := ex
    exact .inl (shorter (Nat.le_of_not_gt lt) exec)

theorem progress (ok : accept obj sym C c.gp o = true)
    (D : Defined C (ObjectMap.assign C o.regs) c 0 (inputs (ObjectMap.assign C o.regs) c)) :
    let m := ObjectMap.assign C o.regs
    ∃ file : Bytes, ObjectElf.read sym obj = some file ∧
      file = obj.data.extract 64 (64+file.size) ∧
      ∀ n, (∃ p t, run file n 0 c.caller = some (p,t)) ∨
        ∃ k < n, ∃ r, Exit file 0 c.caller k r ∧
          ∃ z j, Path C m c 0 (inputs m c) C.length z j ∧
            k = (lead m c.gp).length + j + (epilogue m o).length ∧ Returned c m o z r := by
  obtain ⟨f,l,read,v⟩ := accepted ok
  have a := certificate (header := lead _ c.gp) v
  exact ⟨f,read,(ObjectElf.actual_bytes read).2.2,steps a rfl D⟩

/-- The third argument is universally quantified, not fixed to a test arena. -/
theorem runtime (ok : Arena.accept obj sym C o = true) :
    let m := ObjectMap.runtime C o.regs
    ∃ file : Bytes, ObjectElf.read sym obj = some file ∧
      file = obj.data.extract 64 (64+file.size) ∧
      ∀ caller : HW, let c : Call := ⟨caller,caller.r 2⟩
        Defined C m c 0 (inputs m c) → ∀ n,
        (∃ p t, run file n 0 c.caller = some (p,t)) ∨
        ∃ k < n, ∃ r, Exit file 0 c.caller k r ∧
          ∃ z j, Path C m c 0 (inputs m c) C.length z j ∧
            k = RegStart.runtimeLead.length + j + (epilogue m o).length ∧ Returned c m o z r := by
  obtain ⟨f,h,l,read,m,_,_,a⟩ := Arena.checked ok
  rw [m]
  refine ⟨f,read,(ObjectElf.actual_bytes read).2.2,?_⟩
  intro caller c
  exact steps a (RegStart.argument c h rfl)

theorem divergence (ok : accept obj sym C c.gp o = true)
    (D : Defined C (ObjectMap.assign C o.regs) c 0 (inputs (ObjectMap.assign C o.regs) c))
    (never : let m := ObjectMap.assign C o.regs
             ∀ z j, ¬ Path C m c 0 (inputs m c) C.length z j) :
    ∃ file : Bytes, ObjectElf.read sym obj = some file ∧
      file = obj.data.extract 64 (64+file.size) ∧
      ∀ n, ∃ p t, run file n 0 c.caller = some (p,t) := by
  obtain ⟨f,read,bytes,h⟩ := progress ok D
  refine ⟨f,read,bytes,fun n => ?_⟩
  rcases h n with run | ⟨_,_,_,_,z,j,path,_⟩
  · exact run
  · exact (never z j path).elim

end FormLang.Machine.ObjectProgress
