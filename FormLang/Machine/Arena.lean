import FormLang.Machine.ObjectTrace

/-! Runtime argument-base objects. The admission decision has no knowledge
of the caller's RDX or arena address. It yields the same two directions for
*every* caller, with the third argument as the memory base. -/
namespace FormLang.Machine.Arena
open Isa Obj

private def reserved (h : Homes) : Bool :=
  !used h 2 && (List.range 27).all fun i => !(used h i) || h i != 2

def accept (obj : ByteArray) (sym : String) (C : List Instr) (o : Result) : Bool :=
  match ObjectElf.read sym obj, ObjectMap.runtime C o.regs with
  | some file, .regs h =>
    match positionsWith file C (.regs h) RegStart.runtimeLead with
    | none => false
    | some l => reserved h && validWith file C RegStart.runtimeLead (.regs h) o l
  | _, _ => false

variable {obj : ByteArray} {sym : String} {C : List Instr} {o : Result}

theorem checked (ok : accept obj sym C o = true) :
    ∃ file h l, ObjectElf.read sym obj = some file ∧ ObjectMap.runtime C o.regs = .regs h ∧
      (¬used h 2) ∧ (∀ i, used h i → h i ≠ 2) ∧
      Certificate file C RegStart.runtimeLead (.regs h) o l := by
  unfold accept at ok
  split at ok
  · rename_i file h read mode
    split at ok
    · cases ok
    rename_i l w
    obtain ⟨r,v⟩ := Bool.and_eq_true_iff.mp ok
    simp only [reserved,Bool.and_eq_true,List.all_eq_true,Bool.or_eq_true,
      Bool.not_eq_true',bne_iff_ne] at r
    refine ⟨file,h,l,read,mode,by simp [r.1],?_,certificate v⟩
    intro i u
    have hi := u
    simp [used] at hi
    exact (r.2 i (List.mem_range.mpr hi.1.1)).resolve_left (by simp [u])
  · cases ok

/-- A single accepted file works for every incoming RDX. The final RET
is outside the exact count, as for the immediate-base ABI. -/
theorem sysv (ok : accept obj sym C o = true) :
    let m := ObjectMap.runtime C o.regs
    ∃ file : Bytes, obj = Backend.X64.elfObj sym ⟨file⟩ ∧
      file = obj.data.extract 64 (64+file.size) ∧
      ∀ caller : HW, let c : Call := ⟨caller,caller.r 2⟩
        (∀ {z k}, Path C m c 0 (inputs m c) C.length z k →
          ∃ r, Exit file 0 c.caller (RegStart.runtimeLead.length + k + (epilogue m o).length) r ∧
            Returned c m o z r) ∧
        (Defined C m c 0 (inputs m c) → ∀ {r n}, Exit file 0 c.caller n r →
          ∃ z k, Path C m c 0 (inputs m c) C.length z k ∧
            n = RegStart.runtimeLead.length + k + (epilogue m o).length ∧ Returned c m o z r) := by
  obtain ⟨file,h,l,read,m,_,_,a⟩ := checked ok
  rw [m]
  refine ⟨file,ObjectElf.exact_file read,(ObjectElf.actual_bytes read).2.2,?_⟩
  intro caller c
  have init : linear c.caller RegStart.runtimeLead = linear c.caller (lead (.regs h) c.gp) :=
    RegStart.argument c h rfl
  exact ⟨fun p => a.forward init p, fun d {_ _} done => a.backward init d done⟩

end FormLang.Machine.Arena
