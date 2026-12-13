import FormLang.Stage2.NativeRuntime

/-! Whole execution of the runtime RV64 encoder for supported straight-line
Form ISA inputs. Addresses and lengths are Form words. The separate output
span includes the final ECALL. This is not a native ELF loader theorem. -/
namespace FormLang.Stage2.NativeRuntime
open Isa NativeCompiler SysCodegen SelfHost SelfHost.Stage1

private theorem traverse (bs : List Basic) (ok : ∀ b ∈ bs, Supported (.basic b))
    (s : MSt) (input : Input bs s.mem (s.regs 1)) (count : s.regs 10 = bs.length)
    (apart : Apart (s.regs 1) (4*bs.length) (s.regs 2) (nativeWords bs).length) :
    Runs (.whilenz 10 bodyStmt) s fun out =>
      out.mem = writeWords s.mem (s.regs 2) (nativeWords bs) ∧
      out.regs 2 = s.regs 2 + (nativeWords bs).length ∧
      out.regs 1 = s.regs 1 + 4*bs.length ∧ out.regs 10 = 0 ∧ out.regs 12 = s.regs 12 := by
  induction bs generalizing s with
  | nil => exact ⟨s,_,.w_z count,rfl,rfl,rfl,count,rfl⟩
  | cons b bs ih =>
    obtain ⟨head,tail⟩ := input
    let ws := encoded (operands (.basic b)) (chunks (.basic b))
    have split : nativeWords (b::bs) = ws ++ nativeWords bs := rfl
    rw [split,List.length_append] at apart
    rw [List.length_cons] at apart count
    let v := brun bodyStmt s
    obtain ⟨mem,ptr,src,left,status⟩ := body_run b (ok b (.head _)) s head
    change v.mem = writeWords s.mem (s.regs 2) ws at mem
    have dst : v.regs 2 = s.regs 2 + ws.length := by rw [ptr,encoded_length]
    have rest : Input bs v.mem (v.regs 1) := by
      rw [mem,src]
      apply input_write _ _ _ _ _ tail
      unfold Apart at *; omega
    have sep : Apart (v.regs 1) (4*bs.length) (v.regs 2) (nativeWords bs).length := by
      rw [src,dst]; unfold Apart at *; omega
    obtain ⟨out,c,run,m,q,p,n,flag⟩ := ih (fun x hx => ok x (.tail _ hx)) v rest
      (by rw [left,count]; omega) sep
    refine ⟨out,_,.w_nz (by omega) (brun_eval _ body_branching s) run,?_,?_,?_,n,flag.trans status⟩
    · rw [split,writeWords_append,m,mem,dst]
    · rw [split,List.length_append,q,dst,Nat.add_assoc]
    · rw [p,src,List.length_cons]; omega

/-- The compiled Sys translator emits all records in order, advances both
cursors, clears stale failure status, and emits exactly one terminal ECALL. -/
theorem codegen_run (bs : List Basic) (ok : ∀ b ∈ bs, Supported (.basic b))
    (s : MSt) (input : Input bs s.mem (s.regs 1)) (count : s.regs 10 = bs.length)
    (apart : Apart (s.regs 1) (4*bs.length) (s.regs 2) ((nativeWords bs).length+1)) :
    Runs (Sys.gen NativeCompiler.codegen) s fun out =>
      out.mem = writeWords s.mem (s.regs 2) (nativeWords bs ++ [0x73]) ∧
      out.regs 2 = s.regs 2 + (nativeWords bs).length + 1 ∧
      out.regs 1 = s.regs 1 + 4*bs.length ∧ out.regs 10 = 0 ∧ out.regs 12 = 0 := by
  let start := execB (.li 12 0) s
  have sep : Apart (s.regs 1) (4*bs.length) (s.regs 2) (nativeWords bs).length := by
    unfold Apart at *; omega
  obtain ⟨v,c,run,mem,ptr,src,left,flag⟩ := traverse bs ok start input count sep
  change v.regs 12 = 0 at flag
  change v.mem = writeWords s.mem (s.regs 2) (nativeWords bs) at mem
  change v.regs 2 = s.regs 2 + (nativeWords bs).length at ptr
  let endCode : List Chunk := [(0x73,[])]
  have safe : SafeChunks endCode := by simp [SafeChunks,endCode]
  obtain ⟨store,cursor,regs⟩ := emitChunks_run endCode safe v
  rw [emits_gen codegen_code]
  refine ⟨_,_,.seq .basic (.seq run (.ifz_z flag (straight_eval _ (emitChunks_straight endCode) v))),
    ?_,?_,(regs 1 (by decide) (by decide) (by decide) (by decide)).trans src,
    (regs 10 (by decide) (by decide) (by decide) (by decide)).trans left,
    (regs 12 (by decide) (by decide) (by decide) (by decide)).trans flag⟩
  · rw [store,writeWords_append,mem,ptr]; rfl
  · rw [cursor,ptr]; rfl

open Backend.Rv64

private theorem lowered (bs : List Basic) (ok : ∀ b ∈ bs, Supported (.basic b))
    (C : List Instr) (pc : Nat) :
    ∃ xs, lowerFrom C pc (bs.map Instr.basic) = .ok xs ∧
      xs.map RInstr.encode = nativeWords bs ++ [0x73] := by
  induction bs generalizing pc with
  | nil => exact ⟨[.ecall],rfl,rfl⟩
  | cons b bs ih =>
    obtain ⟨ys,rest,tail⟩ := ih (fun i hi => ok i (.tail _ hi)) (pc+1)
    have one := NativeProof.template_correct b (ok b (.head _))
    cases e : lowerB b with
    | error => rw [e] at one; contradiction
    | ok xs =>
      rw [e] at one
      have words := Except.ok.inj one
      refine ⟨xs ++ ys,?_,?_⟩
      · rw [List.map_cons,lowerFrom,lowerI,lowerUsing,e]; simp [bind,Except.bind,rest,pure,Except.pure]
      · rw [List.map_append,words,tail]; simp [nativeWords]

theorem reference (bs : List Basic) (ok : ∀ b ∈ bs, Supported (.basic b)) :
    lower (bs.map Instr.basic) = .ok (nativeWords bs ++ [0x73]) := by
  have no : usesZeroTemp (bs.map Instr.basic) = false := by
    simp only [usesZeroTemp,List.any_eq_false,List.mem_map]
    rintro _ ⟨b,h,rfl⟩
    have hb := ok b h
    cases b with
    | li d n =>
      have hd : d ≤ 26 := hb.1
      split
      · rename_i eq; cases eq; omega
      · exact Bool.false_ne_true
    | _ => exact Bool.false_ne_true
  obtain ⟨ys,code,words⟩ := lowered bs ok (bs.map Instr.basic) 0
  simp [lower,lowerProgram,no,lowerA,code,words,bind,Except.bind,pure,Except.pure]

theorem loaded {bs : List Basic} {m : Nat → Nat} {p : Nat}
    (h : At m p (assemble (bs.map Instr.basic))) : Input bs m p := by
  induction bs generalizing p with
  | nil => trivial
  | cons b bs ih =>
    change At m p (encode (.basic b) ++ assemble (bs.map Instr.basic)) at h
    obtain ⟨first,rest⟩ := At_append.mp h
    rw [encode_length] at rest
    refine ⟨?_,ih rest⟩
    obtain ⟨a,d,e,f,eq⟩ := encode_eq (.basic b)
    rw [eq] at first
    simp only [At_cons] at first
    simp only [HasRecord,eq]
    exact ⟨first.1,first.2.1,first.2.2.1,first.2.2.2.1⟩

theorem written (m : Nat → Nat) (p : Nat) (ws : List Nat) : At (writeWords m p ws) p ws := by
  induction ws generalizing m p with
  | nil => exact At_nil _ _
  | cons w ws ih =>
    rw [writeWords,At_cons]
    exact ⟨(writeWords_frame _ _ _ _ (.inl (Nat.lt_succ_self p))).trans (ite_eq_left rfl),ih _ _⟩

/-- Fetched translator correctness against the normal RV64 lowerer, not a
second template oracle. Code fetch is separate from data as in StepsF. -/
theorem fetched (bs : List Basic) (ok : ∀ b ∈ bs, Supported (.basic b))
    (s : MSt) (input : At s.mem (s.regs 1) (assemble (bs.map Instr.basic)))
    (count : s.regs 10 = bs.length)
    (apart : Apart (s.regs 1) (4*bs.length) (s.regs 2) ((nativeWords bs).length+1)) (base : Nat) :
    let code := compile (Sys.gen NativeCompiler.codegen)
    ∃ out c ws, StepsF (fetchW (loadImg s.mem base (assemble code)) base code.length)
        0 s code.length out c ∧ lower (bs.map Instr.basic) = .ok ws ∧
      At out.mem (s.regs 2) ws ∧ out.regs 2 = s.regs 2 + ws.length ∧
      out.regs 1 = s.regs 1 + 4*bs.length ∧ out.regs 10 = 0 ∧ out.regs 12 = 0 ∧
      ∀ a, a < s.regs 2 ∨ out.regs 2 ≤ a → out.mem a = s.mem a := by
  obtain ⟨out,c,ev,mem,dst,src,n,status⟩ := codegen_run bs ok s (loaded input) count apart
  refine ⟨out,c,_,source_to_binary ev base,reference bs ok,?_,?_,src,n,status,?_⟩
  · rw [mem]; exact written _ _ _
  · simp [dst,Nat.add_assoc]
  · intro a away; rw [mem]; apply writeWords_frame; simpa [dst,Nat.add_assoc] using away

/-- Concrete word layout shared by the production translator ELF emitter. -/
def inputBase : Nat := 8192
def outputBase : Nat := 16384

def setup : Stmt := .seq (.basic (.li 1 inputBase))
  (.seq (.basic (.li 2 outputBase))
    (.seq (.basic (.li 0 (inputBase-1))) (.basic (.ld 10 0))))

def publish : Stmt := .seq (.basic (.li 0 (outputBase-1)))
  (.seq (.basic (.st 0 2))
    (.seq (.basic (.li 0 (outputBase-2))) (.basic (.st 0 12))))

def translator : Stmt := .seq setup (.seq (Sys.gen NativeCompiler.codegen) publish)

theorem output_bound (bs : List Basic) : (nativeWords bs).length ≤ 4*bs.length := by
  induction bs with
  | nil => exact Nat.le_refl _
  | cons b bs ih =>
    have small : (chunks (.basic b)).length ≤ 4 := by cases b <;> simp [chunks,liChunks,addChunks,subChunks,ldChunks,stChunks,fenceChunks]
    change (encoded _ (chunks (.basic b)) ++ nativeWords bs).length ≤ _
    rw [List.length_append,encoded_length,List.length_cons]; omega

/-- Full production entry in the fetched Form model: consume the runtime
count, run codegen, and publish both end and status. The two publication
words may overlap the end of a maximal input, but only after its last read. -/
theorem translator_fetched (bs : List Basic) (ok : ∀ b ∈ bs, Supported (.basic b))
    (s : MSt) (input : At s.mem inputBase (assemble (bs.map Instr.basic)))
    (count : s.mem (inputBase-1) = bs.length)
    (fits : inputBase + 4*bs.length ≤ outputBase) (base : Nat) :
    let code := compile translator
    ∃ out cost ws, StepsF (fetchW (loadImg s.mem base (assemble code)) base code.length)
        0 s code.length out cost ∧ lower (bs.map Instr.basic) = .ok ws ∧
      At out.mem outputBase ws ∧ out.mem (outputBase-1) = outputBase + ws.length ∧
      out.mem (outputBase-2) = 0 ∧ ws.length ≤ 4*bs.length+1 ∧
      ∀ a, a < outputBase-2 ∨ outputBase + ws.length ≤ a → out.mem a = s.mem a := by
  let init := srun setup s
  have start : Eval setup s init _ := straight_eval _ rfl s
  obtain ⟨v,_,run,mem,dst,_,_,status⟩ := codegen_run bs ok init (loaded input) count (.inl fits)
  let ws := nativeWords bs ++ [0x73]
  change v.mem = writeWords s.mem outputBase ws at mem
  have endp : v.regs 2 = outputBase + ws.length := by
    rw [dst]; change outputBase + _ + 1 = _; simp [ws,Nat.add_assoc]
  have done := straight_eval publish rfl v
  have eq : (srun publish v).mem = upd (upd v.mem (outputBase-1) (v.regs 2))
      (outputBase-2) (v.regs 12) := rfl
  refine ⟨_,_,ws,source_to_binary (s := translator) (.seq start (.seq run done)) base,
    reference bs ok,?_,?_,?_,?_,?_⟩
  · rw [eq,mem]
    exact At_upd_out (At_upd_out (written _ _ _) (.inl (by decide))) (.inl (by decide))
  · rw [eq,upd,ite_eq_right (by decide : outputBase-1 ≠ outputBase-2),upd,ite_eq_left rfl,endp]
  · rw [eq,upd,ite_eq_left rfl,status]
  · simpa only [ws,List.length_append,List.length_singleton] using Nat.add_le_add_right (output_bound bs) 1
  · intro a away
    have positive : 2 ≤ outputBase := by decide
    rw [eq,upd,ite_eq_right (show a ≠ outputBase-2 by omega),upd,
      ite_eq_right (show a ≠ outputBase-1 by omega),mem]
    exact writeWords_frame _ _ _ _ (by omega)

end FormLang.Stage2.NativeRuntime
