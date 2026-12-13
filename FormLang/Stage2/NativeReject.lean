import FormLang.Stage2.NativeLoop

/-! Failure behavior of the production translator for an invalid four-word
record following any supported prefix. No condition on subsequent words. -/
namespace FormLang.Stage2.NativeRuntime
open Isa NativeCompiler SysCodegen SelfHost SelfHost.Stage1

def accepted : Nat → Nat → Nat → Nat → Prop
  | 0,d,n,p => d ≤ 26 ∧ n < 2048 ∧ p = 0
  | 1,d,a,b | 2,d,a,b => d ≤ 26 ∧ a ≤ 26 ∧ b ≤ 26
  | 3,d,a,p | 4,d,a,p => d ≤ 26 ∧ a ≤ 26 ∧ p = 0
  | 5,a,b,c => a = 0 ∧ b = 0 ∧ c = 0
  | _+6,_,_,_ => False

theorem accepted_iff (op a b c : Nat) : accepted op a b c ↔
    ∃ ins : Basic, Supported (.basic ins) ∧ encode (.basic ins) = [op,a,b,c] := by
  constructor
  · intro valid
    rcases op with _ | _ | _ | _ | _ | _ | op
    · exact ⟨.li a b,⟨valid.1,valid.2.1⟩,by rw [valid.2.2]; rfl⟩
    · exact ⟨.add a b c,valid,rfl⟩
    · exact ⟨.sub a b c,valid,rfl⟩
    · exact ⟨.ld a b,⟨valid.1,valid.2.1⟩,by rw [valid.2.2]; rfl⟩
    · exact ⟨.st a b,⟨valid.1,valid.2.1⟩,by rw [valid.2.2]; rfl⟩
    · obtain ⟨rfl,rfl,rfl⟩ := valid
      exact ⟨.fence,trivial,rfl⟩
    · exact False.elim valid
  · rintro ⟨ins,valid,eq⟩
    cases ins <;> simp only [encode,List.cons.injEq] at eq <;>
      obtain ⟨rfl,rfl,rfl,rfl,_⟩ := eq <;> simp_all [Supported,accepted]

private def Failed (s v : MSt) := v.mem = s.mem ∧ v.regs 1 = s.regs 1 ∧
    v.regs 2 = s.regs 2 ∧ v.regs 10 = 0 ∧ v.regs 12 = 1

private theorem reject_three (s : MSt) (cs : List Chunk)
    (bad : ¬ (s.regs 4 ≤ 26 ∧ s.regs 5 ≤ 26 ∧ s.regs 6 ≤ 26)) :
    Failed s (brun (threeStmt cs) s) := by
  simp only [threeStmt,boundedStmt,brun,execB,upd,↓reduceIte,Nat.reduceEqDiff]
  split
  · exact ⟨rfl,rfl,rfl,rfl,rfl⟩
  split
  · exact ⟨rfl,rfl,rfl,rfl,rfl⟩
  split
  · exact ⟨rfl,rfl,rfl,rfl,rfl⟩
  · omega

private theorem reject_two (s : MSt) (cs : List Chunk) (lim : Nat)
    (bad : ¬ (s.regs 4 ≤ 26 ∧ s.regs 5 ≤ lim ∧ s.regs 6 = 0)) :
    Failed s (brun (boundedStmt 4 26 (boundedStmt 5 lim (canonicalStmt 6 (emitChunksStmt cs)))) s) := by
  simp only [boundedStmt,canonicalStmt,brun,execB,upd,↓reduceIte,Nat.reduceEqDiff]
  split
  · exact ⟨rfl,rfl,rfl,rfl,rfl⟩
  split
  · exact ⟨rfl,rfl,rfl,rfl,rfl⟩
  split
  · omega
  · exact ⟨rfl,rfl,rfl,rfl,rfl⟩

private theorem reject_fence (s : MSt) (bad : ¬ (s.regs 4 = 0 ∧ s.regs 5 = 0 ∧ s.regs 6 = 0)) :
    Failed s (brun (canonicalStmt 4 (canonicalStmt 5 (canonicalStmt 6 (emitChunksStmt fenceChunks)))) s) := by
  simp only [canonicalStmt,brun]
  split
  · split
    · split
      · omega
      · exact ⟨rfl,rfl,rfl,rfl,rfl⟩
    · exact ⟨rfl,rfl,rfl,rfl,rfl⟩
  · exact ⟨rfl,rfl,rfl,rfl,rfl⟩

private theorem via {s v : MSt} {code : Stmt} (h : Failed v (brun code v))
    (mem : v.mem = s.mem) (src : v.regs 1 = s.regs 1) (dst : v.regs 2 = s.regs 2) :
    Failed s (brun code v) :=
  ⟨h.1.trans mem,h.2.1.trans src,h.2.2.1.trans dst,h.2.2.2⟩

private theorem reject_dispatch (s : MSt)
    (bad : ¬ accepted (s.regs 3) (s.regs 4) (s.regs 5) (s.regs 6)) :
    Failed s (brun dispatchStmt s) := by
  generalize tag : s.regs 3 = op at bad
  rcases op with _ | _ | _ | _ | _ | _ | op
  all_goals
    simp only [dispatchStmt,brun,tag,execB,upd,↓reduceIte,Nat.reduceEqDiff]
    simp only [accepted] at bad
    try simp only [Nat.add_sub_cancel,Nat.succ_ne_zero,ite_false,Nat.reduceAdd,Nat.reduceSub]
  · exact reject_two s liChunks 2047 (by omega)
  · refine via ?_ rfl rfl rfl; exact reject_three _ addChunks bad
  · refine via ?_ rfl rfl rfl; exact reject_three _ subChunks bad
  · refine via ?_ rfl rfl rfl; exact reject_two _ ldChunks 26 bad
  · refine via ?_ rfl rfl rfl; exact reject_two _ stChunks 26 bad
  · refine via ?_ rfl rfl rfl; exact reject_fence _ bad
  · exact ⟨rfl,rfl,rfl,rfl,rfl⟩

/-- Failure at this cursor includes out-of-range registers, noncanonical
padding, long constants, branches, jumps and unknown opcodes. -/
def Invalid (m : Nat → Nat) (p : Nat) := ¬ accepted (m p) (m (p+1)) (m (p+2)) (m (p+3))

private theorem bad_body (s : MSt) (bad : Invalid s.mem (s.regs 1)) :
    let v := brun bodyStmt s
    v.mem = s.mem ∧ v.regs 1 = s.regs 1 + 4 ∧ v.regs 2 = s.regs 2 ∧
      v.regs 10 = 0 ∧ v.regs 12 = 1 := by
  have h := reject_dispatch (brun readStmt s) bad
  simp only [Failed] at h
  simp only [bodyStmt,decStmt,brun]
  generalize brun dispatchStmt (brun readStmt s) = v at h ⊢
  exact ⟨h.1,h.2.1,h.2.2.1,congrArg (fun n => n-1) h.2.2.2.1,h.2.2.2.2⟩

private theorem reject_loop (bs : List Basic) (ok : ∀ b ∈ bs, Supported (.basic b))
    (s : MSt) (input : Input bs s.mem (s.regs 1)) (more : bs.length < s.regs 10)
    (sep : s.regs 1 + 4*s.regs 10 ≤ s.regs 2)
    (bad : Invalid s.mem (s.regs 1 + 4*bs.length)) :
    Runs (.whilenz 10 bodyStmt) s fun out =>
      out.mem = writeWords s.mem (s.regs 2) (nativeWords bs) ∧
      out.regs 2 = s.regs 2 + (nativeWords bs).length ∧
      out.regs 1 = s.regs 1 + 4*(bs.length+1) ∧ out.regs 10 = 0 ∧ out.regs 12 = 1 := by
  induction bs generalizing s with
  | nil =>
    simp only [List.length_nil,Nat.mul_zero,Nat.add_zero] at bad more
    obtain ⟨mem,src,dst,n,flag⟩ := bad_body s bad
    exact ⟨_,_,.w_nz (by omega) (brun_eval _ body_branching s) (.w_z n),mem,dst,src,n,flag⟩
  | cons b bs ih =>
    obtain ⟨hd,tail⟩ := input
    rw [List.length_cons] at more bad
    let ws := encoded (operands (.basic b)) (chunks (.basic b))
    let v := brun bodyStmt s
    obtain ⟨mem,ptr,src,left,_⟩ := body_run b (ok b (.head _)) s hd
    change v.mem = writeWords s.mem (s.regs 2) ws at mem
    have dst : v.regs 2 = s.regs 2 + ws.length := by rw [ptr,encoded_length]
    have rest : Input bs v.mem (v.regs 1) := by
      rw [mem,src]; exact input_write _ _ _ _ _ tail (.inl (by omega))
    have bad' : Invalid v.mem (v.regs 1 + 4*bs.length) := by
      rw [mem,src,show s.regs 1+4+4*bs.length = s.regs 1+4*(bs.length+1) by omega]
      unfold Invalid
      simp (disch := omega) only [writeWords_frame]
      exact bad
    obtain ⟨out,c,run,m,q,p,n,flag⟩ := ih (fun x hx => ok x (.tail _ hx)) v rest
      (by rw [left]; omega) (by rw [src,dst,left]; omega) bad'
    refine ⟨out,_,.w_nz (by omega) (brun_eval _ body_branching s) run,?_,?_,?_,n,flag⟩
    · change out.mem = writeWords _ _ (ws ++ nativeWords bs)
      rw [writeWords_append,m,mem,dst]
    · change out.regs 2 = _ + (ws ++ nativeWords bs).length
      rw [List.length_append,q,dst,Nat.add_assoc]
    · rw [p,src,List.length_cons]; omega

/-- The first invalid record stops the loop even when more records remain.
No ECALL is appended and a stale success flag cannot survive publication.
This theorem does not claim erasure of the supported prefix. -/
theorem translator_rejects (bs : List Basic) (ok : ∀ b ∈ bs, Supported (.basic b))
    (s : MSt) (prefixInput : At s.mem inputBase (assemble (bs.map Instr.basic)))
    (more : bs.length < s.mem (inputBase-1))
    (fits : inputBase + 4*s.mem (inputBase-1) ≤ outputBase)
    (bad : Invalid s.mem (inputBase + 4*bs.length)) (base : Nat) :
    let code := compile translator
    ∃ out cost, StepsF (fetchW (loadImg s.mem base (assemble code)) base code.length)
        0 s code.length out cost ∧ out.mem (outputBase-2) = 1 ∧
      out.mem (outputBase-1) = outputBase + (nativeWords bs).length ∧
      out.regs 1 = inputBase + 4*(bs.length+1) ∧ out.regs 10 = 0 ∧
      At out.mem outputBase (nativeWords bs) ∧
      ∀ a, a < outputBase-2 ∨ outputBase + (nativeWords bs).length ≤ a → out.mem a = s.mem a := by
  let init := srun setup s
  let start := execB (.li 12 0) init
  obtain ⟨v,_,run,mem,dst,src,left,flag⟩ := reject_loop bs ok start (loaded prefixInput) more fits bad
  have failed : ∃ c, Eval (Sys.gen NativeCompiler.codegen) init v c := by
    rw [emits_gen codegen_code]
    exact ⟨_,.seq .basic (.seq run (.ifz_nz (by omega) (straight_eval .skip rfl v)))⟩
  obtain ⟨_,fail⟩ := failed
  have post := straight_eval publish rfl v
  have eq : (srun publish v).mem = upd (upd v.mem (outputBase-1) (v.regs 2))
      (outputBase-2) (v.regs 12) := rfl
  change v.mem = writeWords s.mem outputBase (nativeWords bs) at mem
  refine ⟨_,_,source_to_binary (s := translator) (.seq (straight_eval setup rfl s) (.seq fail post)) base,
    ?_,?_,src,left,?_,?_⟩
  · rw [eq,upd,ite_eq_left rfl,flag]
  · rw [eq,upd,ite_eq_right (by decide : outputBase-1 ≠ outputBase-2),upd,ite_eq_left rfl]; exact dst
  · rw [eq,mem]
    exact At_upd_out (At_upd_out (written _ _ _) (.inl (by decide))) (.inl (by decide))
  · intro a away
    have positive : 2 ≤ outputBase := by decide
    rw [eq,upd,ite_eq_right (show a ≠ outputBase-2 by omega),upd,
      ite_eq_right (show a ≠ outputBase-1 by omega),mem]
    exact writeWords_frame _ _ _ _ (by omega)

/-- Every complete record span has a maximal supported prefix. -/
theorem classify (m : Nat → Nat) (p n : Nat) :
    ∃ bs : List Basic, (∀ b ∈ bs, Supported (.basic b)) ∧
      At m p (assemble (bs.map Instr.basic)) ∧
      (bs.length = n ∨ (bs.length < n ∧ Invalid m (p + 4*bs.length))) := by
  induction n generalizing p with
  | zero => exact ⟨[],by simp,At_nil _ _,.inl rfl⟩
  | succ n ih =>
    by_cases good : accepted (m p) (m (p+1)) (m (p+2)) (m (p+3))
    · obtain ⟨ins,ok,eq⟩ := (accepted_iff ..).mp good
      obtain ⟨bs,valid,input,stop⟩ := ih (p+4)
      refine ⟨ins::bs,?_,?_,?_⟩
      · intro b hb
        rcases List.mem_cons.mp hb with rfl | hb
        · exact ok
        · exact valid b hb
      · change At m p (encode (.basic ins) ++ assemble (bs.map Instr.basic))
        rw [At_append,encode_length,eq]
        exact ⟨by simp [At_cons,Nat.add_assoc],input⟩
      · rw [List.length_cons]
        rcases stop with eq | ⟨lt,bad⟩
        · exact .inl (by omega)
        · rw [show p + 4*(bs.length+1) = p+4+4*bs.length by omega]
          exact .inr ⟨by omega,bad⟩
    · exact ⟨[],by simp,At_nil _ _,.inr ⟨Nat.zero_lt_succ _,good⟩⟩

/-- Total for every in-bounds record count and arbitrary initial memory.
A success publishes exactly the reference words; a failure identifies the
first invalid record and can never publish status zero. -/
theorem total (s : MSt) (fits : inputBase + 4*s.mem (inputBase-1) ≤ outputBase) (base : Nat) :
    let code := compile translator
    ∃ out cost bs, StepsF (fetchW (loadImg s.mem base (assemble code)) base code.length)
        0 s code.length out cost ∧ (∀ b ∈ bs, Supported (.basic b)) ∧
      At s.mem inputBase (assemble (bs.map Instr.basic)) ∧
      ((bs.length = s.mem (inputBase-1) ∧ out.mem (outputBase-2) = 0 ∧
        ∃ ws, Backend.Rv64.lower (bs.map Instr.basic) = .ok ws ∧ At out.mem outputBase ws ∧
          out.mem (outputBase-1) = outputBase + ws.length) ∨
       (bs.length < s.mem (inputBase-1) ∧ Invalid s.mem (inputBase+4*bs.length) ∧
        out.mem (outputBase-2) = 1 ∧ out.mem (outputBase-1) = outputBase + (nativeWords bs).length)) := by
  obtain ⟨bs,ok,input,stop⟩ := classify s.mem inputBase (s.mem (inputBase-1))
  rcases stop with eq | ⟨lt,bad⟩
  · obtain ⟨out,c,ws,run,ref,words,endp,flag,_⟩ :=
      translator_fetched bs ok s input eq.symm (by rw [eq]; exact fits) base
    exact ⟨out,c,bs,run,ok,input,.inl ⟨eq,flag,ws,ref,words,endp⟩⟩
  · obtain ⟨out,c,run,flag,endp,_⟩ := translator_rejects bs ok s input lt fits bad base
    exact ⟨out,c,bs,run,ok,input,.inr ⟨lt,bad,flag,endp⟩⟩

end FormLang.Stage2.NativeRuntime
