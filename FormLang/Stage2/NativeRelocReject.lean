import FormLang.Stage2.NativePassFrame
import FormLang.Stage2.NativeRelocProof

/-! A failing reference relocation cannot leave the native status clear. Reuse
    the successful pass invariant up to the first offending instruction, then
    follow the actual register, target and signed-displacement checks. -/
namespace FormLang.Stage2.NativeReloc
open Isa SelfHost SelfHost.Stage1 NativeRuntime NativeBranch Backend.Rv64 NativePass

-- Use the same generated statement, cursor and single-step proof as the
-- successful relocation pass without making its internal lemmas public.
open Lean in
local macro "reloc%" n:ident : term =>
  pure (mkIdent (Name.num `_private.FormLang.Stage2.NativeRelocProof 0 ++
    (`FormLang.Stage2.NativeReloc ++ n.getId)))

private theorem width_pos {i : Instr} (ok : Admitted i) : 0 < rvLen i := by
  cases i with
  | bz | jmp => exact Nat.zero_lt_one
  | basic b =>
    cases b with
    | li => exact rvLen_li ok.1 ok.2
    | add => rw [rvLen_add ok.1 ok.2.1 ok.2.2]; decide
    | sub => rw [rvLen_sub ok.1 ok.2.1 ok.2.2]; decide
    | ld => rw [rvLen_ld ok.1 ok.2]; decide
    | st => rw [rvLen_st ok.1 ok.2]; decide
    | fence => exact Nat.zero_lt_one
    | ldw | stw => contradiction

-- Strict ordering holds even when a later edge is invalid: each admitted
-- basic instruction has positive width and each transfer reserves one word.
private theorem ordered {C : List Instr} (valid : ∀ i ∈ C, Admitted i) :
    (reloc% Increasing) C := by
  intro i j h le
  induction j with
  | zero => omega
  | succ j ih =>
    have hj : j < C.length := le
    have step : start C j < start C (j+1) := by
      rw [start_succ C hj]
      exact Nat.lt_add_of_pos_right (width_pos (valid C[j] (List.getElem_mem _)))
    by_cases e : i = j
    · exact e.symm ▸ step
    exact Nat.lt_trans (ih (by omega) (by omega)) step

-- Either the target is out of the image, or it resolves but the scaled
-- difference does not fit the instruction's signed byte displacement.
private def BadOffset (C : List Instr) (pc : Nat) (d : Int) (j : Bool) :=
  ∀ o, tgt C pc d = .ok o → fits (4*o) (if j then 21 else 13) = false

private theorem bad_bz {C : List Instr} {pc r : Nat} {d : Int} {err}
    (bad : lowerI C pc (.bz r d) = .error err) (hr : r ≤ 26) : BadOffset C pc d false := by
  intro o eq
  apply Bool.eq_false_iff.mpr
  intro fit
  change fits (4*o) 13 = true at fit
  simp [lowerI,lowerUsing,eq,fit,reg,hr,bind,Except.bind,pure,Except.pure] at bad

private theorem bad_jmp {C : List Instr} {pc : Nat} {d : Int} {err}
    (bad : lowerI C pc (.jmp d) = .error err) : BadOffset C pc d true := by
  intro o eq
  apply Bool.eq_false_iff.mpr
  intro fit
  change fits (4*o) 21 = true at fit
  simp [lowerI,lowerUsing,eq,fit,bind,Except.bind,pure,Except.pure] at bad

private def Aborted (t : MSt) := t.regs 12 = 1 ∧ t.regs 10 = 0

private theorem canonical_sign {s : MSt} {d : Int} (off : encInt d = (s.regs 5,s.regs 6)) :
    s.regs 5 ≤ 1 := by
  have eq := congrArg Prod.fst off
  change (encInt d).1 = s.regs 5 at eq
  rw [← eq]; unfold encInt; split <;> simp

private theorem resolve_reject {C : List Instr} (inc : (reloc% Increasing) C)
    (s : MSt) (j : Bool) (d : Int) (tab : SysReloc.Table C payload s)
    (pc : s.regs 13 < C.length) (count : s.regs 13 + s.regs 10 = C.length)
    (status : s.regs 12 = 0) (op : s.regs 3 = j.toNat)
    (off : encInt d = (s.regs 5,s.regs 6)) (bad : BadOffset C (s.regs 13) d j) :
    Runs ((reloc% resolveStmt) patchStmt) s Aborted := by
  by_cases valid : SysReloc.Valid s
  · obtain ⟨v,t,_,_,idx,flag,pair,_,src,dst,disp,keep⟩ :=
      SysReloc.resolved C payload s tab pc count status valid
    have dec := decInt_encInt d
    rw [off] at dec
    rw [dec] at disp
    have sign : t.regs 5 = 0 ↔ t.regs 14 ≤ t.regs 15 := by
      rw [keep 5 (by decide) (by decide) (by decide),src,dst]
      unfold SysReloc.target
      rcases valid with ⟨z,le⟩ | ⟨z,nz,le⟩
      · rw [ite_eq_left z]
        by_cases zero : s.regs 6 = 0
        · simp [zero,z]
        have := inc (s.regs 13) (s.regs 13 + s.regs 6) (by omega) (by omega)
        omega
      · rw [ite_eq_right (by omega)]
        have := inc (s.regs 13 - s.regs 6) (s.regs 13) (by omega) (by omega)
        omega
    have patch := brun_eval _ (patch_branching j) t
    have fail := (patch_reject j t sign (bad _ disp)).2
    have op' := (keep 3 (by decide) (by decide) (by decide)).trans op
    cases j
    · exact ⟨_,_,.seq idx (.ifz_z flag (.seq pair (.ifz_z op' patch))),fail⟩
    · exact ⟨_,_,.seq idx (.ifz_z flag (.seq pair (.ifz_nz (by rw [op']; decide) patch))),fail⟩
  obtain ⟨v,_,idx,_,flag,n,_⟩ := SysReloc.rejected s (canonical_sign off) valid
  exact ⟨v,_,.seq idx (.ifz_nz (by omega) (eval_skip _)),flag,n⟩

private theorem bounded_runs {s : MSt} {r n : Nat} (ne : r ≠ 9) (ok : s.regs r ≤ n)
    {yes : Stmt} (run : Runs yes ((reloc% guardState) s r n) Aborted) :
    Runs (boundedStmt r n yes) s Aborted := by
  have nz : ((reloc% guardState) s r n).regs 8 ≠ 0 := by
    change n + 1 - upd s.regs 9 (n+1) r ≠ 0
    simp [upd,ne]; omega
  obtain ⟨t,_,ev,post⟩ := run
  exact ⟨t,_,.seq .basic (.seq .basic (.ifz_nz nz ev)),post⟩

private theorem bad_register (s : MSt) (op : s.regs 3 = 6) (bad : 26 < s.regs 4) :
    Runs (reloc% normalize) s Aborted := by
  have z : s.regs 3 - 6 = 0 := by rw [op]
  have no : 27 - s.regs 4 = 0 := Nat.sub_eq_zero_of_le bad
  exact ⟨_,_,.seq (.seq .basic .basic) (.ifz_z z
    (.seq .basic (.seq .basic (.ifz_z no (.seq .basic .basic))))),rfl,rfl⟩

private theorem select_reject {C : List Instr} (inc : (reloc% Increasing) C)
    (s : MSt) (j : Bool) (r : Nat) (d : Int) (tab : SysReloc.Table C payload s)
    (pc : s.regs 13 < C.length) (count : s.regs 13 + s.regs 10 = C.length)
    (status : s.regs 12 = 0) (ready : (reloc% dataReady) s j r d)
    (mag : (encInt d).2 < W) (jump : j = true → r = 0)
    (bad : r ≤ 26 → BadOffset C (s.regs 13) d j) :
    Runs ((reloc% select) patchStmt) s Aborted := by
  let a := execB (.sub 8 3 9) (execB (.li 9 5) s)
  have nz : a.regs 8 ≠ 0 := by change s.regs 3 - 5 ≠ 0; rw [ready.1]; omega
  have small : a.regs 3 ≤ 7 := by change s.regs 3 ≤ 7; rw [ready.1]; cases j <;> decide
  apply Runs.seq
  apply Runs.lf rfl
  apply Runs.ifz
  · exact fun h => (nz h).elim
  intro _
  apply bounded_runs (by decide) small
  let u := (reloc% guardState) a 3 7
  by_cases hr : r ≤ 26
  · obtain ⟨v,norm,⟨_,_,n,x,f,k⟩,m,op,off,_⟩ := (reloc% norm_run) u j r d ready hr mag
    change v.regs 13 = s.regs 13 at k
    change v.regs 10 = s.regs 10 at n
    change v.mem = s.mem at m
    change v.regs 11 = s.regs 11 at x
    have flag : v.regs 12 = 0 := f.trans status
    have tab' : SysReloc.Table C payload v := by unfold SysReloc.Table; rw [m,x]; exact tab
    have run := resolve_reject inc ((reloc% guardState) v 5 1) j d tab'
      (k.symm ▸ pc : v.regs 13 < C.length)
      (by change v.regs 13 + v.regs 10 = _; rw [k,n,count]) flag op off
      (by change BadOffset C (v.regs 13) d j; rw [k]; exact bad hr)
    obtain ⟨t,_,ev,post⟩ := bounded_runs (by decide) (canonical_sign off) run
    obtain ⟨_,init⟩ := norm.eval
    exact ⟨t,_,.seq init (.ifz_z flag ev),post⟩
  have hj : j = false := Bool.eq_false_iff.mpr fun h => hr (by rw [jump h]; decide)
  subst j
  have reg : s.regs 4 = r := ready.2.1
  obtain ⟨v,_,ev,flag,n⟩ := bad_register u ready.1 (show 26 < s.regs 4 by omega)
  exact ⟨v,_,.seq ev (.ifz_nz (by omega) (eval_skip _)),flag,n⟩

private theorem dispatch_reject {C : List Instr} (inc : (reloc% Increasing) C)
    (s : MSt) (tab : SysReloc.Table C payload s) (pc : s.regs 13 < C.length)
    (count : s.regs 13 + s.regs 10 = C.length) (status : s.regs 12 = 0)
    {i : Instr} (valid : Admitted i) (small : ∀ w ∈ encode i, w < 2^64) (ready : Ready i s)
    {err} (bad : lowerI C (s.regs 13) i = .error err) :
    Runs ((reloc% select) patchStmt) s Aborted := by
  cases i with
  | basic b =>
    change lowerB b = .error err at bad
    have pos := width_pos valid
    simp [rvLen,bad] at pos
  | bz r d =>
    exact select_reject inc s false r d tab pc count status ready
      (small _ (by simp [encode])) (by simp) (bad_bz bad)
  | jmp d =>
    exact select_reject inc s true 0 d tab pc count status ready
      (small _ (by simp [encode])) (fun _ => rfl) (fun _ => bad_jmp bad)

-- The unconditional decrement after dispatch uses truncated subtraction,
-- so the zero count written by rejection survives to the loop condition.
private theorem body_reject {C : List Instr} (inc : (reloc% Increasing) C)
    (s : MSt) (tab : SysReloc.Table C payload s) (pc : s.regs 13 < C.length)
    (count : s.regs 13 + s.regs 10 = C.length) (status : s.regs 12 = 0)
    {i : Instr} (valid : Admitted i) (small : ∀ w ∈ encode i, w < 2^64)
    (record : At s.mem (s.regs 1) (encode i)) {err}
    (bad : lowerI C (s.regs 13) i = .error err) :
    Runs ((reloc% body) patchStmt) s Aborted := by
  have rd := brun_eval readStmt rfl s
  obtain ⟨t,_,ev,flag,n⟩ := dispatch_reject inc (brun readStmt s) tab pc count status valid small
    (read_run i s (has_record record)).1 bad
  cases ev with
  | seq pre branch =>
    cases pre with
    | seq a b =>
      refine ⟨_,_,.seq (.seq (.seq (.seq (.seq (.seq rd a) b) branch) .basic) .basic) .basic,
        flag,?_⟩
      change t.regs 10 - 1 = 0
      rw [n]

-- Induct on the unprocessed suffix. A successful head may patch its own
-- reserved slot. `advance` carries the original table and unread records
-- across that write, so the failing edge need not be the first transfer.
private theorem traverse_reject {C : List Instr} (inc : (reloc% Increasing) C)
    (rest : List Instr) (s : MSt) (cur : (reloc% Cursor) C rest s)
    (valid : ∀ i ∈ rest, Admitted i) (small : ∀ w ∈ assemble rest, w < 2^64)
    {err} (bad : lowerFrom C (s.regs 13) rest = .error err) :
    Runs (.whilenz 10 ((reloc% body) patchStmt)) s Aborted := by
  induction rest generalizing s with
  | nil => cases bad
  | cons i rest ih =>
    obtain ⟨suffix,count,total,status,input,base,space,room,tab,bs,_⟩ := id cur
    rw [List.length_cons] at count space
    have pc : s.regs 13 < C.length := by omega
    rw [List.drop_eq_getElem_cons pc,List.cons.injEq] at suffix
    change At _ _ (encode i ++ assemble rest) at input
    obtain ⟨record,tail⟩ := At_append.mp input
    rw [encode_length] at tail
    change ∀ w ∈ encode i ++ assemble rest, w < 2^64 at small
    cases head : lowerI C (s.regs 13) i with
    | error e =>
      obtain ⟨t,_,ev,flag,n⟩ := body_reject inc s tab pc total status
        (valid i (.head _)) (fun w h => small w (List.mem_append_left _ h)) record head
      exact ⟨t,_,.w_nz (by omega) ev (.w_z n),flag,n⟩
    | ok xs =>
      have more : lowerFrom C (s.regs 13 + 1) rest = .error err := by
        cases eq : lowerFrom C (s.regs 13 + 1) rest <;>
          simp [lowerFrom,head,eq,bind,Except.bind,pure,Except.pure] at bad
        rw [bad]
      have pos : payload + start C (s.regs 13 + 1) = payload + start C (s.regs 13) + xs.length := by
        rw [start_succ C pc,suffix.1,lowerI_len head,Nat.add_assoc]
      obtain ⟨v,run,chunk,p,_,n,x,f,k⟩ := (reloc% body_ok) (reloc% verified) inc s tab
        room pc total status bs suffix.1 base (by omega) record head
      have next := (reloc% advance) inc cur suffix.2 tail (t := v) (by rw [pos]; exact chunk.2)
        p n x f k
      obtain ⟨t,_,loop,post⟩ := ih v next (fun j h => valid j (.tail _ h))
        (fun w h => small w (List.mem_append_right _ h)) (by rw [k,more])
      obtain ⟨_,ev⟩ := run.eval
      exact ⟨t,_,.w_nz (by omega) ev loop,post⟩

/-- On an admitted first-pass image, every error of ordinary RV64 lowering
    causes safe rejection by the generated relocation loop. A prefix may
    already be patched, but the table, input and ELF shell remain unchanged. -/
theorem codegen_reject {C : List Instr} {s : MSt} (alloc : Nat)
    (ready : NativePass.RelocationReady C s) (fits : C.length ≤ NativePass.maxRecords)
    (valid : ∀ i ∈ C, NativePass.Admitted i) (small : ∀ w ∈ assemble C, w < 2^64)
    {err} (bad : Backend.Rv64.lowerA C = .error err) :
    ∃ t, SafeLink.Run (Sys.gen NativeBranch.codegen alloc) s t ∧ t.regs 12 ≠ 0 ∧
      (∀ a, a < NativePass.payload → t.mem a = s.mem a) := by
  have fields : ∀ a, OUT ≤ a → a < OUT + 4*C.length → s.mem a < W := by
    intro a lo hi
    have index : a - OUT < (assemble C).length := by rw [assemble_length]; omega
    have read := ready.input _ index
    rw [Nat.add_sub_of_le lo] at read
    rw [read]; exact small _ (List.getElem_mem _)
  obtain ⟨t,run,frame⟩ := codegen_frame alloc ready fits fields
  obtain ⟨_,ev⟩ := run.eval
  rw [reloc% generated] at ev
  obtain ⟨v,_,loop,flag,_⟩ := traverse_reject (ordered valid) C _ ((reloc% initial) ready fits)
    valid small bad
  have same := (ev.det (.seq (brun_eval _ rfl s) loop)).1
  exact ⟨t,run,by rw [same,flag]; decide,frame⟩

end FormLang.Stage2.NativeReloc
