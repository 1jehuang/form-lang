import FormLang.Stage2.NativeLoopExit
import FormLang.Stage2.NativeLiteralRuntime
import FormLang.Stage2.NativeLiteralRun
import FormLang.Stage2.NativeLoop

/-! The production first pass on assembled input. Branch holes are not required
    to contain zero: their previous contents are left intact until relocation. -/
namespace FormLang.Stage2.NativePass
open Isa SelfHost SelfHost.Stage1 NativeRuntime NativeCompiler Backend.Rv64

/-- Literal execution is separate from its independently checked register frame. -/
def LiteralSpec : Prop := ∀ s : MSt, s.regs 4 ≤ 26 → s.regs 5 < 2^64 →
  Runs (Sys.gen NativeLiteral.emit) s fun t =>
    t.mem = writeWords s.mem (s.regs 2) (Backend.Rv64.li (5+s.regs 4) (s.regs 5)) ∧
    t.regs 2 = s.regs 2 + (Backend.Rv64.li (5+s.regs 4) (s.regs 5)).length

/-- No displacement assumptions are needed before relocation. -/
def Admitted : Instr → Prop
  | .basic (.li d n) => d ≤ 26 ∧ n < 2^64
  | .basic b => Supported (.basic b)
  | _ => True

/-- Basic words come from the reference lowerer. Branches only reserve space. -/
def emitted : Instr → List Nat
  | .basic b => match lowerB b with
    | .ok xs => xs.map RInstr.encode
    | .error _ => []
  | _ => []

theorem emitted_le (i : Instr) : (emitted i).length ≤ rvLen i := by
  cases i with
  | basic b => cases h : lowerB b <;> simp [emitted,rvLen,h]
  | _ => exact Nat.zero_le _

private def holds26 : Stmt → Bool
  | .basic (.li d _) | .basic (.add d ..) | .basic (.sub d ..)
  | .basic (.ld d _) | .basic (.ldw _ d _) => d != 26
  | .seq a b | .ifz _ a b => holds26 a && holds26 b
  | _ => true

private theorem keep26 (a : Stmt) (h : holds26 a = true) (s : MSt) :
    (brun a s).regs 26 = s.regs 26 := by
  induction a generalizing s with
  | basic b =>
    cases b <;> first | rfl | (simp [holds26] at h; simp [brun, execB, Ne.symm h])
  | seq a b ia ib =>
    simp only [holds26, Bool.and_eq_true] at h
    exact (ib h.2 _).trans (ia h.1 _)
  | ifz r a b ia ib =>
    simp only [holds26, Bool.and_eq_true] at h
    rw [brun]; split
    · exact ia h.1 s
    · exact ib h.2 s
  | _ => rfl

private theorem checked26 : holds26 dispatchStmt = true := by decide +kernel

private def select (lit : Stmt) : Stmt :=
  .ifz 3 (boundedStmt 4 26 (canonicalStmt 6 lit))
    (.seq (.basic (.li 9 6)) (.seq (.basic (.sub 8 9 3)) (.ifz 8
      (boundedStmt 3 7 (.seq (.basic (.li 9 1)) (.basic (.add 2 2 9)))) dispatchStmt)))

private def Done (i : Instr) (s t : MSt) :=
  t.mem = writeWords s.mem (s.regs 2) (emitted i) ∧
  t.regs 2 = s.regs 2 + rvLen i ∧ t.regs 1 = s.regs 1 ∧
  t.regs 10 = s.regs 10 ∧ t.regs 12 = s.regs 12 ∧ t.regs 26 = s.regs 26

private theorem basic_run (lit : Stmt) (s : MSt) (b : Basic) (ok : Supported (.basic b))
    (ready : Ready (.basic b) s) (lo : s.regs 3 ≠ 0) (hi : s.regs 3 < 6) :
    Runs (select lit) s (Done (.basic b) s) := by
  let v := execB (.sub 8 9 3) (execB (.li 9 6) s)
  have nz : v.regs 8 ≠ 0 := Nat.sub_ne_zero_of_lt hi
  have hr : Ready (.basic b) v := ready
  obtain ⟨m,p,q,n,f⟩ := dispatch_run b ok v hr
  have ref := NativeProof.template_correct b ok
  cases eq : lowerB b with
  | error => rw [eq] at ref; contradiction
  | ok xs =>
    rw [eq] at ref
    have words := Except.ok.inj ref
    have len := congrArg List.length words
    rw [List.length_map, encoded_length] at len
    refine ⟨_,_,.ifz_nz lo (.seq .basic (.seq .basic (.ifz_nz nz
      (brun_eval _ dispatch_branching v)))),?_,?_,q,n,f,keep26 _ checked26 v⟩
    · rw [emitted,eq]; dsimp only; rw [words]; exact m
    · rw [rvLen,eq]; dsimp only; rw [len]; exact p

private theorem reserve_run (lit : Stmt) (s : MSt) (i : Instr)
    (lo : 6 ≤ s.regs 3) (hi : s.regs 3 < 8) (hole : emitted i = []) (width : rvLen i = 1) :
    Runs (select lit) s (Done i s) := by
  have z : 6 - s.regs 3 = 0 := Nat.sub_eq_zero_of_le lo
  have nz : 8 - s.regs 3 ≠ 0 := Nat.sub_ne_zero_of_lt hi
  unfold select boundedStmt
  refine ⟨_,_,.ifz_nz (by omega) (.seq .basic (.seq .basic (.ifz_z z
    (.seq .basic (.seq .basic (.ifz_nz nz (.seq .basic .basic))))))),?_⟩
  unfold Done
  rw [hole,width]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

private theorem literal_run (spec : LiteralSpec) (s : MSt) (d n : Nat)
    (hd : d ≤ 26) (hn : n < 2^64) (ready : Ready (.basic (.li d n)) s) :
    Runs (select (Sys.gen NativeLiteral.emit)) s (Done (.basic (.li d n)) s) := by
  obtain ⟨op,a,b,c⟩ := ready
  change s.regs 4 = d at a
  change s.regs 5 = n at b
  let v := execB (.sub 8 9 4) (execB (.li 9 27) s)
  have nz : v.regs 8 ≠ 0 := Nat.sub_ne_zero_of_lt (show s.regs 4 < 27 by omega)
  have va : v.regs 4 = d := a
  have vb : v.regs 5 = n := b
  obtain ⟨t,k,run,m,p⟩ := spec v (by omega) (by omega)
  rw [va,vb] at m p
  have frame := NativeLiteral.emit_frame (compile_run run)
  have lower : lowerB (.li d n) = .ok (liS (5+d) 12 (toS64 n)) := by
    simp [lowerB,reg,hd,show ¬n ≥ 2^64 by omega,bind,Except.bind,pure,Except.pure]
  refine ⟨t,_,.ifz_z op (.seq .basic (.seq .basic (.ifz_nz nz (.ifz_z c run)))),
    ?_,?_,frame 1 rfl,frame 10 rfl,frame 12 rfl,frame 26 rfl⟩
  · rw [emitted,lower]; exact m
  · rw [rvLen,lower]; rw [Backend.Rv64.li,List.length_map] at p; exact p

private theorem select_run (spec : LiteralSpec) (i : Instr) (ok : Admitted i)
    (s : MSt) (hr : Ready i s) :
    Runs (select (Sys.gen NativeLiteral.emit)) s (Done i s) := by
  cases i with
  | basic b =>
    cases b with
    | li d n => exact literal_run spec s d n ok.1 ok.2 hr
    | ldw | stw => contradiction
    | _ => apply basic_run <;> first | exact ok | exact hr | simp [hr.1, encode]
  | bz | jmp => apply reserve_run <;> first | rfl | simp [hr.1, encode]

private def blockBody (lit : Stmt) : Stmt :=
  .seq (.basic (.st 26 2)) <| .seq (.basic (.li 9 1)) <| .seq (.basic (.add 26 26 9)) <|
  .seq readStmt <| .seq (select lit) <|
  .seq (.basic (.li 9 4)) (.basic (.sub 10 10 9))

private def body := blockBody (Sys.gen NativeLiteral.emit)

private def put (m : Nat → Nat) (x p : Nat) (i : Instr) :=
  writeWords (upd m x p) p (emitted i)

private theorem body_run_pass (spec : LiteralSpec) (i : Instr) (ok : Admitted i) (s : MSt)
    (h : HasRecord i (upd s.mem (s.regs 26) (s.regs 2)) (s.regs 1)) :
    Runs body s fun t =>
      t.mem = put s.mem (s.regs 26) (s.regs 2) i ∧ t.regs 1 = s.regs 1 + 4 ∧
      t.regs 2 = s.regs 2 + rvLen i ∧ t.regs 26 = s.regs 26 + 1 ∧
      t.regs 10 = s.regs 10 - 4 ∧ t.regs 12 = s.regs 12 := by
  let v := execB (.add 26 26 9) (execB (.li 9 1) (execB (.st 26 2) s))
  have read := brun_eval readStmt (by rfl) v
  obtain ⟨t,_,run,m,p,q,n,f,x⟩ := select_run spec i ok _ (read_run i v h).1
  refine ⟨_,_,.seq .basic (.seq .basic (.seq .basic (.seq read
    (.seq run (.seq .basic .basic))))),m,q,p,x,?_,f⟩
  exact congrArg (· - 4) n

private def finishAt (table : Nat) : Stmt :=
  .ifz 12 (.seq (.basic (.st 26 2)) (.seq (emitChunksStmt [(0x73, [])])
    (.seq (.basic (.li 11 table)) (.basic (.sub 10 26 11))))) .skip

/-- Exact memory transformation, including terminal table entry and ECALL. -/
def image : List Instr → (Nat → Nat) → Nat → Nat → (Nat → Nat)
  | [], m, x, p => upd (upd m x p) p 0x73
  | i :: is, m, x, p => image is (put m x p i) (x+1) (p+rvLen i)

private theorem has_record {i : Instr} {m : Nat → Nat} {p : Nat}
    (h : At m p (encode i)) : HasRecord i m p := by
  obtain ⟨a,b,c,d,e⟩ := encode_eq i
  rw [e] at h
  simp only [At_cons] at h
  rw [HasRecord, e]
  exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1⟩

private def EndAt (table : Nat) (C : List Instr) (s t : MSt) :=
  t.mem = image C s.mem (s.regs 26) (s.regs 2) ∧
  t.regs 2 = s.regs 2 + (C.map rvLen).sum + 1 ∧
  t.regs 10 = s.regs 26 + C.length - table ∧ t.regs 11 = table ∧ t.regs 12 = 0

private theorem more {b e : Stmt} {s v t : MSt} {c d : Cost Res}
    (nz : s.regs 10 ≠ 0) (one : Eval b s v c)
    (rest : Eval (.seq (.whilenz 10 b) e) v t d) :
    ∃ cost, Eval (.seq (.whilenz 10 b) e) s t cost := by
  cases rest with
  | seq run last => exact ⟨_,.seq (.w_nz nz one run) last⟩

private def finish := finishAt table
private def EndState := EndAt table

private theorem terminal (table : Nat) (s : MSt) (flag : s.regs 12 = 0) :
    Runs (finishAt table) s (EndAt table [] s) := by
  let cs : List Chunk := [(0x73,[])]
  let v := execB (.st 26 2) s
  have exit := straight_eval _ (emitChunks_straight cs) v
  obtain ⟨mem,ptr,frame⟩ := emitChunks_run cs (by simp [SafeChunks,cs]) v
  refine ⟨_,_,.ifz_z flag (.seq .basic (.seq exit (.seq .basic .basic))),
    mem,ptr,?_,rfl,(frame 12 (by decide) (by decide) (by decide) (by decide)).trans flag⟩
  exact congrArg (· - table) (frame 26 (by decide) (by decide) (by decide) (by decide))

private theorem traverse (spec : LiteralSpec) (C : List Instr) (ok : ∀ i ∈ C, Admitted i)
    (s : MSt) (input : At s.mem (s.regs 1) (assemble C)) (count : s.regs 10 = 4*C.length)
    (flag : s.regs 12 = 0) (sep : s.regs 1 + 4*C.length ≤ s.regs 26)
    (space : s.regs 26 + C.length < s.regs 2) :
    Runs (.seq (.whilenz 10 body) finish) s (EndState C s) := by
  induction C generalizing s with
  | nil =>
    obtain ⟨v,_,run,h⟩ := terminal table s flag
    exact ⟨v,_,.seq (.w_z count) run,h⟩
  | cons i is ih =>
    rw [List.length_cons] at count sep space
    have h := At_upd_out (v := s.regs 2) (k := s.regs 26) input
      (.inr (by rw [assemble_length,List.length_cons]; omega))
    change At _ _ (encode i ++ assemble is) at h
    obtain ⟨head,tail⟩ := At_append.mp h
    rw [encode_length] at tail
    obtain ⟨v,_,run,m,q,p,x,n,f⟩ := body_run_pass spec i (ok i (.head _)) s (has_record head)
    have rest : At v.mem (v.regs 1) (assemble is) := by
      rw [m,q]
      apply At_frame tail
      intro k _ hi
      rw [assemble_length] at hi
      exact writeWords_frame _ _ _ _ (.inl (by omega))
    obtain ⟨t,_,both,mem,ptr,num,tbl,good⟩ := ih (fun j hj => ok j (.tail _ hj)) v rest
      (by omega) (f.trans flag) (by omega) (by omega)
    obtain ⟨_,loopRun⟩ := more (by omega) run both
    refine ⟨t,_,loopRun,?_,?_,?_,tbl,good⟩
    · rw [image,mem,m,x,p]
    · rw [List.map_cons,List.sum_cons]; omega
    · rw [List.length_cons]; omega

/-- All pass-two entry data, including the layout at the one-past-end PC. -/
structure RelocationReady (C : List Instr) (t : MSt) : Prop where
  input : At t.mem OUT (assemble C)
  lookup : ∀ k, k ≤ C.length → t.mem (table+k) = payload + start C k
  words : ∀ k (hk : k < C.length), At t.mem (payload + start C k) (emitted C[k])
  halt : t.mem (payload + start C C.length) = 0x73
  cursor : t.regs 2 = payload + start C C.length + 1
  count : t.regs 10 = C.length
  base : t.regs 11 = table
  status : t.regs 12 = 0

/-- Neither the source image nor earlier table entries or words are overwritten. -/
theorem image_frame (C : List Instr) (m : Nat → Nat) (x p a : Nat)
    (hx : a < x ∨ x + C.length < a) (hp : a < p ∨ p + (C.map rvLen).sum < a) :
    image C m x p a = m a := by
  induction C generalizing m x p with
  | nil =>
    simp only [List.length_nil,List.map_nil,List.sum_nil] at hx hp
    simp [image,show a ≠ x by omega,show a ≠ p by omega]
  | cons i is ih =>
    simp only [List.length_cons,List.map_cons,List.sum_cons] at hx hp
    rw [image, ih _ _ _ (by omega) (by omega)]
    unfold put
    have := emitted_le i
    rw [writeWords_frame _ _ _ _ (by omega)]
    simp [show a ≠ x by omega]

private theorem image_layout (C : List Instr) (m : Nat → Nat) (x p : Nat)
    (sep : x + C.length < p) :
    (∀ k, k ≤ C.length → image C m x p (x+k) = p + start C k) ∧
    (∀ k (hk : k < C.length), At (image C m x p) (p + start C k) (emitted C[k])) ∧
    image C m x p (p + start C C.length) = 0x73 := by
  induction C generalizing m x p with
  | nil => simp [image,start,show x ≠ p by simp at sep; omega]
  | cons i is ih =>
    rw [List.length_cons] at sep
    obtain ⟨tbl,words,halt⟩ := ih (put m x p i) (x+1) (p+rvLen i) (by omega)
    rw [image]
    have step (k : Nat) : p + start (i::is) (k+1) = p + rvLen i + start is k := by
      simp [start,Nat.add_assoc]
    refine ⟨?_,?_,?_⟩
    · rintro (_|k) hk
      · simp only [start,List.take_zero,List.map_nil,List.sum_nil,Nat.add_zero]
        rw [image_frame _ _ _ _ _ (.inl (by omega)) (.inl (by omega))]
        unfold put
        rw [writeWords_frame _ _ _ _ (.inl (by omega))]; simp
      · rw [step,show x+(k+1) = x+1+k by omega]
        exact tbl k (Nat.le_of_succ_le_succ hk)
    · rintro (_|k) hk
      · simp only [start,List.take_zero,List.map_nil,List.sum_nil,Nat.add_zero,List.getElem_cons_zero]
        apply At_frame (written (upd m x p) p (emitted i))
        intro a lo hi
        have := emitted_le i
        exact image_frame _ _ _ _ _ (.inr (by omega)) (.inl (by omega))
      · rw [step,List.getElem_cons_succ]; exact words k (Nat.lt_of_succ_lt_succ hk)
    · rw [List.length_cons,step]; exact halt

private def wrapAt (OUT payload table maxRecords : Nat) (lp : Stmt) : Stmt :=
  .seq (.basic (.li 1 OUT)) <| .seq (.basic (.li 2 payload)) <|
  .seq (.basic (.li 26 table)) <| .seq (.basic (.li 12 0)) <|
  .seq (.basic (.li 9 (OUT-1))) <| .seq (.basic (.ld 10 9)) <|
  .seq (.basic (.sub 10 10 1)) <| .seq (.basic (.li 9 (4 * maxRecords))) <|
  .seq (.basic (.sub 8 10 9)) (.ifz 8 (.seq lp finish) rejectStmt)

private def wrap := wrapAt OUT payload table maxRecords

private def tramp (b : Stmt) : Stmt :=
  let n : Int := (compile b).length
  .seq (.asm [.bz 10 2, .jmp 2, .jmp (n+2)]) (.seq b (.asm [.jmp (-(n+3))]))

open SysCodegen

/-- Keep dispatch and the trampoline abstract when checking the generated
    syntax. Only their interfaces, not the literal expansion, need reduction. -/
private theorem generated_aux (lit : Sys.Sys Unit) :
    Sys.gen (pass lit) = wrap (tramp (blockBody (Sys.gen lit))) := by
  have dispatch_gen := emits_gen dispatch_code
  have eq (k : Nat) : Sys.gen (dispatchRecord lit) k = select (Sys.gen lit k) := by
    let next := (lit ⟨k,.skip⟩).2.next
    unfold select
    rw [← dispatch_gen next]
    unfold dispatchRecord
    generalize NativeCompiler.dispatch = d
    rfl
  unfold blockBody
  rw [← eq]
  unfold pass
  generalize dispatchRecord lit = d
  generalize h : loop 10 _ = lp
  have loop_gen (b : Sys.Sys Unit) : Sys.gen (loop 10 b) = tramp (Sys.gen b) := rfl
  refine Eq.trans (b := wrap (Sys.gen lp)) ?_ ?_
  · let k := (lp ⟨16,.skip⟩).2.next
    unfold wrap wrapAt finish finishAt
    rw [← emitChunks_gen _ k]
    generalize emitChunks [(0x73,[])] = ep
    rfl
  · rw [← h,loop_gen,← emits_gen read_code 16]
    rfl

private theorem generated : Sys.gen (pass NativeLiteral.emit) = wrap (tramp body) :=
  generated_aux _

private theorem linked (b : Stmt) :
    compile (wrap (tramp b)) = compile (wrap (.asm (loopCode 10 (compile b)))) := by
  have eq : compile (tramp b) = loopCode 10 (compile b) := rfl
  simp only [wrap,wrapAt,compile,eq]

private theorem far {b e : Stmt} {s t : MSt} {c : Cost Res}
    (h : Eval (.seq (.whilenz 10 b) e) s t c) :
    ∃ d, Eval (.seq (.asm (loopCode 10 (compile b))) e) s t d := by
  cases h with
  | seq run last =>
    obtain ⟨_,steps⟩ := loop_simulation (codeAt_self _) run
    rw [Int.zero_add] at steps
    exact ⟨_,.seq (.asm steps) last⟩

private theorem setup (OUT payload table maxRecords : Nat) (s : MSt) (lp : Stmt) (Q : MSt → Prop)
    (fits : s.mem (OUT-1) - OUT ≤ 4*maxRecords)
    (go : ∀ v : MSt, v.mem = s.mem → v.regs 1 = OUT → v.regs 2 = payload →
      v.regs 26 = table → v.regs 10 = s.mem (OUT-1) - OUT → v.regs 12 = 0 →
      Runs (.seq lp finish) v Q) : Runs (wrapAt OUT payload table maxRecords lp) s Q := by
  unfold wrapAt
  iterate 9 (apply Runs.seq; apply Runs.lf rfl)
  apply Runs.ifz
  · intro _; apply go <;> rfl
  · intro nz; exact (nz (Nat.sub_eq_zero_of_le fits)).elim

private theorem ready (C : List Instr) (s v t : MSt)
    (input : At s.mem OUT (assemble C)) (sep : OUT + 4*C.length ≤ table)
    (space : table + C.length < payload)
    (hm : v.mem = s.mem) (hp : v.regs 2 = payload) (hx : v.regs 26 = table)
    (out : EndState C v t) : RelocationReady C t ∧ t.mem = image C s.mem table payload := by
  obtain ⟨m,p,n,b,f⟩ := out
  rw [hm,hx,hp] at m
  rw [hx,Nat.add_sub_cancel_left] at n
  rw [hp] at p
  obtain ⟨lookup,words,halt⟩ := image_layout C s.mem table payload space
  rw [← m] at lookup words halt
  refine ⟨⟨?_,lookup,words,halt,?_,n,b,f⟩,m⟩
  · rw [m]
    apply At_frame input
    intro a _ h
    rw [assemble_length] at h
    exact image_frame _ _ _ _ _ (.inl (by omega)) (.inl (by omega))
  · simpa only [start,List.take_length] using p

/-- The linked production pass, from the Stage1 output ABI to the exact memory
    and register contract of the relocation pass. No assumption on stale RAM. -/
theorem pass_run (spec : LiteralSpec) (C : List Instr) (ok : ∀ i ∈ C, Admitted i)
    (fits : C.length ≤ maxRecords) (s : MSt) (input : At s.mem OUT (assemble C))
    (len : s.mem (OUT-1) = OUT + 4*C.length) :
    let D := compile (Sys.gen (pass NativeLiteral.emit))
    ∃ t c, Steps D 0 s D.length t c ∧ RelocationReady C t ∧ t.mem = image C s.mem table payload := by
  have sep : OUT + 4*C.length ≤ table := Nat.le_trans (by omega) layout.1
  have space : table + C.length < payload := by
    have : table + maxRecords < payload := by decide
    omega
  have run : Runs (wrap (.asm (loopCode 10 (compile body)))) s fun t =>
      RelocationReady C t ∧ t.mem = image C s.mem table payload := by
    apply setup OUT payload table maxRecords _ _ _ (by omega)
    intro v m q p x n flag
    obtain ⟨t,_,both,out⟩ := traverse spec C ok v (by rw [m,q]; exact input)
      (by omega) flag (by rw [q,x]; exact sep) (by rw [x,p]; exact space)
    obtain ⟨_,done⟩ := far both
    exact ⟨t,_,done,ready C s v t input sep space m p x out⟩
  obtain ⟨t,c,eval,h⟩ := run
  rw [generated,linked]
  exact ⟨t,c,compile_run eval,h⟩

/-- Closed first-pass theorem using the production literal execution proof. -/
theorem pass_correct (C : List Instr) (ok : ∀ i ∈ C, Admitted i)
    (fits : C.length ≤ maxRecords) (s : MSt) (input : At s.mem OUT (assemble C))
    (len : s.mem (OUT-1) = OUT + 4*C.length) :
    let D := compile (Sys.gen (pass NativeLiteral.emit))
    ∃ t c, Steps D 0 s D.length t c ∧ RelocationReady C t ∧ t.mem = image C s.mem table payload :=
  pass_run NativeLiteral.emit_run C ok fits s input len

end FormLang.Stage2.NativePass
