import FormLang.Stage2.NativePhysicalRun
import FormLang.Stage2.NativeSafeRun
import FormLang.Stage2.NativeDecode

/-! The Form-side RAM guard suffices for the ordinary decoded RV64 lowering.
`sim` relates the endpoints of each Form step. Within that step only the
load/store expansions access memory, after computing their address in TP. -/
namespace FormLang.Stage2.NativePhysical
open Isa Backend.Rv64 NativeBootstrap NativeDecode NativeMapping

/-- A lowered block falls through until its last instruction, which may
branch. Check each operand in the register state at that instruction. -/
private def Checked : List RInstr → RSt → Prop
  | [], _ => True
  | i :: xs, t => MappedOp i t ∧ (isSeq i = true ∨ xs = []) ∧ Checked xs (exec1 i t)

private theorem checked_block {P pre xs post t endPC target}
    (layout : P = pre ++ xs ++ post) (ok : Checked xs t) :
    MappedRun P pre.length t endPC target xs.length := by
  induction xs generalizing pre t with
  | nil => intro _ _ _ _ _ lt; exact (Nat.not_lt_zero _ lt).elim
  | cons i xs ih =>
    obtain ⟨op,seq,rest⟩ := ok
    have hf : fetchR P pre.length = some i := by rw [layout]; simp [fetchR]
    intro q u k j path lt read
    cases path with
    | refl => cases Option.some.inj (hf.symm.trans read); exact op
    | @step _ _ _ pc' _ _ _ hf' hn tail =>
      cases Option.some.inj (hf.symm.trans hf')
      rw [List.length_cons] at lt
      have small := Nat.lt_of_succ_lt_succ lt
      have falls := seq.resolve_right (fun e => by simp [e] at small)
      have pos : pc' = ((pre ++ [i]).length : Int) := by
        rw [next_seq falls] at hn
        simpa using (Option.some.inj hn).symm
      subst pc'
      exact ih (pre := pre ++ [i]) (by simp [layout]) rest tail small read

private theorem li_ops (rd fuel : Nat) (v : Int) :
    ∀ i ∈ liS rd fuel v, ∀ t, MappedOp i t := by
  induction fuel generalizing v with
  | zero => simp [liS]
  | succ fuel ih =>
    rw [liS]
    split
    · simp [MappedOp]
    split
    · dsimp only; split <;> simp [MappedOp]
    · dsimp only
      rw [List.forall_mem_append]
      exact ⟨ih _,by split <;> simp [MappedOp]⟩

private theorem pure_block {xs : List RInstr} (seq : ∀ i ∈ xs, isSeq i = true)
    (ops : ∀ i ∈ xs, ∀ t, MappedOp i t) (t : RSt) : Checked xs t := by
  induction xs generalizing t with
  | nil => trivial
  | cons i xs ih =>
    rw [List.forall_mem_cons] at seq ops
    exact ⟨ops.1 t,.inl seq.1,ih seq.2 ops.2 _⟩

private def setup (t : RSt) (ra : Nat) : RSt :=
  exec1 (.add TP TP GP) (exec1 (.slli TP (5+ra) 3) t)

private theorem setup_address {s t ra} (rel : Rel GP_VA Resource.memoryEnd s t)
    (home : ra ≤ 26) (bound : s.regs ra < Resource.memoryEnd) :
    (setup t ra).rd TP = GP_VA + 8*s.regs ra := by
  have room := rel.room
  have gp : t.rd GP = GP_VA := rel.gpx
  simp only [setup,exec1,set_rd_self _ (by decide : TP ≠ 0),
    rd_set _ _ _ GP (by decide),ite_eq_right (by decide : GP ≠ TP),gp,rel.rd home]
  rw [wr_cast]
  unfold wr
  omega

private theorem setup_word {s t ra rs} (rel : Rel GP_VA Resource.memoryEnd s t)
    (home : rs ≤ 26) : (setup t ra).rd (5+rs) < 2^64 := by
  have diff : 5+rs ≠ TP := by unfold TP; omega
  simp only [setup,exec1,rd_set _ _ _ (5+rs) (by omega),ite_eq_right diff,rel.rd home]
  exact rel.word rs home

private theorem checked_lower {C pc i xs s t} (ok : lowerI C pc i = .ok xs)
    (rel : Rel GP_VA Resource.memoryEnd s t) (safe : Safe Resource.memoryEnd i s)
    (guard : ramGuard i s = true) : 0 < xs.length ∧ Checked xs t := by
  cases i with
  | bz _ _ =>
    obtain ⟨_,_,_,rfl⟩ := lowerI_bz ok
    exact ⟨Nat.zero_lt_one,trivial,.inr rfl,trivial⟩
  | jmp _ =>
    obtain ⟨_,_,rfl⟩ := lowerI_jmp ok
    exact ⟨Nat.zero_lt_one,trivial,.inr rfl,trivial⟩
  | basic b =>
    change lowerB b = .ok xs at ok
    cases b with
    | li _ _ =>
      obtain ⟨_,_,rfl⟩ := lowerB_li ok
      exact ⟨liS_len_pos _ _ _ (by decide),pure_block (liS_seq _ _ _) (li_ops _ _ _) t⟩
    | add _ _ _ =>
      obtain ⟨_,_,_,rfl⟩ := lowerB_add ok
      simp [Checked,MappedOp,isSeq]
    | sub _ _ _ =>
      obtain ⟨_,_,_,rfl⟩ := lowerB_sub ok
      simp [Checked,MappedOp,isSeq]
    | ld rd ra =>
      obtain ⟨_,ha,rfl⟩ := lowerB_ld ok
      have mapped : Mapped (s.regs ra) := ⟨safe,by simpa [ramGuard] using guard⟩
      simp [Checked,MappedOp,isSeq]
      exact ⟨_,mapped,setup_address rel ha safe⟩
    | st ra rs =>
      obtain ⟨ha,hr,rfl⟩ := lowerB_st ok
      have mapped : Mapped (s.regs ra) := ⟨safe,by simpa [ramGuard] using guard⟩
      simp [Checked,MappedOp,isSeq]
      exact ⟨⟨_,mapped,setup_address rel ha safe⟩,setup_word rel hr⟩
    | fence =>
      change Except.ok [RInstr.sfence] = _ at ok
      cases ok
      exact ⟨Nat.zero_lt_one,trivial,.inl rfl,trivial⟩
    | ldw | stw => simp [ramGuard] at guard

/-- A reachable prefix either ends in the first block, or deterministically
passes through its simulated endpoint before reaching the following block. -/
private theorem mapped_trans {P pc s q u n endPC t k}
    (path : RSteps P pc s q u n) (front : MappedRun P pc s q u n)
    (rest : MappedRun P q u endPC t k) : MappedRun P pc s endPC t (n+k) := by
  induction path with
  | refl => rw [Nat.zero_add]; exact rest
  | step hf hn _ ih =>
    rw [Nat.succ_add]
    intro a v l j trace lt read
    cases trace with
    | refl => exact front .refl (Nat.zero_lt_succ _) read
    | step hf' hn' tail =>
      cases Option.some.inj (hf.symm.trans hf')
      cases Option.some.inj (hn.symm.trans hn')
      exact ih (fun p h f => front (.step hf hn p) (Nat.succ_lt_succ h) f)
        rest tail (Nat.lt_of_succ_lt_succ lt) read

/-- Each source step covers at least one retirement, so induction on the
target budget also covers loops and prefixes ending inside a block. -/
private theorem mapped_path {C xs pc s t endPC target n}
    (ok : lowerA C = .ok xs) (rel : Rel GP_VA Resource.memoryEnd s t)
    (lo : 0 ≤ pc) (hi : pc ≤ (C.length : Int)) (safe : ReachableSafe C Resource.memoryEnd pc s)
    (guard : ∀ {p v k i}, Steps C pc s p v k → fetch C p = some i → ramGuard i v = true) :
    MappedRun xs (start C pc.toNat) t endPC target n := by
  induction n generalizing pc s t with
  | zero => intro _ _ _ _ _ lt; exact (Nat.not_lt_zero _ lt).elim
  | succ n ih =>
    intro _ _ _ _ trace bound read
    by_cases done : pc = C.length
    · subst pc
      rw [Int.toNat_natCast] at trace
      have halt := sim_halt ok
      cases trace with
      | refl => cases Option.some.inj (halt.symm.trans read); trivial
      | step hf hn _ => rw [halt] at hf; cases hf; cases hn
    have lt : pc.toNat < C.length := by omega
    have hf : fetch C pc = some C[pc.toNat] := by
      rw [fetch, ite_eq_left lo, List.getElem?_eq_getElem lt]
    obtain ⟨q,u,c,hs⟩ := show ∃ q u c, stepI C[pc.toNat] pc s = (q,u,c) from ⟨_,_,_,rfl⟩
    have one := SRun.step hf hs (safe .refl hf) .refl
    obtain ⟨t',steps,rel',lo',hi'⟩ := sim ok one t lo hi rel
    rw [Nat.add_zero] at steps
    obtain ⟨block,pre,post,lower,layout,len⟩ := (lowerFrom_layout C C 0 xs ok).1 pc.toNat lt
    obtain ⟨width,checked⟩ := checked_lower lower rel (safe .refl hf) (guard .refl hf)
    rw [lowerI_len lower] at width
    change pre.length = start C pc.toNat at len
    have front : MappedRun xs (start C pc.toNat) t (start C q.toNat) t' (rvLen C[pc.toNat]) := by
      rw [← len,← lowerI_len lower]
      exact checked_block (endPC := start C q.toNat) (target := t') layout checked
    have rest : MappedRun xs (start C q.toNat) t' endPC target n :=
      ih rel' lo' hi' (fun p f => safe (.step hf hs p) f) (fun p f => guard (.step hf hs p) f)
    exact mapped_trans (endPC := endPC) (t := target) steps front rest trace (by omega) read

private theorem original_fetch {xs pc i} (read : fetchR (xs.map canonical) pc = some i) :
    ∃ j, fetchR xs pc = some j ∧ canonical j = i := by
  unfold fetchR at *
  split at read
  · rename_i pos
    rw [ite_eq_left pos]
    rw [List.getElem?_map] at read
    exact Option.map_eq_some_iff.mp read
  · contradiction

private theorem original_steps {xs pc s q u k} (path : RSteps (xs.map canonical) pc s q u k) :
    RSteps xs pc s q u k := by
  induction path with
  | refl => exact .refl
  | step hf hn _ ih =>
    obtain ⟨j,hj,rfl⟩ := original_fetch hf
    rw [next_canonical] at hn
    rw [exec_canonical] at ih
    exact .step hj hn ih

private theorem mapped_decoded {C xs s t endPC target n}
    (ok : lowerA C = .ok xs) (rel : Rel GP_VA Resource.memoryEnd s t)
    (safe : ReachableSafe C Resource.memoryEnd 0 s)
    (guard : ∀ {pc v k i}, Steps C 0 s pc v k → fetch C pc = some i → ramGuard i v = true) :
    MappedRun (xs.map canonical) 0 t endPC target n := by
  have mapped : MappedRun xs 0 t endPC target n :=
    mapped_path (endPC := endPC) (target := target) ok rel (by decide : (0 : Int) ≤ 0)
      (by omega) safe guard
  intro q v k i trace lt read
  obtain ⟨j,hj,rfl⟩ := original_fetch read
  have op := mapped (original_steps trace) lt hj
  cases j <;> try exact op
  simp only [canonical]
  split <;> trivial

/-- Dynamic Form safety supplies bounds, `ramGuard` excludes UART, and
the ordinary RV64 state relation supplies the stored-word width. No
target address or final-state premise is required. -/
theorem lowering_mapped {C xs s t u c n target}
    (ok : lowerA C = .ok xs) (rel : Rel GP_VA Resource.memoryEnd s t)
    (path : SRun C Resource.memoryEnd 0 s C.length u c n)
    (guard : ∀ {pc v k i}, Steps C 0 s pc v k → fetch C pc = some i → ramGuard i v = true) :
    MappedRun (xs.map canonical) 0 t (start C C.length) target n :=
  mapped_decoded (endPC := start C C.length) (target := target) ok rel
    (safe_of_halted_run path (fetch_end C)) guard

private theorem reflect_mapped {P pc s m endPC t b n}
    (path : RamRun P pc s m endPC t b n) (mapped : MappedRun P pc s endPC t n)
    (init : Corresponds m s) : RSteps P pc s endPC t n ∧ Corresponds b t := by
  induction path with
  | refl => exact ⟨.refl,init⟩
  | step hf hn op _ ih =>
    obtain ⟨_,expected,rel⟩ := realize_op (mapped .refl (Nat.zero_lt_succ _) hf) init
    obtain ⟨rfl,rfl⟩ := op.unique expected
    obtain ⟨tail,final⟩ := ih (fun p lt read =>
      mapped (.step hf hn p) (Nat.succ_lt_succ lt) read) rel
    exact ⟨.step hf hn tail,final⟩

/-- Every finite physical execution reflects to the same decoded RV64
prefix and maintains byte/word agreement. The Form program need not halt. -/
theorem ram_reflect {C xs s t pc v n m m'}
    (ok : lowerA C = .ok xs) (rel : Rel GP_VA Resource.memoryEnd s t)
    (safe : ReachableSafe C Resource.memoryEnd 0 s)
    (guard : ∀ {pc v k i}, Steps C 0 s pc v k → fetch C pc = some i → ramGuard i v = true)
    (init : Corresponds m t) (path : RamRun (xs.map canonical) 0 t m pc v m' n) :
    RSteps (xs.map canonical) 0 t pc v n ∧ Corresponds m' v :=
  reflect_mapped path (mapped_decoded (endPC := pc) (target := v) ok rel safe guard) init

end FormLang.Stage2.NativePhysical
