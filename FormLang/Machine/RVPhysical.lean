import FormLang.Machine.RVWrap
import FormLang.Machine.RVScalar

namespace FormLang.Machine.RVPhysical
open Isa Backend.Rv64 Stage2 Stage2.NativeBootstrap Stage2.NativePhysical Stage2.NativeFetch
open Stage2.NativeTrapRun Stage2.NativeDecode Stage2.NativeMapping

/-- Dynamic retirement count, with device exclusion only for executed accesses. -/
inductive Run (C : List Instr) (N : Nat) : Int → MSt → Int → MSt → Nat → Prop where
  | refl {p s} : Run C N p s p s 0
  | step {p s i q u e v n} : fetch C p = some i → RVWrap.Step N i p s q u →
      ramGuard i s = true → Run C N q u e v n → Run C N p s e v (rvLen i + n)

theorem Run.simulate {C P gp N p s e u n t} (path : Run C N p s e u n)
    (ok : lowerA C = .ok P) (rel : Rel gp N s t) :
    ∃ v, RSteps P (start C p.toNat) t (start C e.toNat) v n ∧ Rel gp N u v := by
  induction path generalizing t with
  | refl => exact ⟨_, .refl, rel⟩
  | step hf st _ _ ih =>
    obtain ⟨_, head, nextRel, _⟩ := st.simulate ok hf rel
    obtain ⟨_, tail, final⟩ := ih nextRel
    exact ⟨_, head.trans tail, final⟩

theorem Run.decoded {C P gp N p s e u n t} (path : Run C N p s e u n)
    (ok : lowerA C = .ok P) (rel : Rel gp N s t) :
    ∃ v, RSteps (P.map canonical) (start C p.toNat) t (start C e.toNat) v n ∧ Rel gp N u v := by
  obtain ⟨_, steps, final⟩ := path.simulate ok rel
  exact ⟨_, decoded_steps steps, final⟩

-- Adapted from NativeMappedLowering's private block lemmas. ADD does not need Safe.
/-- A lowered block falls through until its last instruction, which may
branch. Check each operand in the register state at that instruction. -/
private def Checked : List RInstr → RSt → Prop
  | [], _ => True
  | i :: xs, t => MappedOp i t ∧ (isSeq i = true ∨ xs = []) ∧ Checked xs (exec1 i t)

private theorem checked_block {P pre xs post t}
    (layout : P = pre ++ xs ++ post) (ok : Checked xs t) :
    MappedRun P pre.length t xs.length := by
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
    (rel : Rel GP_VA Resource.memoryEnd s t) (safe : RVWrap.ordinary i = true → Safe Resource.memoryEnd i s)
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
      specialize safe rfl
      obtain ⟨_,ha,rfl⟩ := lowerB_ld ok
      have mapped : Mapped (s.regs ra) := ⟨safe,by simpa [ramGuard] using guard⟩
      simp [Checked,MappedOp,isSeq]
      exact ⟨_,mapped,setup_address rel ha safe⟩
    | st ra rs =>
      specialize safe rfl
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
private theorem mapped_trans {P pc s q u n k}
    (path : RSteps P pc s q u n) (front : MappedRun P pc s n)
    (rest : MappedRun P q u k) : MappedRun P pc s (n+k) := by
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

private theorem mapped {C P p s e u n t} (path : Run C Resource.memoryEnd p s e u n)
    (ok : lowerA C = .ok P) (rel : Rel GP_VA Resource.memoryEnd s t) :
    MappedRun P (start C p.toNat) t n := by
  induction path generalizing t with
  | refl => intro _ _ _ _ _ lt; exact (Nat.not_lt_zero _ lt).elim
  | @step pc x i q y z w k hf st guard _ ih =>
    obtain ⟨_, head, nextRel, _⟩ := st.simulate ok hf rel
    refine mapped_trans head ?_ (ih nextRel)
    obtain ⟨_, lt, idx⟩ := fetch_some hf
    rw [List.getElem?_eq_getElem lt] at idx
    obtain ⟨block,pre,post,lower,layout,len⟩ := (lowerFrom_layout C C 0 P ok).1 pc.toNat lt
    rw [Option.some.inj idx] at lower
    have safe : RVWrap.ordinary i = true → Safe Resource.memoryEnd i x := by
      cases st with
      | normal _ h _ => exact fun _ => h
      | add => simp [RVWrap.ordinary]
    change pre.length = start C pc.toNat at len
    rw [← len, ← lowerI_len lower]
    intro a b c d trace bound read
    exact checked_block layout (checked_lower lower rel safe guard).2 trace bound read

theorem Run.physical {C P p s e u n t m} (path : Run C Resource.memoryEnd p s e u n)
    (ok : lowerA C = .ok P) (rel : Rel GP_VA Resource.memoryEnd s t) (init : Corresponds m t) :
    ∃ v b, RamRun (P.map canonical) (start C p.toNat) t m (start C e.toNat) v b n ∧
      Rel GP_VA Resource.memoryEnd u v ∧ Corresponds b v := by
  obtain ⟨v, steps, final⟩ := path.decoded ok rel
  have maps : MappedRun (P.map canonical) (start C p.toNat) t n := by
    intro q w k i trace lt read
    obtain ⟨j,hj,rfl⟩ := original_fetch read
    have op := mapped path ok rel (original_steps trace) lt hj
    cases j <;> try exact op
    simp only [canonical]
    split <;> trivial
  obtain ⟨b, ram, mem⟩ := realize steps maps init
  exact ⟨v, b, ram, final, mem⟩

/-- Payload ECALL after cold start, not trap delivery. RAM agreement is required
on the placed image, not on the unmodified surrounding bytes. -/
theorem forward {C file text m u n} (h : RVScalar.accept C file = true)
    (small : ∀ x ∈ text, x < 2^64)
    (init : Corresponds (place file.data.toList m) (initialTarget text))
    (path : Run C Resource.memoryEnd 0 (initialForm text) C.length u n) :
    ∃ v b, Observes u v b ∧ ∀ counter, RVScalar.Stops file text m counter (start C C.length) v b n := by
  obtain ⟨_, xs, ok, size, rfl⟩ := RVScalar.accepted h
  obtain ⟨v,b,ram,final,mem⟩ := path.physical ok (initial_rel _ small) init
  rw [Int.toNat_natCast] at ram
  exact ⟨v,b,observes final mem,fun _ => (RVScalar.stops_iff h).mpr
    ⟨_,decode_image ok size,ram,fetch_map_ecall (sim_halt ok)⟩⟩

end FormLang.Machine.RVPhysical
