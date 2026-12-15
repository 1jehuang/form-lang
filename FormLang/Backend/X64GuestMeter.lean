import FormLang.Backend.X64Guest

/-! Exact lowering-weighted guest cost up to, but excluding, RET.
No wrapper, reset, or hardware timing is included. -/
namespace FormLang.Backend.X64.Guest
open Isa Sys KInvoke

/-- Marginal instruction count beyond the five initialization instructions
and the final two-instruction loop test. Rejection skips the suffix. -/
def meter (a : Nat) : List UInt8 → Nat
  | [] => 0
  | x :: xs =>
    if x.toNat = 0 then 21 + meter a xs
    else if x.toNat = 1 then
      if a = 255 then 37 + meter 0 xs else 38 + meter (a+1) xs
    else if x.toNat = 2 then
      if a = 0 then 40 + meter 255 xs else 45 + meter (a-1) xs
    else 41

theorem meter_bound (a : Nat) (xs : List UInt8) : meter a xs ≤ 45 * xs.length := by
  induction xs generalizing a with
  | nil => simp [meter]
  | cons x xs ih =>
    rw [meter,List.length_cons]
    have := ih a
    have := ih 0
    have := ih 255
    have := ih (a+1)
    have := ih (a-1)
    repeat' first | split | omega

-- A suffix certificate checks just the control path and its lowering weights.
-- No separate proof of safety is needed: we match it against an actual SRun.
private inductive Walk : Int → MSt → Nat → Prop where
  | done {s} : Walk 36 s 0
  | step {pc s i pc' s' c k} : fetch guestCode pc = some i →
      stepI i pc s = (pc',s',c) → Walk pc' s' k → Walk pc s (k + xLen i)

private theorem Walk.exact {pc s k} (w : Walk pc s k) {E t c n}
    (r : SRun guestCode E pc s guestCode.length t c n) : n = k := by
  induction w generalizing c n with
  | done =>
    change SRun guestCode E 36 _ 36 _ _ _ at r
    cases r with
    | refl => rfl
    | step hf => rw [show fetch guestCode 36 = none by rfl] at hf; contradiction
  | step hf he _ ih =>
    cases r with
    | refl => rw [fetch_end] at hf; contradiction
    | step hf' he' _ tail =>
      rw [hf] at hf'; cases hf'
      rw [he] at he'; cases he'
      rw [ih tail,Nat.add_comm]

private theorem basic {pc s k} (b : Basic) (hf : fetch guestCode pc = some (.basic b))
    (w : Walk (pc+1) (execB b s) k) : Walk pc s (k + xLen (.basic b)) := .step hf rfl w

private theorem taken {pc s k} (r : Nat) (d : Int) (hf : fetch guestCode pc = some (.bz r d))
    (z : s.regs r = 0) (w : Walk (pc+d) s k) : Walk pc s (k+2) :=
  .step (c := brC) hf (by simp [stepI,z]) w

private theorem next {pc s k} (r : Nat) (d : Int) (hf : fetch guestCode pc = some (.bz r d))
    (nz : s.regs r ≠ 0) (w : Walk (pc+1) s k) : Walk pc s (k+2) :=
  .step (c := brC) hf (by simp [stepI,nz]) w

private theorem jump {pc s k} (d : Int) (hf : fetch guestCode pc = some (.jmp d))
    (w : Walk (pc+d) s k) : Walk pc s (k+1) := .step hf rfl w

private structure Ready (s : MSt) (a p n : Nat) : Prop where
  acc : s.regs 5 = a
  ptr : s.regs 1 = p
  len : s.regs 2 = n
  gas : s.regs 3 = n
  one : s.regs 16 = 1
  top : s.regs 17 = 255

private theorem nop {s a p n k} (h : Ready s a p n) (op : s.regs 18 = 0)
    (tail : ∀ u : MSt, Ready u a p n → u.mem = s.mem → Walk 5 u k) : Walk 11 s (k+4) :=
  taken 18 20 rfl op (jump 4 rfl (jump (-30) rfl (tail s h rfl)))

private theorem inc {s a p n k} (h : Ready s a p n) (op : s.regs 18 = 1) (room : a < 255)
    (tail : ∀ u : MSt, Ready u (a+1) p n → u.mem = s.mem → Walk 5 u k) : Walk 11 s (k+21) := by
  refine next 18 20 rfl (by omega) (basic (.sub 18 18 16) rfl (taken 18 12 rfl ?_
    (basic (.sub 19 17 5) rfl (next 19 3 rfl ?_ (basic (.add 5 5 16) rfl
      (jump 2 rfl (jump 1 rfl (jump 4 rfl (jump (-30) rfl (tail _ ?_ rfl))))))))))
  · simp [execB,upd,h.one,op]
  · simp [execB,upd,h.top,h.acc]; omega
  · constructor <;> simp [execB,upd,h.one,h.acc,h.ptr,h.len,h.gas,h.top]

-- The length and gas tests, load, cursor bump and two decrements cost 17.
private theorem readByte {s a p n k} (h : Ready s a p (n+1))
    (tail : ∀ u : MSt, Ready u a (p+1) n → u.mem = s.mem → u.regs 18 = s.mem p →
      Walk 11 u k) : Walk 5 s (k+17) := by
  refine next 2 31 rfl (by rw [h.len]; omega) (next 3 26 rfl (by rw [h.gas]; omega)
    (basic (.ld 18 1) rfl (basic (.add 1 1 16) rfl (basic (.sub 2 2 16) rfl
    (basic (.sub 3 3 16) rfl (tail _ ?_ rfl ?_))))))
  · constructor <;> simp [execB,upd,h.one,h.acc,h.ptr,h.len,h.gas,h.top]
  · simp [execB,upd,h.ptr]

private theorem incWrap {s p n k} (h : Ready s 255 p n) (op : s.regs 18 = 1)
    (tail : ∀ u : MSt, Ready u 0 p n → u.mem = s.mem → Walk 5 u k) : Walk 11 s (k+20) := by
  refine next 18 20 rfl (by omega) (basic (.sub 18 18 16) rfl (taken 18 12 rfl ?_
    (basic (.sub 19 17 5) rfl (taken 19 3 rfl ?_ (basic (.li 5 0) rfl
      (jump 1 rfl (jump 4 rfl (jump (-30) rfl (tail _ ?_ rfl)))))))))
  · simp [execB,upd,h.one,op]
  · simp [execB,upd,h.top,h.acc]
  · constructor <;> simp [execB,upd,h.one,h.ptr,h.len,h.gas,h.top]

-- Two opcode tests and subtractions precede both decrement and rejection.
private theorem highOp {s a p n k} (h : Ready s a p n) (op : 2 ≤ s.regs 18)
    (tail : ∀ u : MSt, Ready u a p n → u.mem = s.mem → u.regs 18 = s.regs 18 - 2 →
      Walk 15 u k) : Walk 11 s (k+14) := by
  refine next 18 20 rfl (by omega) (basic (.sub 18 18 16) rfl (next 18 12 rfl ?_
    (basic (.sub 18 18 16) rfl (tail _ ?_ rfl ?_))))
  · simp [execB,upd,h.one]; omega
  · constructor <;> simp [execB,upd,h.one,h.acc,h.ptr,h.len,h.gas,h.top]
  · simp [execB,upd,h.one,Nat.sub_sub]

private theorem decWrap {s p n k} (h : Ready s 0 p n) (op : s.regs 18 = 0)
    (tail : ∀ u : MSt, Ready u 255 p n → u.mem = s.mem → Walk 5 u k) : Walk 15 s (k+9) := by
  refine taken 18 5 rfl op (taken 5 3 rfl h.acc (basic (.li 5 255) rfl
    (jump 6 rfl (jump 1 rfl (jump 4 rfl (jump (-30) rfl (tail _ ?_ rfl)))))))
  constructor <;> simp [execB,upd,h.one,h.ptr,h.len,h.gas,h.top]

private theorem decAcc {s a p n k} (h : Ready s a p n) (op : s.regs 18 = 0) (nz : a ≠ 0)
    (tail : ∀ u : MSt, Ready u (a-1) p n → u.mem = s.mem → Walk 5 u k) : Walk 15 s (k+14) := by
  refine taken 18 5 rfl op (next 5 3 rfl (by rwa [h.acc]) (basic (.sub 5 5 16) rfl
    (jump 2 rfl (jump 6 rfl (jump 1 rfl (jump 4 rfl (jump (-30) rfl (tail _ ?_ rfl))))))))
  constructor <;> simp [execB,upd,h.one,h.acc,h.ptr,h.len,h.gas,h.top]

private theorem rejectOp {s : MSt} (op : s.regs 18 ≠ 0) : Walk 15 s 12 :=
  next 18 5 rfl op (basic (.li 2 0) rfl (basic (.li 4 0) rfl (basic (.li 5 0) rfl
    (jump 5 rfl (jump 6 rfl (jump 1 rfl (jump 4 rfl (jump (-30) rfl
      (taken 2 31 rfl rfl .done)))))))))

private theorem loop (xs : List UInt8) {s a p} (h : Ready s a p xs.length) (fits : a < 256)
    (data : ∀ i, i < xs.length → s.mem (p+i) = loadCode xs i) :
    Walk 5 s (2 + meter a xs) := by
  induction xs generalizing s a p with
  | nil => exact taken 2 31 rfl h.len .done
  | cons x xs ih =>
    have hd : s.mem p = x.toNat := data 0 (by simp)
    have tail (b : Nat) (hb : b < 256) (v : MSt) (hv : Ready v b (p+1) xs.length)
        (eq : v.mem = s.mem) : Walk 5 v (2 + meter b xs) := by
      refine ih hv hb fun i hi => ?_
      rw [eq,show p+1+i = p+(i+1) by omega]
      simpa [loadCode] using data (i+1) (by simp [hi])
    rw [meter]
    split
    · rw [show 2 + (21 + meter a xs) = 2 + meter a xs + 4 + 17 by omega]
      refine readByte h fun u hu mem op => nop hu (by omega) fun v hv eq =>
        tail a fits v hv (eq.trans mem)
    split
    · split
      · subst a
        rw [show 2 + (37 + meter 0 xs) = 2 + meter 0 xs + 20 + 17 by omega]
        exact readByte h fun u hu mem op => incWrap hu (by omega) fun v hv eq =>
          tail 0 (by decide) v hv (eq.trans mem)
      · rw [show 2 + (38 + meter (a+1) xs) = 2 + meter (a+1) xs + 21 + 17 by omega]
        exact readByte h fun u hu mem op => inc hu (by omega) (by omega) fun v hv eq =>
          tail _ (by omega) v hv (eq.trans mem)
    split
    · split
      · subst a
        rw [show 2 + (40 + meter 255 xs) = 2 + meter 255 xs + 9 + 14 + 17 by omega]
        exact readByte h fun u hu mem op => highOp hu (by omega) fun w hw m r =>
          decWrap hw (by omega) fun v hv eq => tail _ (by decide) v hv (eq.trans (m.trans mem))
      · rw [show 2 + (45 + meter (a-1) xs) = 2 + meter (a-1) xs + 14 + 14 + 17 by omega]
        exact readByte h fun u hu mem op => highOp hu (by omega) fun w hw m r =>
          decAcc hw (by omega) (by omega) fun v hv eq => tail _ (by omega) v hv (eq.trans (m.trans mem))
    · exact readByte h fun u hu _ op => highOp hu (by omega) fun w _ _ r => rejectOp (by omega)

theorem meter_srun {q p s E t c n} (loaded : Loaded q p s)
    (run : SRun guestCode E 0 s guestCode.length t c n) :
    n = 7 + meter q.input.toNat q.code := by
  rw [show 7 + meter q.input.toNat q.code = 2 + meter q.input.toNat q.code + 5 by omega]
  refine Walk.exact ?_ run
  refine basic (.li 16 1) rfl (basic (.li 17 255) rfl (basic (.li 4 1) rfl
    (basic (.li 5 0) rfl (basic (.add 5 0 5) rfl (loop q.code (p := p) ?_
      q.input.toNat_lt loaded.own)))))
  exact ⟨loaded.arg,loaded.base,loaded.len,loaded.gas,rfl,rfl⟩

end FormLang.Backend.X64.Guest
