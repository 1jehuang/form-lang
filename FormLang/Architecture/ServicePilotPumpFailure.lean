import FormLang.Architecture.ServicePilotWirePoll

/-! Inversion uses only the deterministic indexed status stream and the per-byte
fuel of `pump`, including zero. The witnesses below assume positive fuel and
freely chosen samples, not that any physical device produces these streams. -/
namespace FormLang.Architecture.ServicePilotWirePoll
open ServicePilotSerial (transfer error_first)

theorem pump_failure {s : Status} {fuel i : Nat} {ops : List ByteOp}
    (h : (pump s fuel i ops).success = false) :
    ∃ bad rest j, ops = (pump s fuel i ops).moved ++ bad :: rest ∧
      pump s fuel i (pump s fuel i ops).moved = ⟨j,true,(pump s fuel i ops).moved⟩ ∧
      transfer s bad.1 j fuel = ((pump s fuel i ops).next,false) := by
  induction ops generalizing i with
  | nil => contradiction
  | cons op ops ih =>
    rw [pump] at h ⊢
    generalize ht : transfer s op.1 i fuel = t at h ⊢
    obtain ⟨v,ok⟩ := t
    cases ok
    · exact ⟨op,ops,i,rfl,rfl,ht⟩
    · simp only [ite_true] at h ⊢
      obtain ⟨bad,rest,j,eq,front,fail⟩ := ih h
      refine ⟨bad,rest,j,congrArg (op :: ·) eq,?_,fail⟩
      rw [pump,ht]; simp only [ite_true,front]

/-- Every sample before the stop is clean and unready in the requested direction. -/
def Waiting (s : Status) (tx : Bool) (i n : Nat) : Prop :=
  ∀ k < n, s (i+k) &&& 0x1e = 0 ∧ ¬ ready (s (i+k)) tx

private theorem waiting_succ (s : Status) (tx : Bool) (i n : Nat) :
    Waiting s tx i (n+1) ↔ (s i &&& 0x1e = 0 ∧ ¬ ready (s i) tx) ∧ Waiting s tx (i+1) n := by
  constructor
  · intro h
    refine ⟨h 0 (Nat.zero_lt_succ _),fun k lt => ?_⟩
    rw [show i+1+k = i+(k+1) by omega]; exact h _ (Nat.succ_lt_succ lt)
  · rintro ⟨first,tail⟩ (_|k) lt
    · exact first
    · rw [show i+k.succ = i+1+k by omega]; exact tail k (Nat.lt_of_succ_lt_succ lt)

private theorem skip_waiting {s : Status} {tx : Bool} {i n : Nat} (h : Waiting s tx i n)
    (left : Nat) : transfer s tx i (n+left) = transfer s tx (i+n) left := by
  induction n generalizing i with
  | zero => simp
  | succ n ih =>
    obtain ⟨⟨clean,miss⟩,tail⟩ := (waiting_succ ..).mp h
    rw [Nat.succ_add,transfer]
    simp only [clean,bne_self_eq_false,Bool.false_eq_true,↓reduceIte]
    rw [ite_eq_right (fun hit => miss (bne_iff_ne.mp hit)), ih tail,
      show i+1+n = i+n.succ by omega]

theorem transfer_failure_iff (s : Status) (tx : Bool) (i fuel j : Nat) :
    transfer s tx i fuel = (j,false) ↔
      (j = i+fuel ∧ Waiting s tx i fuel) ∨
      ∃ k < fuel, j = i+k+1 ∧ Waiting s tx i k ∧ s (i+k) &&& 0x1e ≠ 0 := by
  constructor
  · induction fuel generalizing i with
    | zero => intro h; cases h; exact .inl ⟨rfl,by simp [Waiting]⟩
    | succ n ih =>
      rw [transfer]; split
      · rename_i err
        intro h; cases h
        exact .inr ⟨0,Nat.zero_lt_succ _,rfl,by simp [Waiting],bne_iff_ne.mp err⟩
      · rename_i clean
        by_cases hit : ready (s i) tx
        · rw [ite_eq_left (bne_iff_ne.mpr hit)]; simp
        · have miss := fun h => hit (bne_iff_ne.mp h)
          rw [ite_eq_right miss]
          have first : s i &&& 0x1e = 0 ∧ ¬ ready (s i) tx :=
            ⟨by simpa [bne_iff_ne] using clean,hit⟩
          intro h
          rcases ih (i+1) h with ⟨eq,w⟩ | ⟨k,lt,eq,w,err⟩
          · exact .inl ⟨by omega,(waiting_succ ..).mpr ⟨first,w⟩⟩
          · refine .inr ⟨k+1,by omega,by omega,(waiting_succ ..).mpr ⟨first,w⟩,?_⟩
            rw [show i+(k+1) = i+1+k by omega]; exact err
  · rintro (⟨rfl,w⟩ | ⟨k,lt,rfl,w,err⟩)
    · exact skip_waiting w 0
    · rw [show fuel = k + (fuel-k-1+1) by omega,skip_waiting w,error_first err]

/-- Both directions ready before `cut`, then constant `v`. -/
def cutStatus (cut : Nat) (v : UInt8) : Status := fun k => if k < cut then 0x21 else v

private theorem cut_front (fuel i : Nat) (pre : List ByteOp) (v : UInt8) :
    pump (cutStatus (i+pre.length) v) (fuel+1) i pre = ⟨i+pre.length,true,pre⟩ := by
  induction pre generalizing i with
  | nil => rfl
  | cons op pre ih =>
    rw [List.length_cons,show i+(pre.length+1) = i+1+pre.length by omega]
    have step : transfer (cutStatus (i+1+pre.length) v) op.1 i (fuel+1) = (i+1,true) := by
      have r : cutStatus (i+1+pre.length) v i = 0x21 := ite_eq_left (by omega)
      rw [transfer,r]; cases op.1 <;> rfl
    rw [pump,step]; simp only [ite_true,ih]

theorem pump_error_cut (fuel i : Nat) (pre : List ByteOp) (bad : ByteOp) (rest : List ByteOp)
    (v : UInt8) (err : v &&& 0x1e ≠ 0) :
    pump (cutStatus (i+pre.length) v) (fuel+1) i (pre ++ bad :: rest) =
      ⟨i+pre.length+1,false,pre⟩ := by
  exact error_at (cut_front fuel i pre v) (by simpa [cutStatus] using err) bad rest

theorem pump_silence_cut (fuel i : Nat) (pre : List ByteOp) (bad : ByteOp) (rest : List ByteOp) :
    pump (cutStatus (i+pre.length) 0) (fuel+1) i (pre ++ bad :: rest) =
      ⟨i+pre.length+(fuel+1),false,pre⟩ := by
  have stop : transfer (cutStatus (i+pre.length) 0) bad.1 (i+pre.length) (fuel+1) =
      (i+pre.length+(fuel+1),false) := by
    refine (transfer_failure_iff ..).mpr (.inl ⟨rfl,?_⟩)
    intro k _
    rw [cutStatus,ite_eq_right (by omega)]
    unfold ready
    cases bad.1 <;> decide +kernel
  rw [append (cut_front fuel i pre 0),pump,stop]; simp

#print axioms pump_failure
#print axioms transfer_failure_iff
#print axioms pump_error_cut
#print axioms pump_silence_cut

end FormLang.Architecture.ServicePilotWirePoll
