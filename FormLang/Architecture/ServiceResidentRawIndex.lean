import FormLang.Architecture.ServiceResidentTrafficPoll

/-! Receipt cursors count only projected receive bytes, not polls or writes. -/
namespace FormLang.Architecture.ServiceResident.Raw

open Sys.KResident ServiceResidentWitnessElf

def window (d : Nat → UInt8) (i n : Nat) : Bytes :=
  (List.range n).map (fun k => d (i+k))

def Follows (d : Nat → UInt8) (i : Nat) (ops : List Traffic.Op) : Prop :=
  Traffic.stream false ops = window d i (Traffic.stream false ops).length

theorem window_length (d : Nat → UInt8) (i n : Nat) : (window d i n).length = n := by
  simp [window]

private theorem window_add (d : Nat → UInt8) (i n m : Nat) :
    window d i (n+m) = window d i n ++ window d (i+n) m := by
  simp only [window, List.range_add, List.map_append, List.map_map, Function.comp_def,
    Nat.add_assoc]

theorem follows {d : Nat → UInt8} {i n ops tail}
    (eq : window d i n = Traffic.stream false ops ++ tail) : Follows d i ops := by
  have len := congrArg List.length eq
  rw [window_length, List.length_append] at len
  rw [len, window_add] at eq
  exact List.append_inj_left eq.symm (window_length _ _ _).symm

theorem Follows.empty (d : Nat → UInt8) (i : Nat) : Follows d i [] := by
  simp [Follows, Traffic.stream, window]

theorem Follows.append {d : Nat → UInt8} {i a b} (l : Follows d i a)
    (r : Follows d (i+(Traffic.stream false a).length) b) : Follows d i (a ++ b) := by
  unfold Follows at *
  rw [Traffic.stream_append, List.length_append, window_add]
  rw [← r, ← l]

theorem Follows.walk {d : Nat → UInt8} {i ops status j k pass xs} (h : Follows d i ops)
    (r : Traffic.Walk status j ops k pass xs) : Follows d i xs := by
  have pre : ∃ tail, ops = xs ++ tail := by
    clear h
    induction r with
    | done => exact ⟨[], rfl⟩
    | stop => exact ⟨_, rfl⟩
    | move _ _ ih =>
      obtain ⟨tail, rfl⟩ := ih
      exact ⟨tail, rfl⟩
  obtain ⟨tail, rfl⟩ := pre
  unfold Follows at h
  exact follows (h.symm.trans (Traffic.stream_append false xs tail))

theorem Follows.same {d t : Nat → UInt8} {i ops} (h : Follows d i ops)
    (eq : ∀ k, k < (Traffic.stream false ops).length → t (i+k) = d (i+k)) :
    Follows t i ops := by
  apply Eq.trans h
  exact List.map_congr_left fun k hk => (eq k (List.mem_range.mp hk)).symm

#print axioms window_length
#print axioms follows
#print axioms Follows.empty
#print axioms Follows.append
#print axioms Follows.walk
#print axioms Follows.same

end FormLang.Architecture.ServiceResident.Raw
