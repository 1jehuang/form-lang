import FormLang.Architecture.ServicePlatformUart

/-! Ordered polling for matched UART attempts. Queue contents do not imply
physical delivery or a timing guarantee. -/
namespace FormLang.Architecture.ServicePlatformQueue
open ServicePlatformUart Backend.X64

def cursor (lsr : Nat → Nat) (B n : Nat) (bs : Receipt.Bytes) : Option Nat :=
  bs.foldlM (fun j _ => ServiceFinish.poll lsr j B) n

theorem append (lsr : Nat → Nat) (B n : Nat) (a b : Receipt.Bytes) :
    cursor lsr B n (a ++ b) = (cursor lsr B n a).bind (fun j => cursor lsr B j b) := by
  unfold cursor
  rw [List.foldlM_append]
  rfl

private theorem poll_shift (lsr : Nat → Nat) (B base n : Nat) :
    ServiceFinish.poll lsr (base + n) B =
      (ServiceFinish.poll (fun i => lsr (base + i)) n B).map (base + ·) := by
  induction B generalizing n with
  | zero => rfl
  | succ B ih =>
    rw [ServiceFinish.poll, ServiceFinish.poll, Nat.add_assoc]
    split
    · exact ih _
    · rfl

theorem shift (lsr : Nat → Nat) (B base n : Nat) (bs : Receipt.Bytes) :
    cursor lsr B (base + n) bs = (cursor (fun i => lsr (base+i)) B n bs).map (base + ·) := by
  unfold cursor
  induction bs generalizing n with
  | nil => rfl
  | cons b bs ih =>
    rw [List.foldlM_cons, List.foldlM_cons, poll_shift]
    cases ServiceFinish.poll (fun i => lsr (base+i)) n B with
    | none => rfl
    | some j => exact ih j

theorem exact_cursor {lsr B n q bs last out} (runs : Attempts lsr B n q bs last out) :
    cursor lsr B n bs = last ∧ Effect q bs last out := by
  refine ⟨?_, (attempts_exact runs).2⟩
  unfold cursor
  rw [← (attempts_exact runs).1]
  clear runs
  induction bs generalizing n with
  | nil => rfl
  | cons b bs ih =>
    rw [List.length_cons, List.range_succ_eq_map, List.foldlM_cons, List.foldlM_cons]
    cases ServiceFinish.poll lsr n B with
    | none => rfl
    | some j =>
      simp only [Option.bind_eq_bind, Option.bind_some, List.foldlM_map]
      exact ih (n := j)

theorem complete {lsr B n bs j out} (runs : Attempts lsr B n [] bs (some j) out) :
    out.map UInt8.ofNat = bs := by
  have sent : out = bs.map UInt8.toNat := (exact_cursor runs).2
  simp [sent, List.map_map, Function.comp_def]

theorem prefix_refused {lsr B n bs out} (runs : Attempts lsr B n [] bs none out)
    (eq : bs = Backend.X64StagedRun.wire) (status : Nat) :
    ServiceCertificate.released Backend.X64ShippedAccept.staged status (out.map UInt8.ofNat) = none := by
  obtain ⟨pre, b, post, split, sent⟩ := (exact_cursor runs).2
  cases h : ServiceCertificate.released Backend.X64ShippedAccept.staged status (out.map UInt8.ofNat) with
  | none => rfl
  | some pair =>
    obtain ⟨a, d⟩ := pair
    have len := congrArg List.length ((ServicePlatformRun.release.mp h).2.1.trans eq.symm)
    simp only [sent, split, List.length_map, List.length_append, List.length_nil,
      List.length_cons] at len
    omega

end FormLang.Architecture.ServicePlatformQueue
