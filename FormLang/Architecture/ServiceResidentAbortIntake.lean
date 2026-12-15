import FormLang.Architecture.ServiceResidentPacked
import FormLang.Sys.KResidentFraming

/-! Memory projection of bounded rows and a trailing length prefix, not a controller execution. -/
namespace FormLang.Architecture.ServiceResident.Abort
open Backend.X64 Sys.KResident
open ServiceResidentPacked (base store write write_frame write_regs store_frame)

/-- Publish the tag and aligned shadow word only after both length bytes
and the entire payload have been received. -/
private def rows (x : XSt) (n : Nat) : List (Nat × Bytes) → XSt
  | [] => x
  | (i,bs) :: rest =>
    let wire := putPacket bs
    let z := write x (base i + 1) (wire.take n)
    if wire.length ≤ n then
      rows ((store z (base i) 1).setM (0x600400 + 32*i) 1) (n - wire.length) rest
    else z

/-- Receive up to `n` bytes of `b.bytes`, starting with the local mask. -/
def staged (y : XSt) (b : Batch) (n : Nat) : XSt :=
  let z := write y 0x11afce ((putLE 2 b.mask).take n)
  if n < 2 then z else rows z (n - 2) b.packets

theorem staged_zero (y : XSt) (b : Batch) : staged y b 0 = y := rfl

private theorem rows_frame (x : XSt) (n : Nat) (ps : List (Nat × Bytes))
    (fits : ∀ p ∈ ps, p.1 < 16 ∧ p.2.length ≤ 268) :
    (rows x n ps).r = x.r ∧ ∀ a, (a < 0x11c100 ∨ 0x11d1f0 ≤ a) →
      (a < 0x600000 ∨ 0x601000 ≤ a) → (rows x n ps).m.mem a = x.m.mem a := by
  induction ps generalizing x n with
  | nil => exact ⟨rfl, fun _ _ _ => rfl⟩
  | cons p ps ih =>
    obtain ⟨i,bs⟩ := p
    obtain ⟨hi,hs⟩ : i < 16 ∧ bs.length ≤ 268 := fits (i,bs) (by simp)
    let z := write x (base i + 1) ((putPacket bs).take n)
    have regs : z.r = x.r := funext (write_regs _ _ _)
    have mem : ∀ a, (a < 0x11c100 ∨ 0x11d1f0 ≤ a) → z.m.mem a = x.m.mem a := by
      intro a away
      apply write_frame
      intro q lo high
      simp only [base, List.length_take, putPacket, List.length_append, putLE_length] at lo high
      unfold cell
      omega
    rw [rows]
    split
    · obtain ⟨r,m⟩ := ih ((store z (base i) 1).setM (0x600400 + 32*i) 1)
        (n - (putPacket bs).length) (fun p hp => fits p (List.mem_cons_of_mem _ hp))
      refine ⟨r.trans regs, ?_⟩
      intro a ha hb
      refine (m a ha hb).trans ((ite_eq_right (show a ≠ 0x600400 + 32*i by omega)).trans ?_)
      exact (store_frame z (base i) 1 a (by unfold base cell; omega)).trans (mem a ha)
    · exact ⟨regs, fun a ha _ => mem a ha⟩

theorem staged_bounded (b : Batch) (fits : ∀ p ∈ b.packets, p.1 < 16 ∧ p.2.length ≤ 268)
    (y : XSt) (n : Nat) :
    (staged y b n).r = y.r ∧ ∀ a, (a < 0x11afc8 ∨ 0x11afd0 ≤ a) →
    (a < 0x11c100 ∨ 0x11d1f0 ≤ a) → (a < 0x600000 ∨ 0x601000 ≤ a) →
    (staged y b n).m.mem a = y.m.mem a := by
  let z := write y 0x11afce ((putLE 2 b.mask).take n)
  have regs : z.r = y.r := funext (write_regs _ _ _)
  have mem : ∀ a, (a < 0x11afc8 ∨ 0x11afd0 ≤ a) → z.m.mem a = y.m.mem a := by
    intro a away
    apply write_frame
    intro q lo high
    rw [List.length_take, putLE_length] at high
    unfold cell
    omega
  unfold staged
  dsimp only
  split
  · exact ⟨regs, fun a ha _ _ => mem a ha⟩
  · obtain ⟨r,m⟩ := rows_frame z (n-2) b.packets fits
    exact ⟨r.trans regs, fun a ha hb hc => (m a hb hc).trans (mem a ha)⟩

theorem staged_frame {h s b} (ok : Batch.Valid h s b) (y : XSt) (n : Nat) :
    (staged y b n).r = y.r ∧ ∀ a, (a < 0x11afc8 ∨ 0x11afd0 ≤ a) →
    (a < 0x11c100 ∨ 0x11d1f0 ≤ a) → (a < 0x600000 ∨ 0x601000 ≤ a) →
    (staged y b n).m.mem a = y.m.mem a := by
  refine staged_bounded b ?_ y n
  intro p hp
  have id : p.1 ∈ owners b.mask := ok.ids ▸ List.mem_map_of_mem hp
  exact ⟨List.mem_range.mp (List.mem_filter.mp id).1, ok.sizes p hp⟩

/-- Project the next length prefix after the staged rows without publishing a tag. -/
def excessive (y : XSt) (m : Nat) (ps : List (Nat × Bytes)) (lane len n : Nat) : XSt :=
  let b : Batch := ⟨m,ps⟩
  write (staged y b n) (base lane + 1) ((putLE 2 len).take (n - b.bytes.length))

theorem excessive_frame (y : XSt) (m : Nat) (ps : List (Nat × Bytes)) (lane len n : Nat)
    (hi : lane < 16) (fits : ∀ p ∈ ps, p.1 < 16 ∧ p.2.length ≤ 268) :
    (excessive y m ps lane len n).r = y.r ∧ ∀ a, (a < 0x11afc8 ∨ 0x11afd0 ≤ a) →
    (a < 0x11c100 ∨ 0x11d1f0 ≤ a) → (a < 0x600000 ∨ 0x601000 ≤ a) →
    (excessive y m ps lane len n).m.mem a = y.m.mem a := by
  obtain ⟨regs, mem⟩ := staged_bounded ⟨m,ps⟩ fits y n
  unfold excessive
  dsimp only
  refine ⟨(funext (write_regs _ _ _)).trans regs, ?_⟩
  intro a ha hb hc
  refine Eq.trans ?_ (mem a ha hb hc)
  apply write_frame
  intro q lo high
  simp only [base, List.length_take, putLE_length] at lo high
  unfold cell
  omega

-- One length byte is insufficient, even for an empty packet.
example (y : XSt) : (staged y ⟨1,[(0,[])]⟩ 3).m.mem 0x600400 = y.m.mem 0x600400 := rfl
example (y : XSt) : (staged y ⟨1,[(0,[])]⟩ 4).m.mem 0x600400 = 1 := rfl
example (y : XSt) : (staged y ⟨1,[(0,[7,8])]⟩ 5).m.mem 0x600400 = y.m.mem 0x600400 := rfl

#print axioms staged_zero
#print axioms staged_bounded
#print axioms staged_frame
#print axioms excessive_frame
end FormLang.Architecture.ServiceResident.Abort
