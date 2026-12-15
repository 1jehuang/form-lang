import FormLang.Architecture.ServiceResidentPacked
import FormLang.Sys.KResidentFraming

/-! Memory projection of a header prefix, not a controller execution. -/
namespace FormLang.Architecture.ServiceResident.Abort.HeaderWrite
open Backend.X64 Sys.KResident
open ServiceResidentPacked (write write_frame write_regs)

private def accounts (x : XSt) (n : Nat) : Store → XSt
  | [] => x
  | (i,b) :: rest =>
    let z := write x (0x11b800 + 16*i) ((putAccount b).take n)
    if n ≤ 16 then z else accounts z (n - 16) rest

/-- Scatter at most `n` bytes of `h.bytes` into the resident header and bank. -/
def receive (x : XSt) (h : Header) (n : Nat) : XSt :=
  let y := write x 0x11b408 ((putLE 8 h.nonce).take n)
  let z := write y 0x11afcc ((putLE 2 h.enabled).take (n - 8))
  if n ≤ 10 then z else accounts z (n - 10) h.accounts

theorem empty (x : XSt) (h : Header) : receive x h 0 = x := rfl

private theorem accounts_frame (x : XSt) (n : Nat) (ps : Store)
    (bound : ∀ p ∈ ps, p.1 < 16) :
    (accounts x n ps).r = x.r ∧ ∀ a, (a < 0x11b800 ∨ 0x11b900 ≤ a) →
      (accounts x n ps).m.mem a = x.m.mem a := by
  induction ps generalizing x n with
  | nil => exact ⟨rfl, fun _ _ => rfl⟩
  | cons p ps ih =>
    obtain ⟨i,b⟩ := p
    have hi : i < 16 := bound (i,b) (by simp)
    let z := write x (0x11b800 + 16*i) ((putAccount b).take n)
    have regs : z.r = x.r := funext (write_regs _ _ _)
    have mem : ∀ a, (a < 0x11b800 ∨ 0x11b900 ≤ a) → z.m.mem a = x.m.mem a := by
      intro a away
      apply write_frame
      intro q lo high
      simp only [List.length_take, putAccount, List.length_append, putLE_length] at high
      unfold cell
      omega
    rw [accounts]
    split
    · exact ⟨regs, mem⟩
    · obtain ⟨r,m⟩ := ih z (n - 16) (fun p hp => bound p (List.mem_cons_of_mem _ hp))
      exact ⟨r.trans regs, fun a ha => (m a ha).trans (mem a ha)⟩

theorem frame_bounded {h : Header} (bound : ∀ p ∈ h.accounts, p.1 < 16) (x : XSt) (n : Nat) :
    (receive x h n).r = x.r ∧ ∀ a, (a < 0x11afc8 ∨ 0x11afd0 ≤ a) →
    (a < 0x11b408 ∨ 0x11b410 ≤ a) → (a < 0x11b800 ∨ 0x11b900 ≤ a) →
    (receive x h n).m.mem a = x.m.mem a := by
  let y := write x 0x11b408 ((putLE 8 h.nonce).take n)
  let z := write y 0x11afcc ((putLE 2 h.enabled).take (n - 8))
  have regs : z.r = x.r := (funext (write_regs y _ _)).trans (funext (write_regs x _ _))
  have mem : ∀ a, (a < 0x11afc8 ∨ 0x11afd0 ≤ a) → (a < 0x11b408 ∨ 0x11b410 ≤ a) →
      z.m.mem a = x.m.mem a := by
    intro a mask nonce
    refine Eq.trans (b := y.m.mem a) ?_ ?_ <;> apply write_frame <;> intro q lo high <;>
      rw [List.length_take, putLE_length] at high <;> unfold cell <;> omega
  unfold receive
  dsimp only
  split
  · exact ⟨regs, fun a ha hb _ => mem a ha hb⟩
  · obtain ⟨r,m⟩ := accounts_frame z (n - 10) h.accounts bound
    exact ⟨r.trans regs, fun a ha hb hc => (m a hc).trans (mem a ha hb)⟩

theorem bound_of_valid {h : Header} (valid : h.Valid) : ∀ p ∈ h.accounts, p.1 < 16 := by
  intro p hp
  have id : p.1 ∈ owners h.enabled := valid.ids ▸ List.mem_map_of_mem hp
  exact List.mem_range.mp (List.mem_filter.mp id).1

theorem frame {h : Header} (valid : h.Valid) (x : XSt) (n : Nat) :
    (receive x h n).r = x.r ∧ ∀ a, (a < 0x11afc8 ∨ 0x11afd0 ≤ a) →
    (a < 0x11b408 ∨ 0x11b410 ≤ a) → (a < 0x11b800 ∨ 0x11b900 ≤ a) →
    (receive x h n).m.mem a = x.m.mem a := by
  exact frame_bounded (bound_of_valid valid) x n

end FormLang.Architecture.ServiceResident.Abort.HeaderWrite
