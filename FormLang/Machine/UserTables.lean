import FormLang.Machine.UserWalk
import FormLang.Machine.UserWindow
import FormLang.Machine.ProcRAM

namespace FormLang.Machine.UserTables
open Proc UserWalk

def Owns (tables : Nat → Prop) (m : Proc.RAM) (cr3 : Proc.Word) : Prop :=
  tables (frame cr3) ∧
  (∀ va a, step m va cr3 39 = some a → tables (frame a) ∧
    ∀ b, step m va a 30 = some b → tables (frame b) ∧
    ∀ c, step m va b 21 = some c → tables (frame c)) ∧
  ∀ va pa, walk m cr3 va = some pa → ¬tables (pa.toNat / 4096 * 4096)

private theorem away (ws : Session.Bytes) (m : RAM) (p : Word)
    (h : ∀ w ∈ ws, ∀ j < 8, w.1 ≠ p + UInt64.ofNat j) :
    readLE (Session.update ws m) p 8 = readLE m p 8 := by
  induction ws generalizing m with
  | nil => rfl
  | cons w ws ih =>
    change readLE (Session.update ws (Session.store w m)) p 8 = _
    rw [ih _ (fun v hv => h v (List.mem_cons_of_mem _ hv))]
    have eq : Session.store w m = writeLE m w.1 w.2.toUInt64 1 := by
      funext x
      simp [Session.store, writeLE, beq_iff_eq]
    rw [eq]
    apply read_write_away
    intro i hi j hj
    have : i = 0 := by omega
    simpa [this] using h w (by simp) j hj

private theorem page {pa va p : Word} {s j : Nat} (hj : j < 8)
    (e : UserWindow.alias pa = slot va p s + UInt64.ofNat j) :
    pa.toNat / 4096 * 4096 = frame p := by
  unfold slot direct at e
  rw [UInt64.add_assoc, ← UInt64.ofNat_add] at e
  have ep := UserWindow.injective (q := UInt64.ofNat (frame p + va.toNat / 2^s % 512 * 8 + j)) e
  rw [ep]
  change ((frame p + va.toNat / 2^s % 512 * 8 + j) % 18446744073709551616) / 4096 * 4096 = _
  unfold frame
  omega

private theorem bindEq {x y : Option Word} {f g : Word → Option Word}
    (e : x = y) (h : ∀ a, y = some a → f a = g a) : (x >>= f) = (y >>= g) := by
  subst x
  cases y with
  | none => rfl
  | some a => exact h a rfl

theorem preserve {tables : Nat → Prop} {m : Proc.RAM} {cr3 : Proc.Word} {ps : Session.Bytes}
    (own : Owns tables m cr3)
    (sent : ∀ w ∈ ps, ∃ va, UserWalk.walk m cr3 va = some w.1) :
    Owns tables (Session.update (UserWindow.high ps) m) cr3 ∧
    ∀ va, UserWalk.walk (Session.update (UserWindow.high ps) m) cr3 va = UserWalk.walk m cr3 va := by
  let n := Session.update (UserWindow.high ps) m
  have same (va p : Word) (s : Nat) (hp : tables (frame p)) : step n va p s = step m va p s := by
    have eq : entry n va p s = entry m va p s := by
      apply away
      intro w hw j hj e
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hw
      obtain ⟨x,hx⟩ := sent v hv
      apply own.2.2 x v.1 hx
      rw [page (pa := v.1) hj e]
      exact hp
    simp only [step, eq]
  have walks (va : Word) : walk n cr3 va = walk m cr3 va := by
    unfold walk
    split
    · apply bindEq (same va cr3 39 own.1)
      intro a A
      have ha := own.2.1 va a A
      apply bindEq (same va a 30 ha.1)
      intro b B
      have hb := ha.2 b B
      apply bindEq (same va b 21 hb.1)
      intro c C
      simp only [same va c 12 (hb.2 c C)]
    · rfl
  change Owns tables n cr3 ∧ _
  refine ⟨⟨own.1, ?_, ?_⟩, walks⟩
  · intro va a A
    simp only [same va cr3 39 own.1] at A
    have ha := own.2.1 va a A
    refine ⟨ha.1, ?_⟩
    intro b B
    simp only [same va a 30 ha.1] at B
    have hb := ha.2 b B
    refine ⟨hb.1, ?_⟩
    intro c C
    simp only [same va b 21 hb.1] at C
    exact hb.2 c C
  · intro va pa h
    simp only [walks va] at h
    exact own.2.2 va pa h

end FormLang.Machine.UserTables
