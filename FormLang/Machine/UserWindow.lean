import FormLang.Machine.Session

namespace FormLang.Machine.UserWindow
open Proc Spine Supervisor Session

def alias (pa : Proc.Word) : Proc.Word := 0xffff800000000000 + pa
def high (ws : Session.Bytes) := ws.map fun (p,b) => (alias p,b)
def Range (ws : Session.Bytes) := ∀ w ∈ ws, 0x400000 ≤ w.1.toNat ∧ w.1.toNat < 0xc0000000

variable {f : File} {ws : Bytes} {p q : Word}

theorem nonwrap (hp : p.toNat < 0xc0000000) :
    (alias p).toNat = 0xffff800000000000 + p.toNat := by
  rw [alias, UInt64.toNat_add]
  exact Nat.mod_eq_of_lt (by change 0xffff800000000000 + p.toNat < 2^64; omega)

theorem injective (e : alias p = alias q) : p = q := by
  unfold alias at e
  have t := congrArg UInt64.toBitVec e
  rw [UInt64.toBitVec_add, UInt64.toBitVec_add] at t
  apply UInt64.toBitVec_inj.mp
  rw [BitVec.add_comm, BitVec.add_comm _ q.toBitVec] at t
  simpa using congrArg (fun x => x - (0xffff800000000000 : UInt64).toBitVec) t

theorem separated (hp : p.toNat < 0xc0000000) (hq : q.toNat < 0xc0000000) : alias p ≠ q := by
  have := nonwrap hp
  intro e
  rw [e] at this
  omega

private theorem safe (ok : BootElf.accept f = true) (hp : 0x400000 ≤ p.toNat) :
    ¬Guard.desc p ∧ (p.toNat < 0x100000 ∨ (text f).limit ≤ p.toNat) := by
  have sz := (BootElf.checked ok).2.2.2.1
  simp only [Guard.desc, text, codeView]
  omega

theorem apart (ok : BootElf.accept f = true) (h : Range ws) : Apart f (high ws) := by
  intro w hw
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hw
  apply safe ok
  change 0x400000 ≤ (alias v.1).toNat
  rw [nonwrap (h v hv).2]
  omega

theorem apartBoth (ok : BootElf.accept f = true) (h : Range ws) : Apart f (high ws ++ ws) := by
  intro w hw
  rcases List.mem_append.mp hw with ha | ha
  · exact apart ok h w ha
  · exact safe ok (h w ha).1

theorem unchanged (m : RAM) (a : Word) (h : ∀ w ∈ ws, a ≠ w.1) : update ws m a = m a := by
  induction ws generalizing m with
  | nil => rfl
  | cons w ws ih =>
    change update ws (store w m) a = _
    rw [ih _ (fun v hv => h v (List.mem_cons_of_mem _ hv))]
    exact ite_eq_right (h w (by simp))

theorem normalize (m n : RAM) (e : m (alias p) = n p) :
    update (high ws) m (alias p) = update ws n p := by
  induction ws generalizing m n with
  | nil => exact e
  | cons w ws ih =>
    change update (high ws) (store (alias w.1,w.2) m) (alias p) = update ws (store w n) p
    apply ih
    have eq : alias p = alias w.1 ↔ p = w.1 := ⟨injective, congrArg alias⟩
    simp only [store, eq, e]

theorem coherent (m : RAM) (h : Range ws) (hp : p.toNat < 0xc0000000)
    (e : m (alias p) = m p) :
    update (high ws ++ ws) m (alias p) = update (high ws ++ ws) m p := by
  have split : update (high ws ++ ws) m = update ws (update (high ws) m) := by
    simp only [update, List.foldl_append]
  rw [split, unchanged _ (alias p) (fun w hw => separated hp (h w hw).2)]
  apply normalize
  rw [unchanged m p, e]
  intro w hw
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hw
  exact Ne.symm (separated (h v hv).2 hp)

end FormLang.Machine.UserWindow
