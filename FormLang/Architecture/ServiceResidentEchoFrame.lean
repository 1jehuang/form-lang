import FormLang.Architecture.ServiceResidentEchoRun

namespace FormLang.Architecture.ServiceResidentWitnessElf.Echo
open Backend.X64
open Dispatch.Low (touch)
open Packet (Code)
open Scrub.Low (byte)
open Sys.KResident (Entry)
open ServicePilotWirePoll (Status)

theorem initial_machine (v : XSt) (i r : Nat) (out : List UInt8) : machine (initial v i r out) = v := by
  have hr : (machine (initial v i r out)).m.reg = v.m.reg := by
    funext q
    dsimp only [machine]
    split <;> rfl
  dsimp only [machine] at hr ⊢
  rw [hr]
  rfl

private def Memory (x y : XSt) : Prop :=
  (∀ a, ¬ Scratch a → y.m.mem a = x.m.mem a) ∧
  ∀ a, a ≠ 0x11afcb → a/8*8 = 0x11afc8 → byte y a = byte x a

private theorem word (x : XSt) (p v : Nat) (h : Scratch p) (ne : p ≠ 0x11afc8) :
    Memory x (Issue.put x p v) := by
  have keep (a : Nat) (ha : a ≠ p) : (Issue.put x p v).m.mem a = x.m.mem a := by
    simp [Issue.put, X86.upd, ha, touch]
  refine ⟨fun a ha => keep a (by rintro rfl; contradiction), ?_⟩
  intro a _ eq
  unfold byte
  rw [keep _ (by unfold cell; omega)]

private theorem packed (x : XSt) (p : Nat) (v : UInt8)
    (h : (0x11afd0 ≤ p ∧ p < 0x11afe0) ∨ p = 0x11afcb) : Memory x (put x p v) := by
  constructor
  · intro a ha
    exact ServiceResidentPacked.store_frame (touch x p) p v a (by unfold Scratch at ha; unfold cell; omega)
  · intro a ne eq
    exact ServiceResidentPacked.byte_store_ne (touch x p) p v a (by omega)

private def observe (F : List UInt8 → XSt → Prop) (t : S) := F t.sent t.base

-- Match the constructor before comparing projections, avoiding reduction of stack arithmetic.
private theorem observe_mk {F : List UInt8 → XSt → Prop} {x sp bp si di r12 mask out pc i r ax cx dx zf}
    (h : F out x) : observe F ⟨⟨x,sp,bp,si,di,r12,mask,out⟩,pc,i,r,ax,cx,dx,zf⟩ := h

private theorem act_keep (st d : Status) (op : Op) (k : Nat) (s : S) (h : Permit s k op)
    (F : List UInt8 → XSt → Prop) (same : F s.sent s.base)
    (load : ∀ a, F s.sent (touch s.base a))
    (spill : ∀ a v, (a = 0x11af88 ∨ a = 0x11af70 ∨ a = 0x11af78) → F s.sent (Issue.put s.base a v))
    (di : ∀ a v, 0x11afd0 ≤ a ∧ a < 0x11afd8 → F s.sent (put s.base a v))
    (bp : ∀ a v, (0x11afd8 ≤ a ∧ a < 0x11afe0) ∨ a = 0x11afcb → F s.sent (put s.base a v)) :
    observe F (act st d op k s) := by
  cases op
  case input => dsimp only [act, readPort]; split <;> exact same
  case je | jne => dsimp only [act]; split <;> exact same
  all_goals apply observe_mk
  case call => exact spill (pushAddr s) (s.pc+k) (.inl h)
  case saveBP => exact spill (stack s 16) s.bp (.inr (.inl h))
  case save12 => exact spill (stack s 24) s.r12 (.inr (.inr h))
  case storeBP => exact bp (Enroll.prev s.bp) s.ax.toUInt8 h
  case storeDI => exact di (Enroll.prev s.di) s.ax.toUInt8 h
  case fetchWord | compare | restoreBP | restore12 | ret | compareOwner =>
    try dsimp only [act, observe]
    exact load _
  all_goals exact same

private theorem act_frame (st d : Status) (op : Op) (k : Nat) (s : S) (h : Permit s k op) :
    (act st d op k s).sent = s.sent ∧ (act st d op k s).base.m.reg = s.base.m.reg ∧
    Memory s.base (act st d op k s).base := by
  apply act_keep st d op k s h (fun out x => out = s.sent ∧ x.m.reg = s.base.m.reg ∧ Memory s.base x)
  · exact ⟨rfl,rfl,fun _ _ => rfl,fun _ _ _ => rfl⟩
  · intro a; exact ⟨rfl,rfl,fun _ _ => rfl,fun _ _ _ => rfl⟩
  · intro a v ha; exact ⟨rfl,rfl,word _ _ _ (by unfold Scratch; omega) (by omega)⟩
  · intro a v ha; exact ⟨rfl,rfl,packed _ _ _ (by omega)⟩
  · intro a v ha; exact ⟨rfl,rfl,packed _ _ _ (by omega)⟩

theorem Trail.frame {st d n s t} (p : Trail st d n s t) :
    t.sent = s.sent ∧ t.base.r = s.base.r ∧
    (∀ a, ¬ Scratch a → t.base.m.mem a = s.base.m.mem a) ∧
    ∀ a, a ≠ 0x11afcb → a/8*8 = 0x11afc8 → byte t.base a = byte s.base a := by
  induction n generalizing s with
  | zero => rw [show s = t from p]; exact ⟨rfl,rfl,fun _ _ => rfl,fun _ _ _ => rfl⟩
  | succ n ih =>
    obtain ⟨ok,u,hu,rest⟩ := p
    unfold step at hu
    split at hu
    · contradiction
    cases hf : fetch s.base.m.mem s.pc with
    | none => rw [hf] at hu; contradiction
    | some p =>
      obtain ⟨op,k⟩ := p
      rw [hf] at hu
      change (if port s op then some (act st d op k s) else none) = some u at hu
      split at hu
      · cases hu
        obtain ⟨o,r,m,b⟩ := ih rest
        obtain ⟨o',r',m',b'⟩ := act_frame st d op k s (ok.data hf)
        exact ⟨o.trans o',r.trans r',fun a h => (m a h).trans (m' a h),
          fun a h e => (b a h e).trans (b' a h e)⟩
      · contradiction

#print axioms initial_machine
#print axioms Trail.frame
end FormLang.Architecture.ServiceResidentWitnessElf.Echo
