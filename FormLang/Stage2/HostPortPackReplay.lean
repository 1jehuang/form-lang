import FormLang.Stage2.HostPortPackString

/-!
# Replay every retired step from the decoded transfer fragment

Use the verified image only to establish instruction forms (including
nonnegative branch targets). Branch conditions, REP and LOOP counters,
and data addresses come from the synchronized machines at each step.
There is no fixed trip count or successful-return assumption here.
-/
namespace FormLang.Stage2.HostPort.Pack
open Artifact (Bytes)
open Backend.X64 (XSt gnum)
open LinuxExec (State)
open LinuxPack (Op)

variable {bs : Bytes} {w : Window} {a b : XSt} {x : State} {pc len exit : Nat} {rel : Int}

private def legal (pc len : Nat) : Op → Bool
  | .cmpI _ r _ => decide (gnum (regAt r) = r)
  | .cmpR l r | .load l r _ => decide (gnum (regAt l) = l ∧ gnum (regAt r) = r)
  | .test r => decide (r = 1)
  | .jcc _ d | .loop d => decide (0 ≤ ((pc+len : Nat) : Int) + d)
  | .mov r v => decide (gnum (regAt r) = r ∧ v < 2^32)
  | .lea d r i _ => decide (gnum (regAt d) = d ∧ gnum (regAt r) = r ∧ gnum (regAt i) = i)
  | .lods k => decide (k = 4 ∨ k = 8)
  | .stos k => decide (k = 1 ∨ k = 4 ∨ k = 8)
  | _ => true

private theorem legal_code : LinuxPack.code.all (fun (pc,op,len) => legal pc len op) = true := by
  decide +kernel

private theorem legal_fetch {op : Op} (ok : LinuxSeed.verify bs = true)
    (f : LinuxPack.fetch (LinuxPack.image bs) pc = some (op,len)) : legal pc len op = true := by
  rw [LinuxPack.verified_image ok] at f
  change LinuxPack.code.lookup pc = some (op,len) at f
  obtain ⟨pre,rest,eq,_⟩ := List.lookup_eq_some_iff.mp f
  have mem : (pc,op,len) ∈ LinuxPack.code := by
    rw [eq]; exact List.mem_append.mpr (.inr (.head _))
  exact List.all_eq_true.mp legal_code _ mem

private theorem Sync.jcc (h : Sync w a x) (c : LinuxPack.Cond)
    (room : 0 ≤ ((pc+len : Nat) : Int) + rel) : Replay w x (LinuxPack.tick (.jcc c rel) pc len a)
      (tick w.env pc len x (.jcc c rel)) := by
  change Replay w x _ (if CheckedIO.taken x c then LinuxExec.jump (pc+len) rel x
    else some (pc+len,x))
  rw [LinuxPack.tick,h.taken]
  split
  · rw [LinuxExec.jump,ite_eq_left room]; exact Replay.dry h rfl
  · exact Replay.dry h rfl

private theorem Sync.loop (h : Sync w a x) (room : 0 ≤ ((pc+len : Nat) : Int) + rel) :
    Replay w x (LinuxPack.tick (.loop rel) pc len a) (tick w.env pc len x (.loop rel)) := by
  let y := x.set .rcx (x.reg .rcx-1)
  change Replay w x _ (if x.reg .rcx-1 == 0 then some (pc+len,y) else LinuxExec.jump (pc+len) rel y)
  simp only [LinuxPack.tick,zero,← h.dec,decide_eq_true_eq]
  split
  · exact Replay.dry (h.set .rcx h.dec) rfl
  · rw [LinuxExec.jump,ite_eq_left room]; exact Replay.dry (h.set .rcx h.dec) rfl

private theorem Sync.inc (h : Sync w a x) : Replay w x (LinuxPack.tick .incRSI pc len a)
    (tick w.env pc len x .incRSI) := by
  have value : (a.r 6+1)%2^64 = (x.reg .rsi+1).toNat := by
    rw [UInt64.toNat_add,show a.r 6 = (x.reg .rsi).toNat from h.reg .rsi]; rfl
  simp only [LinuxPack.tick,tick,zero,← value,← h.cf]
  exact Replay.dry ((h.set .rsi value).flags a.cf (decide ((a.r 6+1)%2^64 = 0))) rfl

private theorem Sync.shr (h : Sync w a x) : Replay w x (LinuxPack.tick .shrRAX32 pc len a)
    (tick w.env pc len x .shrRAX32) := by
  have rax : a.r 0 = (x.reg .rax).toNat := h.reg .rax
  have small : a.r 0 / 2^32 < 2^64 :=
    Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (rax ▸ (x.reg .rax).toNat_lt)
  simp only [LinuxPack.tick,tick,← rax]
  exact Replay.dry ((h.setNat .rax small).flags (decide (a.r 0 / 2^31 % 2 = 1))
    (decide (a.r 0 / 2^32 = 0))) rfl

private theorem Sync.step (h : Sync w a x) (op : Op) (good : legal pc len op = true) :
    Replay w x (LinuxPack.tick op pc len a) (tick w.env pc len x op) := by
  cases op <;> simp only [legal,decide_eq_true_eq] at good
  case cmpI bits r i =>
    rw [LinuxPack.tick,h.get good]
    exact Replay.dry (h.cmp ((x.reg (regAt r)).toNat % 2^bits) i) rfl
  case cmpR l r =>
    rw [LinuxPack.tick,h.get good.1,h.get good.2]
    exact Replay.dry (h.cmp (x.reg (regAt l)).toNat (x.reg (regAt r)).toNat) rfl
  case test r =>
    subst r
    have rcx : a.r 1 = (x.reg .rcx).toNat := h.reg .rcx
    simp only [LinuxPack.tick,LinuxPack.flags,tick,zero,← rcx,Nat.not_lt_zero,decide_false]
    exact Replay.dry (h.flags false (decide (a.r 1 = 0))) rfl
  case jcc c d => exact h.jcc c good
  case mov r v =>
    have small : v = (UInt64.ofNat v).toNat := (Nat.mod_eq_of_lt (show v < 2^64 by omega)).symm
    exact Replay.dry (h.setNum good.1 small) rfl
  case load d base disp => exact h.load good.1 good.2 disp
  case lea d r i scale =>
    have value : (a.r r + scale*a.r i)%2^64 =
        (x.reg (regAt r) + UInt64.ofNat scale * x.reg (regAt i)).toNat := by
      change (UInt64.ofNat (a.r r + scale*a.r i)).toNat = _
      rw [h.get good.2.1,h.get good.2.2,UInt64.ofNat_add,UInt64.ofNat_mul,
        UInt64.ofNat_toNat,UInt64.ofNat_toNat]
    exact Replay.dry (h.setNum good.1 value) rfl
  case movzxByte => exact h.movzx
  case incRSI => exact h.inc
  case lods => exact h.lods (by omega) (by omega)
  case stos => exact h.stos (by omega) (by omega)
  case shrRAX32 => exact h.shr
  case loop => exact h.loop good
  case repMovsq => exact h.rep
  case ret | syscall => exact Replay.none

theorem Sync.run (h : Sync w a x) (ok : LinuxSeed.verify bs = true)
    (run : LinuxPack.Run (LinuxPack.image bs) pc a exit b) :
    ∃ y, Steps bs w.env pc x exit y ∧ Sync w b y ∧ ∀ p, OffRAM w p → y.mem p = x.mem p := by
  induction run generalizing x with
  | refl => exact ⟨x,.refl,h,fun _ _ => rfl⟩
  | step f t _ ih =>
    obtain ⟨y,retired,mid,first⟩ := h.step _ (legal_fetch ok f) t
    obtain ⟨z,rest,last,frame⟩ := ih mid
    exact ⟨z,.step f retired rest,last,fun p hp => (frame p hp).trans (first p hp)⟩

end FormLang.Stage2.HostPort.Pack
