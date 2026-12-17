import FormLang.Architecture.ServiceResidentAnswerRun

namespace FormLang.Architecture.ServiceResidentWitnessElf.Answer
open Backend.X64
open Dispatch.Low (touch)
open Gate (S)
open Packet (Code)
open Scrub.Low (byte)
open ServiceResidentPacked (store base write clear)
open Sys.KService (Response)
open Sys.KResident (Entry)

private theorem preserve {i n s t} (p : Trail i n s t) (read : S → Nat)
    (localEq : ∀ (s : S) op k, Permit i (s.pc+k) s.cpu op → read (act op k s) = read s) :
    read t = read s := by
  induction n generalizing s with
  | zero => rw [show s = t from p]
  | succ n ih =>
    obtain ⟨safe,u,h,rest⟩ := p
    refine (ih rest).trans ?_
    unfold step at h
    split at h
    · contradiction
    cases e : fetch s.cpu.m.mem s.pc with
    | none => rw [e] at h; contradiction
    | some pair =>
      obtain ⟨op,k⟩ := pair
      rw [e] at h
      cases h
      exact localEq s op k (safe.permit e)

theorem Trail.regs {i n s t} (p : Trail i n s t) (q : Nat) (a : q ≠ 0) (b : q ≠ 2)
    (c : q ≠ 6) (d : q ≠ 8) : t.cpu.r q = s.cpu.r q := by
  apply preserve p (fun u => u.cpu.r q)
  intro u op k _
  have set (r v : Nat) (ne : q ≠ r) : (u.cpu.set r v).r q = u.cpu.r q := by
    unfold XSt.r XSt.set X86.upd
    exact ite_eq_right ne
  cases op
  case scale | cursor | add | dec => exact set 0 _ a
  case limit => exact set 2 _ b
  case invalid | ok => exact set 6 _ c
  case copy => exact set 8 _ d
  case tag | left | right =>
    have z (b : Nat) : (zeroAt u.cpu b).r q = u.cpu.r q := rfl
    exact z _
  case serial =>
    have z (b : Nat) : (bump u.cpu b).r q = u.cpu.r q := rfl
    exact z _
  case cmp | ax | dx | bound => rfl
  case nop | again | result | badDX | badAX | large => rfl
  case joinInvalid | joinResult =>
    have pc (v : Nat) : (S.mk v u.cpu).cpu.r q = u.cpu.r q := rfl
    exact pc _

theorem Trail.keep {i n s t} (p : Trail i n s t) (a : Nat) (ser : a ≠ 0x11b400)
    (away : ∀ p, base i ≤ p → p < base i+271 → a ≠ cell p) :
    t.cpu.m.mem a = s.cpu.m.mem a := by
  apply preserve p (fun u => u.cpu.m.mem a)
  intro u op k h
  have zero (b : Nat) (lo : base i ≤ b) (hi : b < base i+271) :
      (zeroAt u.cpu b).m.mem a = u.cpu.m.mem a :=
    ServiceResidentPacked.store_frame (touch u.cpu b) b 0 a (away b lo hi)
  cases op <;> try rfl
  case tag =>
    simp only [Permit] at h
    apply zero <;> omega
  case left =>
    simp only [Permit] at h
    apply zero <;> omega
  case right =>
    simp only [Permit] at h
    have eq : (u.cpu.r 0+2^64-1) % 2^64 = u.cpu.r 0 - 1 := by
      rw [show u.cpu.r 0+2^64-1 = u.cpu.r 0-1+2^64 by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
    apply zero <;> omega
  case serial =>
    simp only [Permit] at h
    change (bump u.cpu (u.pc+k-0x3448)).m.mem a = _
    rw [h]
    unfold bump XSt.setM X86.upd
    exact ite_eq_right ser

theorem Trail.code {i n s t} (p : Trail i n s t) (hi : i < 16) (c : Code s.cpu.m.mem) :
    Code t.cpu.m.mem := by
  apply c.keep
  intro a lo _
  apply p.keep a (by omega)
  intro b l r
  unfold base at r
  unfold cell
  omega

#print axioms Trail.regs
#print axioms Trail.keep
#print axioms Trail.code

end FormLang.Architecture.ServiceResidentWitnessElf.Answer
