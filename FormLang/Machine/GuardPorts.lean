import FormLang.Machine.Guard
import FormLang.Machine.PortReturn

namespace FormLang.Machine.GuardPorts
open Proc GateOrigins Spine Supervisor

private theorem high {a : Word} (ha : Guard.desc a) (p : Word)
    (lo : 0x123280 ≤ p.toNat) (hi : p.toNat ≤ 0x16d020) : PhysicalFetch.away p 176 a := by
  intro i h eq
  have t := congrArg UInt64.toNat eq
  simp only [UInt64.toNat_add, UInt64.toNat_ofNat'] at t
  unfold Guard.desc at ha
  omega

private theorem released (b : Ports.Bank) (m : RAM) (p : Word)
    (safe : ∀ a, Guard.desc a → PhysicalFetch.away p 176 a) :
    Guard.Keep m (Guard.mem (release b m p).next) := by
  simp only [release]
  split
  · intro a ha
    have off (j i : Nat) (h : j+i < 176) : p + UInt64.ofNat j + UInt64.ofNat i ≠ a := by
      rw [UInt64.add_assoc, ← UInt64.ofNat_add]
      exact safe a ha _ h
    exact ReturnBytes.frame m p a (fun i hi =>
      ⟨off 144 i (by omega), off 168 i (by omega), off 152 i (by omega)⟩)
  · exact Guard.self m

theorem port {f : File} {top : Nat} {k : Kernel.Image} {x : Out} {o : Primitives.Op}
    (ok : AllowedPort f top x o) (guarded : Guard.Protect x (.port o)) (e : Sample) (b : Ports.Bank) :
    Guard.Keep x.frame.mem (Guard.mem (sourceAt k e b x (.port o)).next) := by
  simp only [Guard.Protect] at guarded
  have fr : Guard.Keep x.frame.mem (Ports.eval b e.device (Ports.canonical x) o).mem :=
    fun a ha => PortEffects.frame _ _ _ _ _ (guarded.1 a ha)
  apply fr.trans
  simp only [sourceAt, Supervisor.port]
  cases ac : (Ports.eval b e.device (Ports.canonical x) o).action with
  | ret _ | stop => exact Guard.self _
  | enter addr =>
    obtain ⟨hop, rfl⟩ := ReturnIface.enter_spec ac
    exact released _ _ _ (guarded.2 hop)
  | idle =>
    have hs := ok.2.1 (ReturnIface.idle_spec ac)
    unfold TimerWake.normal at hs
    have hb : (TimerWake.base x.frame.sp).toNat = x.frame.sp.toNat / 16 * 16 - 176 := by
      rw [TimerWake.base, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    simp only [idling]
    split
    · intro a ha
      exact TrapFrame.timerFootprint _ x.frame.sp _ _ _ a (high ha _ (by omega) (by omega))
        (fun i hi => high ha TimerWake.tick (by decide) (by decide) i (by omega))
    · exact Guard.self _

theorem trap {k : Kernel.Image} {x : Out} (sp : x.frame.sp = 0x16cf50) (e : Sample) (b : Ports.Bank) :
    Guard.Keep x.frame.mem (Guard.mem (sourceAt k e b x .trapReturn).next) := by
  simp only [sourceAt, sp]
  split
  · exact released _ _ _ (fun _ ha => high ha 0x16cf50 (by decide) (by decide))
  · exact Guard.self _

end FormLang.Machine.GuardPorts
