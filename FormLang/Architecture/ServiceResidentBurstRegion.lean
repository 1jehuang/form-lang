import FormLang.Architecture.ServiceResidentBurstReport
import FormLang.Architecture.ServiceResidentBurstContinue
import FormLang.Architecture.ServiceResidentBurstLimit
import FormLang.Architecture.ServiceResidentBurstUnique

namespace FormLang.Architecture.ServiceResidentWitnessElf.Burst
open Backend.X64
open BootByteWalk (Bytes word)
open ServicePilotLiveDecode (bytes)
open ServiceResidentDma (reserved)
open BootCacheWalk (Ready)
open Sys.KBootPages (Tenant privateByte)
open X86 (MSt)
open Fence (Outside Alike Probes)
open Interrupt (Mark Line Change Track Cut Visit Observed Sound Located)
open Sys.KService (Request)
open Sys.X86Trap (St)
open ServicePilotInvokeSafety (SafeCall entryState attempt Private)
open ServicePilotTickRound (Pattern)
open ServicePilotTickSwitch (Tick)
open Preemption (Device)
open ServicePilotLoadedText (decodeAt)
variable {ram : Bytes} {s : ServicePilotHistory.Setup} {q : Request} {u v v' : St}
  {c next z o out g x y t w x' : XSt} {dev : Device} {b n m k pc p i j budget : Nat}
  {tick d : Tick} {r : Pattern n}
variable {cl : SafeCall ram s c q next b u z o n} {a h l e : Mark} {ts ls rs : List (Nat × Tick)}
variable {pulses : List ServiceResidentBus.Pulse} {answers : List Hardware.ServiceDma.Reply}
variable {ps qs : List Action} {ds : List Hardware.ServiceDma.Reply}

/-- A projection starting at one live CPU. An alternative containing
only user instructions and checked traffic need not describe the later
timer plan. A prescribed line *is* followed up to the next gate. -/
structure Region (ram : Bytes) (pulses : List ServiceResidentBus.Pulse)
    (answers : List Hardware.ServiceDma.Reply) (a : Mark) (n : Nat) : Prop where
  exactLimit : ∀ ps, run ps a.pc a.cpu = none ↔ n < a.index + ticks ps
  atDepth : ∀ ps, a.index + ticks ps ≤ n →
    ∃ h y ds, Report ram pulses answers a h ps y ds
  along : ∀ {e}, Line a e → ∀ ps, a.index + ticks ps ≤ e.index →
    ∃ h y ds, Report ram pulses answers a h ps y ds ∧ Line h e
  restart : ∀ {ps qs h y ds}, Report ram pulses answers a h (ps ++ qs) y ds →
    ∃ l t first more, Report ram pulses answers a l ps t first ∧ Line l h ∧
      run qs l.pc t = some (h.pc,y,more) ∧ ds = first ++ more

theorem region (pre : Sound cl a) (seen : Probes ram pulses answers (bytes a.cpu)) :
    Region ram pulses answers a n := by
  have result (ps : List Action) (hi : a.index + ticks ps ≤ n) :
      ∃ h y ds, Report ram pulses answers a h ps y ds := by
    obtain ⟨h,path,idx⟩ := (span pre.1 _).mpr hi
    exact ⟨h,report pre seen path ps (by omega)⟩
  refine ⟨blocked pre,result,?_,?_⟩
  · intro e path ps le
    have bounds := (pre.line path).1.remaining.1
    obtain ⟨h,y,ds,r⟩ := result ps (Nat.le_trans le bounds)
    exact ⟨h,y,ds,r,in_line r.path path (r.index.symm ▸ le)⟩
  · intro ps qs h y ds r
    have idx := r.index
    obtain ⟨l,path,atL,post,early,late⟩ := resume pre r.path ps qs (by omega)
    obtain ⟨t,first,left⟩ := report pre seen path ps (by omega)
    have prefixEq := early.symm.trans left.actual
    have endEq := r.actual.symm.trans (compose early late)
    simp only [Option.some.injEq, Prod.mk.injEq] at prefixEq endEq
    obtain ⟨_, rfl, rfl⟩ := prefixEq
    obtain ⟨_, rfl, rfl⟩ := endEq
    exact ⟨l,_,_,_,left,post,late,rfl⟩

#print axioms region

end FormLang.Architecture.ServiceResidentWitnessElf.Burst
