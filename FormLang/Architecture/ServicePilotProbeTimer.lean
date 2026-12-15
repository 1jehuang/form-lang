import FormLang.Architecture.ServicePilotProbeCall
import FormLang.Architecture.ServicePilotProbeResume
import FormLang.Architecture.ServicePilotProbeSpin

/-! Timer self-test, not the normal guest timeout. With expected vector 32
the third tick selects a returning reset, not refusal. Arbitrary finite
numbers of actual short jumps may separate unshadowed deliveries. This is
conditional on those deliveries, not on a bound for PIT or CPU time. -/
namespace FormLang.Architecture.ServicePilotProbeTimer
open Backend.X64
open BootByteWalk (Bytes)
open Sys.X86Trap (St)
open ServicePilotPrefixTimer (view Delivered)
open ServicePilotWitnessElf (pilot)
open ServicePilotLoadedRun (load)
open ServicePilotTickSwitch (Tick)
open ServicePilotProbeSetup (prepare)
open ServicePilotProbeCall (Stage Entered Back enter back)
open ServicePilotProbePoint (Point pc)
open ServicePilotProbeSpin (spin)
open ServicePilotProbeSpin renaming Trace → Loops
open ServicePilotProbeResume (Resumed resume)
open ServicePilotProbeRetire (Retired retire)

structure Plan where
  scratch : St
  first : Tick
  second : Tick
  last : Nat → Bool
  raised : last 0 = true
  flags : Fin 3 → Nat → Nat
  spins : Fin 3 → Nat

def Plan.jumps (p : Plan) := p.spins 0 + p.spins 1 + p.spins 2

abbrev caller (x : XSt) := prepare x 32 0x1003c9
abbrev snap (ram : Bytes) (u : St) (y : XSt) := view (load pilot ram) u y (pc 32)

/-- Keep all three interrupt snapshots attached to their own live machines. -/
structure Path (ram : Bytes) (x : XSt) (p : Plan) (u a b : St) (y w t z out : XSt) : Prop where
  entered : Entered ram (caller x) 32 p.scratch u y
  wait₁ : Loops (pc 32) y (pc 32) y (p.spins 0)
  first : Resumed ram u y 2 (p.flags 0) p.first w a
  two : Point ram (caller x) 32 2 a w
  wait₂ : Loops (pc 32) w (pc 32) w (p.spins 1)
  second : Resumed ram a w 1 (p.flags 1) p.second t b
  one : Point ram (caller x) 32 1 b t
  wait₃ : Loops (pc 32) t (pc 32) t (p.spins 2)
  third : Delivered t (snap ram b t) (p.flags 2) p.last
  retired : Retired t (BootGate.trap .timer (snap ram b t) (p.flags 2)) z
  exhausted : z.m.mem (BootPair.token false + 40) = 0
  returned : Back ram x 32 0x1003c9 z out

private theorem exhausted {y tr z} (r : Retired y tr z) (vector : y.m.mem 0x117000 = 32) :
    z.m.mem (BootPair.token false + 40) = 0 := by
  have eq := (r.keep 0x117000 (by
    intro t; cases t <;> simp [ServicePilotDenied.TableByte, Sys.KBootPages.root])
    (by decide) (by decide) (by decide)).trans vector
  exact (r.allowed.2.2.resolve_left (by omega)).2.2.resolve_left (fun no => no eq)

theorem timer {ram x} (s : Stage ram x) (p : Plan) :
    ∃ u a b y w t z out, Path ram x p u a b y w t z out := by
  obtain ⟨u,y,e⟩ := enter s (.inr (rfl : 32 = 32)) 0x1003c9 p.scratch
  obtain ⟨w,a,d₁,two⟩ := resume e.point (by decide) (by decide) (p.flags 0) p.first
  obtain ⟨t,b,d₂,one⟩ := resume two (by decide) (by decide) (p.flags 1) p.second
  have d₃ := one.irq.deliver (p.flags 2) p.last p.raised
  obtain ⟨z,r⟩ := retire (tr := BootGate.trap .timer (snap ram b t) (p.flags 2))
    one.irq.ready one.irq.root one.irq.peer (.inr rfl) one.vector one.irq.budget one.data one.stack
  obtain ⟨out,h⟩ := back one e.started.saved (.inr rfl) r
  exact ⟨u,a,b,y,w,t,z,out,e,spin e.point _,d₁,two,spin two _,d₂,one,spin one _,d₃,r,
    exhausted r one.vector,h⟩

#print axioms timer
end FormLang.Architecture.ServicePilotProbeTimer
