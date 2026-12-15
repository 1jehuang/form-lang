import FormLang.Architecture.ServicePlatformPortMatch
import FormLang.Architecture.ServicePlatformPortBits

/-! The exact information visible in the paired terminal port projection.
DMA traffic, private memory and hardware execution time are not port events. -/
namespace FormLang.Architecture.ServicePlatformPortObserver
open ServicePlatformOnline (meter sound)
open ServicePlatformBootRun (World)
open ServicePlatformPortMatch (admitted agrees valid move)
open BootSerialReturn (S Event)
open ServicePortLog (writes)

/-- The software-visible port history at debug OUT and the host's actual
release decision. Refusal provides no completed history to this observer. -/
structure Observation where
  log : List Event
  reads : Nat
  status : Nat
  released : Option (Option UInt8 × Option UInt8)
  left : Nat

def view (w : World) (u : S) (left : Nat) : Observation :=
  let status := 2*u.x.r 0+1
  let image := (ServicePlatformTemplateRun.patch w).file
  ⟨u.log,u.reads,status,ServiceCertificate.released image status (writes u.log),left⟩

def observe (w : World) (fuel : Nat) : Option Observation :=
  (meter w fuel).map fun x => view w x.1.1 x.2

variable {w z : World} {fuel left : Nat} {u : S} {rs : List Hardware.ServiceDma.Reply}

/-- The port trace records every consumed readiness bit. It does not include
the other status bits or a sample taken after the final UART byte. -/
theorem trace {cap v qs rest} (a : meter w fuel = some ((u,rs),left))
    (b : meter z cap = some ((v,qs),rest)) : u.log = v.log ↔ agrees w z u.reads := by
  constructor
  · intro eq
    obtain ⟨_,pa,la,_⟩ := ServicePlatformPortTrace.order a
    obtain ⟨_,pb,lb,_⟩ := ServicePlatformPortTrace.order b
    rw [la,lb] at eq
    rw [← List.append_cancel_right eq] at pb
    exact (ServicePlatformPortOrder.recover pa pb).2
  · exact fun bits => (ServicePlatformPortTrace.same a b bits).2

/-- No successful run in the second world is assumed. Even with excess fuel,
only the actual reads of the first run need to agree. -/
theorem exact (a : meter w fuel = some ((u,rs),left)) :
    observe z fuel = some (view w u left) ↔ admitted z ∧ agrees w z u.reads := by
  constructor
  · intro eq
    obtain ⟨⟨⟨v,qs⟩,rest⟩,b,h⟩ := Option.map_eq_some_iff.mp eq
    exact ⟨valid b, (trace a b).mp (congrArg Observation.log h.symm)⟩
  · rintro ⟨yes,bits⟩
    obtain ⟨v,qs,b,rd,log⟩ := move a yes bits
    have ca := (sound a).1
    have cb := (sound b).1
    rw [observe,b,Option.map_some]
    change some (view z v left) = _
    unfold view
    dsimp only
    rw [ca.released,cb.released,ca.complete.status,cb.complete.status,log,rd]

private theorem transfer {o : Observation} (ok : observe w fuel = some o)
    (input : admitted w → admitted z) (bits : agrees w z ((fuel-28529)/3)) :
    observe z fuel = some o := by
  obtain ⟨⟨⟨u,rs⟩,left⟩,a,rfl⟩ := Option.map_eq_some_iff.mp ok
  have cap := (sound a).1.complete.fits
  exact (exact a).mpr ⟨input (valid a), fun i lt => bits i (Nat.lt_of_lt_of_le lt cap)⟩

/-- Equal observations include mutual refusal. Static checks need only have
the same joint truth value. In particular, a permanently busy stream is allowed. -/
theorem independent (input : admitted w ↔ admitted z)
    (bits : agrees w z ((fuel-28529)/3)) : observe w fuel = observe z fuel := by
  apply Option.ext
  intro o
  exact ⟨fun ok => transfer ok input.mp bits,
    fun ok => transfer ok input.mpr (fun i hi => (bits i hi).symm)⟩

#print axioms trace
#print axioms exact
#print axioms independent
end FormLang.Architecture.ServicePlatformPortObserver
