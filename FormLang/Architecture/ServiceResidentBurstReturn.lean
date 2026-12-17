import FormLang.Architecture.ServiceResidentBurstPrivate
import FormLang.Architecture.ServiceResidentBurstCode
import FormLang.Architecture.ServiceResidentBurstFetch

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
open ServicePilotInvokeSafety (Private)
open Preemption (Device)
open ServicePilotGuestDecode (decodeInt leave)
open ServicePilotLoadedText (decodeAt ingress window)

variable {ram : Bytes} {q : Request} {u v : St} {c next z o out w : XSt} {dev : Device} {n : Nat}

theorem returned (task : Visit ram dev q c out n u z next o v w) (m : Bytes) :
    decodeAt (bytes (put m w)) 0x2001a1 = some (.ret,1) ∧
    Guest.RetAccess.destination (put m w) = some 0x200005 ∧
    decodeInt (ingress (bytes (leave (put m w)))) (Guest.RetAccess.destination (put m w)) =
      some (129,0x200007) ∧ ServiceResidentCalls.Fetch resident ram (leave (put m w)) := by
  obtain ⟨ret,target,int,_⟩ := task.ret
  have last := task.last.1.1
  have ready : Ready ServicePilotWitnessElf.pilot .a w.m := last.timer.ready
  have pr : Private w false (w.r RSP) 8 := last.access.2 (op := .ret) (len := 1) ret rfl
  have dest : Guest.RetAccess.destination (put m w) = Guest.RetAccess.destination w := by
    unfold Guest.RetAccess.destination
    rw [show (put m w).r RSP = w.r RSP from rfl, show (put m w).m = machine m w.m from rfl, translate m ready]
    cases eq : X86.xlate w.m (w.r RSP) false with
    | mk addr rest =>
      cases addr with
      | none => rfl
      | some p => simp only [mapped, inside m _ (confined pr p (by rw [eq]))]
  have text : ingress (bytes (put m (leave w))) = ingress (bytes (leave w)) := by
    unfold ingress window
    apply congrArg List.ofFn
    funext j
    apply internal
    unfold reserved
    omega
  rw [decode m w (by decide), dest]
  refine ⟨ret,target,?_,live_text m (x := leave w) task.endpoint.ready task.interrupt⟩
  change decodeInt (ingress (bytes (put m (leave w)))) _ = _
  rw [text]
  exact int

#print axioms returned

end FormLang.Architecture.ServiceResidentWitnessElf.Burst
