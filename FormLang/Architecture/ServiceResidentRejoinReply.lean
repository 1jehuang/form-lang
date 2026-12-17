import FormLang.Architecture.ServiceResidentRejoinLink

namespace FormLang.Architecture.ServiceResidentWitnessElf.Rejoin
open Backend.X64
open Sys.KService (Bank Request)
open Sys.KResident (Entry)
open Sys.X86Trap (St)
open BootByteWalk (Bytes)
open ServicePilotLiveDecode (bytes)
open ServiceResidentDma (reserved)
open ServicePilotRestoreRaw (raw)
open Preemption (Device)
open Fence (Outside Probes)
open Interrupt (Mark Visit)
open Burst (put)
variable {ram m : Bytes} {q : Request} {u v : St}
  {c next z o out x y w t : XSt} {dev : Device} {n k pc i j p : Nat}
  {item : Entry} {rep : Resume.Report} {h : Mark}
variable {f : Controller.Inputs} {nonce : Nat} {ref : XSt}
  {pulses : List ServiceResidentBus.Pulse} {answers : List Hardware.ServiceDma.Reply}
  {job : Visit ram (f i) q rep.target.cpu out n u z next o v w}

theorem Link.pair (l : Link (f := f) (i := i) (rep := rep) pulses answers nonce x item ref job h y)
    (r : Reset rep q h y t) : Answer.pair (resumed rep t) item.response ∧
    Answer.entry item.response (resumed rep t) = ⟨0x11ea01, resumed rep t⟩ := by
  have a := l.exit.agrees
  have d := l.jump.complete.pair
  have zero := r.pair.1.trans (a.1.trans d.1.symm)
  have two := r.pair.2.trans (a.2.trans d.2.symm)
  have eight : t.r 8 = ref.r 8 := r.extra.trans l.jump.complete.extra.symm
  have reply := l.work.publish.initial.reply
  rw [l.jump.restored, l.jump.response] at reply
  rw [l.jump.response]
  unfold Guest.Low.Wrapper.response at reply ⊢
  split at reply <;> rename_i guard <;> simp only [guard, ite_true, ite_false]
  · exact ⟨⟨zero.trans reply.1, two.trans reply.2⟩, rfl⟩
  · exact ⟨⟨zero.trans reply.1, two.trans reply.2.1, eight.trans reply.2.2⟩, rfl⟩

#print axioms Link.pair

end FormLang.Architecture.ServiceResidentWitnessElf.Rejoin
