import FormLang.Architecture.ServiceResidentRejoinFront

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
variable {pub : XSt}

theorem Link.reset_at (l : Link (f := f) (i := i) (rep := rep) pulses answers nonce x item ref job h y)
    (r : Reset rep q h y t) (pub : XSt) (io : Repeat.Channels) (k : Nat) (le : k ≤ 4126) :
    ∃ p, Resume.Quiet k (Resume.returned io rep.target.cpu y) p ∧
      Resume.OnReset (updated rep t pub) y t io k p := by
  have live := l.live r
  obtain ⟨s, left, _⟩ := live.path.cut le
  have reached := left.drive
  obtain ⟨_, frame, access, halt, tail⟩ := live.path.observe (.inl rfl) reached
  refine ⟨Resume.finish io rep.target.cpu.m.mem s, ?_, s, rfl, reached, frame, access, halt,
    fun _ hi => live.word reached hi, live.cleared reached, tail, ?_⟩
  · intro origin ie u w irq
    exact Resume.drive_reset (io := io) (old := rep.target.cpu.m.mem) reached
  · intro origin ie u w irq
    exact Resume.drive_reset (io := io) (old := rep.target.cpu.m.mem) tail

theorem Link.reset_frame (l : Link (f := f) (i := i) (rep := rep) pulses answers nonce x item ref job h y)
    (r : Reset rep q h y t) {s : Gate.S}
    (cut : Reclaim.drive k ⟨0x11e713, ServiceResidentReset.prime y⟩ = some s) :
    Outside y s.cpu ∧ Probes ram pulses answers (bytes s.cpu) := by
  have frame := ((l.live r).path.observe (.inl rfl) cut).2.1
  have ext : Outside y s.cpu := by
    intro p off
    unfold reserved at off
    have lo := r.post.stack.lo
    have hi := r.post.stack.hi
    refine (frame p (by unfold ServiceResidentReset.Written; omega)).trans (l.fills.off p ?_)
    intro table
    cases table <;> simp only [ServicePilotDenied.TableByte, Sys.KBootPages.root] <;> omega
  exact ⟨ext, l.exit.probes.also ext.byte⟩

#print axioms Link.reset_at
#print axioms Link.reset_frame

end FormLang.Architecture.ServiceResidentWitnessElf.Rejoin
