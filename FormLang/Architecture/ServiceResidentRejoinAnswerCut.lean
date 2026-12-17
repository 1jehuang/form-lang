import FormLang.Architecture.ServiceResidentRejoinIsolated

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

theorem Link.answer_at (l : Link (f := f) (i := i) (rep := rep) pulses answers nonce x item ref job h y)
    (r : Reset rep q h y t) (a : Answer.Publication (resumed rep t) item pub)
    (io : Repeat.Channels) (k : Nat) (le : k ≤ Resume.writing item) :
    ∃ p, Resume.Quiet k (.answer io (Answer.entry item.response (resumed rep t))) p ∧
      Resume.OnAnswer ram nonce item (updated rep t pub) io k p := by
  obtain ⟨s, left, right⟩ := a.path.cut le
  obtain ⟨clean, fresh, bank, word, other, sanitized⟩ := l.isolated r a k s left.run
  refine ⟨.answer io s, fun _ _ _ _ _ => Resume.answer left.run, s, rfl, left.run, ?_,
    clean, fresh, bank, word, other, sanitized, fun _ _ _ _ _ => Resume.answer right.run⟩
  intro lt
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.sub_pos_of_lt lt))
  unfold Resume.writing at hn
  rw [hn] at right
  exact right.1

#print axioms Link.answer_at

end FormLang.Architecture.ServiceResidentWitnessElf.Rejoin
