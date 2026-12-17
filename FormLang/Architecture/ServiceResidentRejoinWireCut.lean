import FormLang.Architecture.ServiceResidentRejoinArmed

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
open ServiceResidentWipe
open Scrub.Low (byte)

/-- In the fixed 64-bit resident projection, `v.base` freezes the pre-wipe input
while `Fence.response b v` gives actual RAM, including partial erasure. -/
theorem Link.wire_at (l : Link (f := f) (i := i) (rep := rep) pulses answers nonce x item ref job h y)
    (r : Reset rep q h y t) (a : Answer.Publication (resumed rep t) item pub)
    {origin st d steps last} {io : Repeat.Channels}
    (ex : Refusal.Exchange origin pub st d io.reads io.rx io.sent steps last)
    (saved : Refusal.Anchor origin x) {ie irq b}
    (path : Resume.wire origin ie st d irq k (Resume.stop io (updated rep t pub)) = some b) :
    k ≤ steps ∧ (Refusal.Terminal b ↔ k = steps) ∧
    (∃ v, Refusal.Cut origin pub ie st d io.reads io.rx io.sent k (steps-k) b v ∧
      Controller.Sanitized ram item rep.pending v.base ∧ Admission.Holds rep.after v.base ∧
      Probes ram pulses answers (Fence.response b v) ∧
      ∃ m, m ≤ 35 ∧ v.sent = io.sent ++ (item.bytes nonce).take m) ∧
    Refusal.run origin ie st d irq (steps-k) b = some last := by
  obtain ⟨le, term, ⟨view, cut⟩, rest⟩ := ex.cut (l.armed r a saved) path
  obtain ⟨clean, accounts⟩ := l.ready r a
  have keep (addr : Nat) (h : addr ≤ 0x113000 ∨ 0x11b800 ≤ addr) :
      view.base.m.mem addr = pub.m.mem addr := cut.memory addr (by unfold Echo.Scratch; omega)
  refine ⟨le, term, ⟨view, cut, ⟨?_, clean.fresh.transport (fun b hb => keep b (by omega)),
    clean.pending.transport (fun b lo _ => keep b (by omega)), ?_⟩,
    accounts.transport (fun b lo _ => keep b (.inr lo)),
    (l.answer_frame r a a.path.run).2.also (Fence.wire_at cut), ?_⟩, rest⟩
  · intro b lo hi
    rw [← clean.stage b lo hi, Scrub.Low.byte, Scrub.Low.byte, keep _ (by unfold cell; omega)]
  · intro j hj
    rw [← clean.slot j hj, Scrub.Low.byte, Scrub.Low.byte, keep _ (by unfold cell Admission.start; omega)]
  · rw [← (l.wire r a).1]
    exact cut.output

#print axioms Link.wire_at

end FormLang.Architecture.ServiceResidentWitnessElf.Rejoin
