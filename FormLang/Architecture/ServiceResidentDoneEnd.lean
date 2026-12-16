import FormLang.Architecture.ServiceResidentDoneReturned
import FormLang.Architecture.ServiceResidentDoneLink
import FormLang.Architecture.ServiceResidentDoneChunks
import FormLang.Architecture.ServiceResidentDoneScrub
import FormLang.Architecture.ServiceResidentDoneExact
import FormLang.Architecture.ServiceResidentDonePrior
import FormLang.Architecture.ServiceResidentDoneEarliest

namespace FormLang.Architecture.ServiceResidentWitnessElf.Done
open Backend.X64 Sys.KResident
open ServicePilotWirePoll (Status)
open Enroll (S Core machine point)

open ServiceResidentWipe
open ServicePilotLiveDecode (bytes)

/-- Actual mixed enrollment supplies the code and data of the first two
transmit fields. No memory-equality premise at the later cut. -/
structure Entry (ram : BootByteWalk.Bytes) (x : XSt) (h : Header) (s : S) : Prop
    extends Mask.Entry ram x h s where
  source : ∀ {st d f n v}, Mask.Path st d f n s v → Mask.Selected d s v →
    Text v.base.m.mem ∧ Content v.base.m.mem 0 ∧ Mask.Text v.base.m.mem ∧ Prologue.Saved x v.base

theorem entry {ram cpu plan x ie st d q s rs h} (boot : Startup.Run ram cpu plan x)
    (r : Enroll.Fabric.execute x ie st d q = some (.header s,rs))
    (a : Enroll.Installed ram x h s) : Entry ram x h s :=
  ⟨Mask.entry boot r a,fun p good => input boot r a p good⟩

def last (s : S) (ok : Bool) := Scrub.final resident (machine s).r ok

/-- One return, then one mapped cleanup. Keep the terminal CPU and
memory image, not just the nominal status or the fact that OUT occurred. -/
structure End (x : XSt) (st d : Status) (f : Mask.Supply) (s : S) (n : Nat) (t : S)
    (ok : Bool) : Prop where
  clock : Clock st d f s n t
  pc : t.pc = 0x1003da
  result : t.ax = if ok then 1 else 0
  regs : ServiceResident.Callee x (machine t)
  map : ServiceResidentBus.Certified (machine t) 0x1003da ok (Scrub.cost ok)
  terminal : ∀ ie, runAt x ie st d f (n + Scrub.cost ok) (hand ie s) = some (.scrub t (last t ok))
  out : (last t ok).out = some (0xf4,Scrub.codeFor ok)
  wiped : Scrub.ram (bytes (machine t)) (last t ok).stores = wipe resident (bytes (machine t))
  zero : Cleared (Scrub.ram (bytes (machine t)) (last t ok).stores)
  flags : (last t ok).zf = true ∧ (last t ok).df = false ∧ (last t ok).ie = false
  registers : ∀ q, q < 16 → (last t ok).r q =
    if q = 0 then Scrub.codeFor ok else if q = 4 then 0x11b020 else 0

variable {ram x h} {s t : S} {n : Nat} {st d : Status} {f : Mask.Supply} {ok : Bool}

theorem Entry.close (a : Entry ram x h s) (p : Flow st d f n s t)
    (pc : t.pc = 0x1003da) (ax : t.ax = if ok then 1 else 0)
    (callee : ServiceResident.Callee x (machine t)) : End x st d f s n t ok := by
  have m := certified (ok := ok) a.installed p.effect.1 ax
  have c := m.steps false
  obtain ⟨_,out,z,df,ie,words⟩ := c.output
  exact ⟨p.clock (.inl pc),pc,ax,callee,m,fun _ => link (active_run p.run) (cleaned pc m).1,
    out,c.cleared.1,c.cleared.2,⟨z,df,ie⟩,words⟩

#print axioms entry
#print axioms Entry.close

end FormLang.Architecture.ServiceResidentWitnessElf.Done
