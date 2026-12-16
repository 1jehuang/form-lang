import FormLang.Architecture.ServiceResidentReuseBoundary
import FormLang.Architecture.ServiceResidentReuseRun
import FormLang.Architecture.ServiceResidentReuseTotal
import FormLang.Architecture.ServiceResidentReuseMissing
import FormLang.Architecture.ServiceResidentReuseSeparate
import FormLang.Architecture.ServiceResidentReuseWindows
import FormLang.Architecture.ServiceResidentReusePulses

namespace FormLang.Architecture.ServiceResident.Grant.Restart.Reuse
open Backend.X64 (XSt)
open ServiceResidentWitnessElf
open Sys.KResident Sys.KResident.Review
open Sys.KResident.Rate (Snapshot Record)
open ServiceResidentBus (Pulse ticks events)
open Hardware.ServiceDma (Reply)
open ServiceResidentDma (Event)
open ServicePilotLiveDecode (bytes)

open BootByteWalk renaming Bytes → Ram

/-- A plan can change the caller, the interrupt flags and the placement
of external requests. It cannot change which approved entries are charged. -/
structure Complete (p : Nat) (env : Nat → Plan) (i : Nat) (a : Snapshot) (ram : Ram)
    (ps : List Part) (z : Snapshot) (m : Ram) (rs : List Reply) (es : List Entry) : Prop where
  path : Path p env i a ram ps z m rs es
  outside : Outer.Trace ram (history env i ps) m rs
  empty : count ps = 0 → m = ram ∧ rs = [] ∧ es = []
  wipe : 0 < count ps → ServiceResidentWipe.Cleared m
  epoch : a.account.epoch + es.length + (abandoned p a ps).length = z.account.epoch
  fuel : (es.map Entry.charge).sum +
    ((abandoned p a ps).map fun j => Sys.KServiceRecovery.price j.q).sum +
      z.account.fuel = a.account.fuel

/-- Characterize the endpoint for a fixed forecast without assuming even
one successful boot, a clean initial image, or a stable principal slot. -/
theorem complete_iff (p : Nat) (a : Snapshot) (ps : List Part) (z : Snapshot)
    (es : List Entry) (env : Nat → Plan) (i : Nat) (ram : Ram) :
    (∃ m rs, Complete p env i a ram ps z m rs es) ↔
      replay p a ps = some z ∧ ledger ps = some es := by
  constructor
  · rintro ⟨_,_,r⟩
    exact ⟨r.path.replay_eq,r.path.ledger_eq⟩
  · rintro ⟨ok,log⟩
    obtain ⟨m,rs,fs,r⟩ := play ok env i ram
    have eq := Option.some.inj (r.ledger_eq.symm.trans log)
    subst es
    exact ⟨m,rs,r,r.devices,r.clearing.1,r.clearing.2,r.total.1,r.total.2⟩

#print axioms Complete
#print axioms complete_iff

end FormLang.Architecture.ServiceResident.Grant.Restart.Reuse
