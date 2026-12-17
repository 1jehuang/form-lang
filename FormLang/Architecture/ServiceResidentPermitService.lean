import FormLang.Architecture.ServiceResidentRenew

namespace FormLang.Architecture.ServiceResidentWitnessElf.Permit
open Backend.X64
open ServicePilotWirePoll (Status)
open Enroll (S Core machine point)
open Packet (Code)
open Sys.KResident (putLE Entry)
open ServiceResidentStage
/-- Closed under both outcomes of the staging branches, including the copy back edge. -/
private inductive Site : Nat → Prop where
  | test : Site 0x11e6cb
  | skip : Site 0x11e6ce
  | init : Site 0x11e6d0
  | read : Site 0x11e6d2
  | write : Site 0x11e6d7
  | inc : Site 0x11e6df
  | cmp : Site 0x11e6e3
  | back : Site 0x11e6e6
  | base : Site 0x11e6e8
  | arg : Site 0x11e6ee
  | len : Site 0x11e6f2
  | gas : Site 0x11e6f5
  | shr : Site 0x11e6f8
  | save9 : Site 0x11e6fc
  | ptr : Site 0x11e701
  | save8 : Site 0x11e704
  | save10 : Site 0x11e709
  | call : Site 0x11e70e
  | entry : Site 0x10040f

private theorem stageStep {p op fall} (x : XSt) (atSite : Site p)
    (f : fetch p = some (op,fall)) : Site (op.rip x fall) ∧
    (op.exec x fall).r 15 = x.r 15 := by
  have stop : fetch 0x10040f = none := rfl
  cases atSite <;>
    simp only [sites.test, sites.skip, sites.init, sites.read, sites.write, sites.inc,
      sites.cmp, sites.back, sites.base, sites.arg, sites.len, sites.gas, sites.shr,
      sites.save9, sites.ptr, sites.save8, sites.save10, sites.call, stop] at f <;>
    cases f <;> refine ⟨?_,rfl⟩ <;> simp only [Op.rip] <;> first | constructor | split <;> constructor

private theorem stageRegs {p x dest y n} (path : ServiceResidentStage.Trace p x dest y n) (s : Site p) :
    y.r 15 = x.r 15 := by
  induction path with
  | done => exact rfl
  | @step p x op fall pc dest y n f jump _ ih =>
    obtain ⟨next,a⟩ := stageStep x s f
    exact (ih (jump ▸ next)).trans a

private theorem fillRegs (x : XSt) (ps : List Nat) :
    (ServicePilotResetHits.fills x ps).r 15 = x.r 15 := by
  induction ps generalizing x with
  | nil => rfl
  | cons p ps ih =>
    unfold ServicePilotResetHits.fills at *
    rw [List.foldl_cons,ih]
    rfl

/-- The fixed resident projection preserves R15 across every service outcome. -/
theorem service {ram w d a r b j} (s : Issue.Service ram w d a r b j) : b.r 15 = w.r 15 := by
  cases s with
  | reject | cancel => rfl
  | @invoke q c u z out n y hand e result =>
    have saved : out.r 15 = c.r 15 := e.result.regs 0 (by decide)
    have prime : (ServiceResidentReset.prime out).r 15 = out.r 15 := fillRegs out _
    exact (result.post.regs 15 (by decide)).trans
      (prime.trans (saved.trans (stageRegs hand.path .test)))

#print axioms service
end FormLang.Architecture.ServiceResidentWitnessElf.Permit
