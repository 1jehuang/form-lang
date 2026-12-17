import FormLang.Architecture.ServiceResidentTransmitPorts

namespace FormLang.Architecture.ServiceResidentWitnessElf.Transmit
open Backend.X64
open Dispatch.Low (touch)
open Packet (Code)
open Scrub.Low (byte)
open Sys.KResident (Entry)
open ServicePilotWirePoll (Status)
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
    (op.exec x fall).r 3 = x.r 3 ∧ (op.exec x fall).r 12 = x.r 12 := by
  have stop : fetch 0x10040f = none := rfl
  cases atSite <;>
    simp only [sites.test, sites.skip, sites.init, sites.read, sites.write, sites.inc,
      sites.cmp, sites.back, sites.base, sites.arg, sites.len, sites.gas, sites.shr,
      sites.save9, sites.ptr, sites.save8, sites.save10, sites.call, stop] at f <;>
    cases f <;> refine ⟨?_,rfl,rfl⟩ <;> simp only [Op.rip] <;> first | constructor | split <;> constructor

private theorem stageRegs {p x dest y n} (path : ServiceResidentStage.Trace p x dest y n) (s : Site p) :
    y.r 3 = x.r 3 ∧ y.r 12 = x.r 12 := by
  induction path with
  | done => exact ⟨rfl,rfl⟩
  | @step p x op fall pc dest y n f jump _ ih =>
    obtain ⟨next,a,b⟩ := stageStep x s f
    obtain ⟨c,d⟩ := ih (jump ▸ next)
    exact ⟨c.trans a,d.trans b⟩

private theorem fillRegs (x : XSt) (ps : List Nat) :
    (ServicePilotResetHits.fills x ps).r = x.r := by
  induction ps generalizing x with
  | nil => rfl
  | cons p ps ih =>
    unfold ServicePilotResetHits.fills at *
    rw [List.foldl_cons,ih]
    rfl

/-- Staging, guest return and reset preserve both UART operands. -/
theorem service {ram w d a r b j} (p : Ports w) (s : Issue.Service ram w d a r b j) : Ports b := by
  cases s with
  | reject | cancel => exact p
  | @invoke q c u z out n y hand e result =>
    obtain ⟨status,data⟩ := stageRegs hand.path .test
    have saved3 : out.r 3 = c.r 3 := e.result.regs 4 (by decide)
    have saved12 : out.r 12 = c.r 12 := e.result.regs 3 (by decide)
    have prime : (ServiceResidentReset.prime out).r = out.r := fillRegs out _
    change Ports y
    unfold Ports
    rw [result.post.regs 3 (by decide), result.post.regs 12 (by decide), prime,
      saved3, saved12, status, data]
    exact p

theorem settled {ram f nonce n s t fs x e y w b j} (p : Ports x)
    (d : Issue.Settled ram f nonce n s t fs x e y w b j) : Ports b :=
  service (issue p d.issue) d.service

#print axioms service
#print axioms settled
end FormLang.Architecture.ServiceResidentWitnessElf.Transmit
