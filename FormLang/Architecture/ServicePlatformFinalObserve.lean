import FormLang.Architecture.ServicePlatformFinalConsole

namespace FormLang.Architecture.ServicePlatformFinalObserve
open Backend.X64 Backend.X64ShippedAccept Backend.X64StagedRun Backend.X64StagedPolicy
open ServicePortLog

/-- Resume the modeled DONE poll at the cursor consumed by the two actual logs. -/
def observe (lsr : Nat → Nat) (B : Nat) (r s : BootSerialReturn.S) (pc : Nat)
    (block msg : Receipt.Bytes) : Option (Receipt.Bytes × Nat × Nat) := do
  guard (pc = 0x101044)
  guard (block = Receipt.finishBytes)
  let (suffix,j) ← ServiceFinish.send lsr B (r.reads + s.reads) (msg.take 16)
  let low ← block[6]?
  return (writes r.log ++ writes s.log ++ suffix, 2*low.toNat+1, j)

variable {B : Nat} {lsr : Nat → Nat} {j : Nat} {r s : BootSerialReturn.S}
    {pc : Nat} {block msg : Receipt.Bytes}

theorem bad_pc (h : pc ≠ 0x101044) : observe lsr B r s pc block msg = none := by
  simp [observe,guard,h]

theorem bad_code (h : block ≠ Receipt.finishBytes) : observe lsr B r s pc block msg = none := by
  by_cases eq : pc = 0x101044 <;> simp [observe,guard,eq,h]

theorem observed (p : ServiceRun.Pair staged B lsr) (c : ServicePlatformConsole.Console p j)
    (a : writes r.log = writes p.a.t.log) (ra : r.reads = p.a.t.reads)
    (b : writes s.log = writes p.d.t.log) (rb : s.reads = p.d.t.reads)
    (next : pc = 0x101044) (code : block = Receipt.finishBytes)
    (done : msg = Receipt.banner true ++ [0] ++ Receipt.banner false ++ [0]) :
    observe lsr B r s pc block msg = some (wire,33,j) := by
  have cert := (ServiceCertificate.gate (ServicePolicy.admission_iff.mp
    (ServiceCapstone.accepted admission).1).1).2
  have term := (ServiceRun.terminal admission p).2.1
  change BootCallSite.nextPC BootCallSite.service p.d.z = 0x101044 at term
  have h := c.observed
  simp only [ServiceFinish.observe,guard,term,↓reduceIte,Receipt.decoded cert,
    Option.bind_eq_bind,Option.bind_some,ServiceFinish.status_eq cert] at h
  simp only [observe,next,code,done,guard,↓reduceIte,Option.bind_eq_bind,a,b,ra,rb]
  exact h

#print axioms observed
#print axioms bad_pc
#print axioms bad_code

end FormLang.Architecture.ServicePlatformFinalObserve
