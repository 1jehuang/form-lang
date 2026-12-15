import FormLang.Architecture.ServicePilotFailureTail

/-! Error diagnostic and cleanup projection from `failed` in native/console.inc.
Assume intact code, strings and control flow, completing port operations and
successful forward wipes and scans on ordinary identity-mapped RAM as in
FinalScan. This does not prove uninterrupted execution from end_service.
Only the register tail is stepped. `j` indexes the next status byte. -/
namespace FormLang.Architecture.ServicePilotTickFailTail
open Backend.X64 (XSt XSteps)
open ServicePilotWitnessElf (pilot pilotView pilot_size)
open ServicePilotLoadedRun (load pilot_segments layout installed)
open ServicePilotLoadedText (window)
open ServicePilotLiveDecode (bytes)
open ServicePilotFinalScan (Output Inside before scan)
open ServicePilotFailureTail (report failureBytes)
open ServicePilotWirePoll (Status console)
open ServicePilotWipe (exitOps)

def code := pilot.extract 0x1629 0x1630

/-- XOR EBX,EBX selects the failure arm. JMP rel32 reaches pilot_wipe. -/
theorem linked : code = ⟨#[0x31,0xdb,0xe9,0xd0,0xc9,1,0]⟩ ∧
    0x100630 + Sys.KBootPages.le code 3 4 = 0x11d000 := by
  have eq : code = ⟨#[0x31,0xdb,0xe9,0xd0,0xc9,1,0]⟩ := by
    unfold code
    rw [pilotView.extract]
    decide +kernel
  exact ⟨eq, by rw [eq]; decide +kernel⟩

private theorem byte (ram : BootByteWalk.Bytes) (j : Nat) (hj : j < 7) :
    load pilot ram (0x100629+j) = pilot[0x1629+j]?.getD 0 := by
  simp only [load, pilot_segments, layout, List.foldl_cons, List.foldl_nil, installed]
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_left (by omega), ite_eq_left (by omega),
    show 0x1000 + (0x100629+j-0x100000) = 0x1629+j by omega]

theorem image (ram : BootByteWalk.Bytes) :
    window (load pilot ram) 0x100629 0x100630 = code.data.toList := by
  apply List.ext_getElem
  · simp only [window, List.length_ofFn, Array.length_toList]
    change 0x100630 - 0x100629 = (pilot.extract 0x1629 0x1630).size
    rw [ByteArray.size_extract, pilot_size]; decide
  · intro j hj h
    simp only [window, List.length_ofFn] at hj
    simp only [window, List.getElem_ofFn, Array.getElem_toList]
    have bound : j < (pilot.extract 0x1629 0x1630).size := h
    rw [byte ram j hj, getElem?_pos pilot _ (ByteArray.getElem_extract_aux bound)]
    exact (ByteArray.getElem_extract bound).symm

-- Fixed selectors choose the failure arm only. They are not observations
-- of the path that reached `failed`.
private def arm (d : XSt → XSt) (x : XSt) (ready : Nat → Bool) :=
  ServicePilotFinalScan.runWith d x 1 4 0 ready

def runWith (diagnostics : XSt → XSt) (x : XSt) (s : Status) (j : Nat) : Output :=
  arm diagnostics x (console s j)

def run := runWith id

structure Failed (x : XSt) (s : Status) (j : Nat) (o : Output) : Prop where
  status : o.status = 17
  bounded : o.reads ≤ 15000000
  diagnostic : (report x s j).emitted <+: failureBytes
  reads : (report x s j).reads = o.reads
  no_receipt : ∀ n, (report x s j).emitted ≠ ServicePilotReceiptHeader.message true n
  early : scan (bytes (before x false))
  final : scan (bytes o.out)
  cleared : ∀ a, Inside a → bytes o.out a = 0
  outside : ∀ a, ¬Inside a → bytes o.out a = bytes x a
  registers : ∀ q, q < 16 → o.out.r q =
    if q = 0 then 17 else if q = 4 then 0x11b020 else 0
  steps : XSteps exitOps 0 (o.last.set 3 o.status) 16 o.out 16

private theorem project {x : XSt} {s : Status} {j : Nat} {o : Output}
    (h : ServicePilotFailureTail.Tail x s j o) : Failed x s j o := by
  have early := ServicePilotFinalScan.first_ok x false
  rw [Bool.false_or] at early
  exact ⟨h.status, h.bounded, h.diagnostic, h.reads, h.no_receipt, early,
    h.terminal.finalScan, h.terminal.cleared, h.terminal.outside, h.registers, h.terminal.steps⟩

theorem failWith (diagnostics : XSt → XSt)
    (frame : ∀ y a, ¬Inside a → bytes (diagnostics y) a = bytes y a)
    (x : XSt) (s : Status) (j : Nat) : Failed x s j (runWith diagnostics x s j) :=
  project (ServicePilotFailureTail.of_post
    (ServicePilotFinalScan.terminalWith diagnostics frame x 1 4 0 (console s j)))

theorem fail (x : XSt) (s : Status) (j : Nat) : Failed x s j (run x s j) :=
  failWith id (fun _ _ _ => rfl) x s j

#print axioms linked
#print axioms image
#print axioms failWith
#print axioms fail

end FormLang.Architecture.ServicePilotTickFailTail
