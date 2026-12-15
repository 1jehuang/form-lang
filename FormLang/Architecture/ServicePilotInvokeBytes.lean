import FormLang.Architecture.ServicePilotCode
import FormLang.Architecture.ServicePilotWitnessElf
import FormLang.Backend.X64GuestFetch
import FormLang.Backend.X64ResetBytes

/-! `form_invoke` in the pilot is the same `Invoke.program` as in the paired
image, 0x20 bytes earlier in both the file and virtual address space. The
pilot's own check supplies its bytes. Only program properties (instruction
lengths, branch closure and successor PCs) are transported from `Guest.Fetch`.

The address convention is file offset 0x19000 at VA 0x200000. This is not a
proof of loading, live fetch, data translation, or hardware execution. The
sequential model stops *at* RET, not after a transfer to its external target. -/
namespace FormLang.Architecture.ServicePilotInvokeBytes
open Backend.X64 Backend.X64ShippedPaired
open Guest
open Guest.Low.Wrapper (exitPC)
open ServicePilotWitnessElf (pilot pilotView)

set_option maxRecDepth 4096

/-- Compare the decoded lists directly. Reducing ByteArray equality on a
large extract would repeat the tree lookup at every byte. -/
private theorem block_at (off : Nat) (bs : List UInt8) (pos : bs.length ≠ 0)
    (ok : (Backend.X64ShippedAccept.sliceG pilotView.tree.get? off bs.length == bs) = true) :
    PairedImage.matchesBlock pilot (off, .ok ⟨bs.toArray⟩) := by
  simp only [PairedImage.matchesBlock, ByteArray.size, List.size_toArray, pilotView.extract,
    Nat.add_sub_cancel_left, beq_iff_eq.mp ok, beq_self_eq_true, Bool.and_true]
  exact bne_iff_ne.mpr pos

theorem pilot_check : ServicePilotCode.check pilot = true := by
  simp only [ServicePilotCode.check, ServicePilotCode.locations, List.all_cons, List.all_nil,
    Bool.and_eq_true, Bool.and_true]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [pilotView.extract]; decide +kernel
  · exact block_at 0x1670 Dispatch.expected (by decide) (by decide +kernel)
  · rw [PairedProcedures.expected, Scrub.reset_encodeAll]
    exact block_at 0x16c0 Scrub.resetBytes (by decide) (by decide +kernel)
  · exact block_at 0x19030 Invoke.expected (by decide) (by decide +kernel)

theorem emit_invoke : PairedProcedures.emit .invoke = encodeAll Invoke.program := by
  rw [PairedProcedures.exact_bytes, encodeAll, Invoke.encoded]
  rfl

theorem linked {b} (ok : ServicePilotCode.check b) :
    b.extract 0x19030 0x191a2 = ⟨Invoke.expected.toArray⟩ := by
  obtain ⟨bytes, e, _, h⟩ := (ServicePilotCode.user ok).2
  rw [PairedProcedures.exact_bytes] at e
  change Except.ok (ByteArray.mk Invoke.expected.toArray) = Except.ok bytes at e
  have same : ByteArray.mk Invoke.expected.toArray = bytes := Except.ok.inj e
  rw [← same] at h
  rw [show (ByteArray.mk Invoke.expected.toArray).size = 370 by decide +kernel] at h
  exact h

theorem encoded {b} (ok : ServicePilotCode.check b) :
    encodeAll Invoke.program = .ok (b.extract 0x19030 0x191a2) := by
  rw [← emit_invoke, PairedProcedures.exact_bytes, linked ok]
  rfl

theorem decoded {b} (ok : ServicePilotCode.check b) :
    Invoke.Decodes Invoke.program (b.extract 0x19030 0x191a2).data.toList := by
  rw [linked ok]
  change Invoke.Decodes Invoke.program Invoke.expected.toArray.toList
  rw [List.toList_toArray]
  exact Invoke.decoded

def rip (p : Int) : Nat := 0x200030 + bpos Invoke.program p.toNat

/-- Every fetch, not just those on one execution path, decodes with the
   encoder's length and (for branches) signed byte displacement. -/
theorem instruction {b p i} (ok : ServicePilotCode.check b) (f : fetchX Invoke.program p = some i) :
    dec (((b.extract 0x19030 0x191a2).data.toList.map UInt8.toNat).drop (rip p - 0x200030)) =
      some (withRel (relAt Invoke.program p.toNat i) i, blen i) := by
  unfold fetchX at f
  split at f
  case isFalse => cases f
  obtain ⟨lt, eq⟩ := List.getElem?_eq_some_iff.mp f
  rw [rip, Nat.add_sub_cancel_left, (decoded ok).2 _ lt |>.1, eq]

theorem bounds {p i} (f : fetchX Invoke.program p = some i) :
    0x200030 ≤ rip p ∧ 0 < blen i ∧ rip p + blen i ≤ 0x2001a2 := by
  have ref := Fetch.instruction shipped_paired .a f
  have hi := ref.bounds.2
  unfold Fetch.rip at hi
  exact ⟨Nat.le_add_right .., ref.size.1, by unfold rip; omega⟩

/-- Includes untaken conditional branches and the backwards loop edge. -/
theorem branch {p i o} (f : fetchX Invoke.program p = some i) (br : i = .jz o ∨ i = .jmp o) :
    (rip p : Int) + blen i + relAt Invoke.program p.toNat i = rip (p+o) ∧
    ∃ j, fetchX Invoke.program (p+o) = some j := by
  obtain ⟨eq, j, target⟩ := Fetch.branch shipped_paired (Fetch.instruction shipped_paired .a f) br
  unfold Fetch.rip at eq
  exact ⟨by unfold rip; omega, j, target.fetch⟩

private theorem relocate (pc : Int) (x : XSt) (i : XInstr) :
    Fetch.byteNext (pc - 32) x i = (Fetch.byteNext pc x i).map (· - 32) := by
  cases i <;> simp [Fetch.byteNext]
  · split <;> omega
  · omega

/-- The decoded instruction advances the byte PC to the same instruction
   as `next`, and the successor is strictly inside the program. -/
theorem successor {p i x q} (f : fetchX Invoke.program p = some i) (a : next i p x = some q) :
    Fetch.byteNext ((rip p : Int) + blen i) x (withRel (relAt Invoke.program p.toNat i) i) =
      some (rip q : Int) ∧ ∃ j, fetchX Invoke.program q = some j := by
  obtain ⟨eq, j, target⟩ := Fetch.successor shipped_paired (Fetch.instruction shipped_paired .a f) a
  refine ⟨?_, j, target.fetch⟩
  rw [show (rip p : Int) + blen i = (Fetch.rip p : Int) + blen i - 32 by
    unfold rip Fetch.rip; omega, relocate, eq, Option.map_some]
  congr 1
  unfold rip Fetch.rip
  omega

/-- Actual absolute instruction addresses in the pilot file window. The
relocated byte PC and the CPU state both come from the decoded operation. -/
def decodeAt (b : ByteArray) (pc : Nat) :=
  dec (((b.extract 0x19030 0x191a2).data.toList.map UInt8.toNat).drop (pc - 0x200030))

inductive Trace (b : ByteArray) : Nat → XSt → Nat → XSt → Nat → Prop where
  | done {p x} : Trace b p x p x 0
  | step {p x i k} {q : Nat} {r z n} : 0x200030 ≤ p → 0 < k → p + k ≤ 0x2001a2 →
      decodeAt b p = some (i,k) → Fetch.byteNext ((p : Int) + k) x i = some (q : Int) →
      Trace b q (exec1 i x) r z n → Trace b p x r z (n+1)

private theorem relative (i : XInstr) (x : XSt) (d : Int) :
    exec1 (withRel d i) x = exec1 i x := by cases i <;> rfl

/-- This includes the actual conditional fall-throughs and taken back edges,
not just agreement with a static linear disassembly. -/
theorem trace {b p x q y n} (ok : ServicePilotCode.check b)
    (run : XSteps Invoke.program p x q y n) : Trace b (rip p) x (rip q) y n := by
  induction run with
  | refl => exact .done
  | @step pc s i pc' _ _ _ f a _ ih =>
    obtain ⟨lo,pos,hi⟩ := bounds f
    refine .step lo pos hi (instruction ok f) (successor f a).1 ?_
    rw [relative]; exact ih

open Sys.KBootPages

/-- Each byte of every operation in this window has a checked RX identity
walk under the requested tenant, including the terminal RET. -/
theorem rx {b p i} (pages : Sys.KBootPages.accept b) (t : Tenant)
    (f : fetchX Invoke.program p = some i) (j : Nat) (hj : j < blen i) (k : Access) (a : Nat) :
    Walk b (jobCR3 b t / 4096) k (rip p+j) a ↔ k ≠ .write ∧ a = rip p+j := by
  obtain ⟨lo,_,hi⟩ := bounds f
  exact RetAccess.text_walk pages t k (by omega) (by omega) a

theorem every_prefix {b x q z n} (ok : ServicePilotCode.check b)
    (path : XSteps Invoke.program 0 x q z n) :
    Trace b 0x200030 x (rip q) z n ∧ ∃ i k, decodeAt b (rip q) = some (i,k) ∧
      0x200030 ≤ rip q ∧ 0 < k ∧ rip q + k ≤ 0x2001a2 := by
  obtain ⟨i,site⟩ := Fetch.every_prefix shipped_paired .a path
  exact ⟨trace ok path, _, _, instruction ok site.fetch, bounds site.fetch⟩

theorem terminal {b} (ok : ServicePilotCode.check b) :
    rip exitPC = 0x2001a1 ∧ decodeAt b (rip exitPC) = some (.ret,1) :=
  ⟨by rfl, instruction ok Low.Wrapper.terminal⟩

#print axioms pilot_check
#print axioms encoded
#print axioms every_prefix
#print axioms terminal
#print axioms rx

end FormLang.Architecture.ServicePilotInvokeBytes
