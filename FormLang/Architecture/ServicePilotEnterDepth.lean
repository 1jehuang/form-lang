import FormLang.Architecture.ServicePilotRetCheck
import FormLang.Architecture.ServicePilotEnter
import FormLang.Architecture.ServicePilotHandler
import FormLang.Backend.X64ResetBytes
import FormLang.Architecture.ServicePilotReset

/-! Discharges `ServicePilotRetCheck.savedDepth` and the balance of the two
external callees of the commit path, with the same stack-depth abstract
interpretation (`ServicePilotRetCheck.eff`, extended by CMOVcc which form_reset
uses).

* `enter_guest` (0x10040f..0x100506, the bytes pinned by `ServicePilotEnter.check`),
  swept along `enterLens` from entry depth 0: its six callee-saved PUSHes run
  at depths 0..40, and the only instruction that may write 0x117010,
  `MOV [0x117010], RSP` at 0x10043c, runs at depth 48 = `savedDepth`
  (`enter_stack`, `enter_store`). It has no RET: all exits are JMPs out of the
  sweep (to `failed` 0x100629 at depth 0, or to the restore at 0x100337 at
  depth 48, which IRETs to the guest).
* `form_reset` (0x1006c0..0x100724, `resetBytes`): balanced, its RET runs at
  depth 0 (`reset_stack`). Its instruction lengths are not from objdump: they
  are the verified encoder's `blen` (`resetLens_verified`).
* No instruction of enter_guest other than the store, nor of end_service,
  `.controller` or form_reset, may write 0x117010 by an absolute operand or a
  RIP-relative operand whose computed address overlaps it (.controller has 22
  RIP-relative accesses, all elsewhere), and the pinned handler, trace and restore bytes do not
  contain any absolute displacement overlapping it (`unique_writer`,
  `handler_restore_free`).
* `saved_depth_discharged`: composition. On the end_service side the
  `MOV RSP,[0x117010]` (the only reset) gets exactly the depth recorded by the
  unique writer, so `endService_stack` holds with that depth in place of the
  assumption, and its RET runs at depth 0 relative to enter_guest's entry,
  i.e. pops the return address of `CALL enter_guest`.

Remaining trusted steps: enter_guest instruction lengths from objdump (as for
end_service/.controller); stores through register pointers (e.g. `REP
MOVSQ/STOSQ`, form_reset's `MOV [R14],R10`) and guest/DMA writes are not shown
to miss 0x117010 or the saved return-address slots (no memory model; guest
side relies on `ServicePilotRestore.protected_region`); handler stubs
0x100223..0x100239 are not scanned (only pinned handler/trace/restore bytes);
handler/trace/restore are scanned as raw bytes for absolute displacements,
not decoded for RIP-relative operands; the restore path and the guest are
assumed to switch back only via the handler (no other path from the IRET to
end_service); NMI/SMI excluded. -/
namespace FormLang.Architecture.ServicePilotEnterDepth
open ServicePilotCommitBytes ServicePilotRetCheck

/-- `eff` extended with CMOVcc (0F 40..4F), a register write checked like the
other ModRM reg writes. Agrees with `eff` whenever `eff` decodes. -/
def effX (ins : List UInt8) : Option Eff :=
  match eff ins with
  | some e => some e
  | none =>
    match body ins with
    | 0x0f :: x :: m :: _ => if 0x40 ≤ x && x ≤ 0x4f && !regRsp ins m then some (.delta 0) else none
    | _ => none

theorem effX_of_eff {ins e} (h : eff ins = some e) : effX ins = some e := by simp [effX, h]

/-- `stackOk` over `effX`, with `apply` taking the reset depth as parameter. -/
def stackOkX (s : Sweep) (n : Nat) (entries : List (Nat × Option Int)) (dep : Depths) : Bool :=
  let st := s.map (·.1)
  dep.length == s.length &&
  entries.all (fun (o, d) => st.contains o && dep.getD (st.idxOf o) none == some d) &&
  (s.zipIdx).all fun ((i, ins), k) =>
    match dep.getD k none with
    | none => true
    | some d =>
      match effX ins with
      | none => false
      | some e =>
        (opcode ins != 0xc3 || d == some 0) &&
          (succs s n k i ins).all fun j => j < s.length && dep.getD j none == some (apply e d)

/-- enter_guest lengths (objdump, trusted like `endServiceLens`). -/
def enterLens : List Nat :=
  [7,6,7,6,3,6,1,1,2,2,2,2,8,3,3,4,5,3,3,5,5,2,3,5,4,8,4,4,11,9,2,11,9,2,11,11,11,11,11,12,12,5,5]

/-- form_reset lengths, checked against the verified encoder below. -/
def resetLens : List Nat :=
  [1,1,2,2,2,2,10,10,10,4,4,3,6,4,3,4,3,3,3,4,3,5,2,2,2,2,1,1,1]

theorem resetLens_verified : Backend.X64.Scrub.reset.map Backend.X64.blen = resetLens := by
  decide +kernel

def enterSw : Sweep := split ServicePilotEnter.bytes.data.toList 0 enterLens
def resetSw : Sweep := split Backend.X64.Scrub.resetBytes 0 resetLens

def enterDepths : Depths := unrle [(7, some (some 0)), (1, some (some 8)), (1, some (some 16)),
  (1, some (some 24)), (1, some (some 32)), (1, some (some 40)), (31, some (some 48))]

def resetDepths : Depths := unrle [(1, some (some 0)), (1, some (some 8)), (1, some (some 16)),
  (1, some (some 24)), (1, some (some 32)), (1, some (some 40)), (17, some (some 48)),
  (1, some (some 40)), (1, some (some 32)), (1, some (some 24)), (1, some (some 16)),
  (1, some (some 8)), (1, some (some 0))]

/-- The enter_guest sweep is exact and its branches land on instruction
starts or the known exits (failed 0x100629, restore 0x100337). -/
theorem enter_sweep : sweepOk ServicePilotEnter.bytes.data.toList enterLens 0x10040f [0x100629,0x100337] := by
  decide +kernel

theorem reset_sweep : sweepOk Backend.X64.Scrub.resetBytes resetLens 0x1006c0 [] := by
  decide +kernel

/-- enter_guest from depth 0: every reached instruction decoded, depths agree,
no RET (vacuously at depth 0), every instruction reached. -/
theorem enter_stack : stackOkX enterSw ServicePilotEnter.bytes.size [(0, some 0)] enterDepths ∧
    enterSw.all (fun p => opcode p.2 != 0xc3) := by decide +kernel

/-- form_reset is balanced: its RET runs at depth 0. -/
theorem reset_stack : stackOkX resetSw 100 [(0, some 0)] resetDepths ∧
    (resetSw.zipIdx).all (fun ((_, ins), k) => opcode ins != 0xc3 || resetDepths.getD k none == some (some 0)) := by
  decide +kernel

/-- Displacement bytes overlapping the qword at 0x117010 (absolute disp32 in
0x117009..0x117017). -/
def nearAt : List UInt8 → Bool
  | a :: b :: c :: d :: r =>
    (0x09 ≤ a && a ≤ 0x17 && b == 0x70 && c == 0x11 && d == 0x00) || nearAt (b :: c :: d :: r)
  | _ => false

/-- ModRM byte of a decoded ModRM-bearing instruction. -/
def modrm (ins : List UInt8) : Option UInt8 :=
  match body ins with
  | 0x0f :: x :: m :: _ =>
    if (0x40 ≤ x && x ≤ 0x4f) || (0x90 ≤ x && x ≤ 0x9f) || x == 0x1f ||
      x == 0xb6 || x == 0xb7 || x == 0xbe || x == 0xbf || x == 0xaf then some m else none
  | op :: m :: _ =>
    if rmWrite.contains op || regWrite.contains op || cmpOnly.contains op || op == 0xff then some m else none
  | _ => none

/-- Memory operand is a source only. -/
def readOnly (ins : List UInt8) : Bool :=
  match body ins with
  | 0x0f :: x :: _ => (0x40 ≤ x && x ≤ 0x4f) || x == 0xb6 || x == 0xb7 || x == 0xbe || x == 0xbf || x == 0xaf
  | op :: _ => regWrite.contains op || cmpOnly.contains op
  | _ => false

/-- RIP-relative displacement bytes (after the ModRM byte). -/
def ripDisp (ins : List UInt8) : List UInt8 :=
  match body ins with
  | 0x0f :: _ :: _ :: d => d
  | _ :: _ :: d => d
  | _ => []

/-- Effective address `a` may overlap the qword at 0x117010 (any access of at
most 8 bytes). -/
def nearAddr (a : Int) : Bool := 0x117008 < a && a < 0x117018

/-- Conservative, for code at VA `base`: may write 0x117010 by an absolute
operand, by a RIP-relative operand whose address is near it, or is undecoded. -/
def mayWrite (base : Nat) (i : Nat) (ins : List UInt8) : Bool :=
  (nearAt ins && !readOnly ins) ||
  (modrm ins).any (fun m => m &&& 0xc7 == 0x05 &&
    nearAddr (base + i + ins.length + rel32 (ripDisp ins))) ||
  effX ins == none

/-- The store: `MOV [0x117010], RSP` at enter_guest + 0x2d (0x10043c), index 12. -/
def storeIns : List UInt8 := [0x48,0x89,0x24,0x25,0x10,0x70,0x11,0x00]

/-- The unique potential writer of 0x117010 in enter_guest is the RSP store,
and it runs at depth 48 = `savedDepth`. -/
theorem enter_store :
    enterSw.zipIdx.filter (fun ((i, ins), _) => mayWrite 0x10040f i ins) = [((0x2d, storeIns), 12)] ∧
    enterDepths.getD 12 none = some (some savedDepth) := by decide +kernel

/-- No other swept code on the commit path may write 0x117010 (end_service's
only mention is the `MOV RSP,[0x117010]` load). -/
theorem unique_writer :
    endSv.all (fun p => !mayWrite 0x10051d p.1 p.2) ∧ ctrl.all (fun p => !mayWrite 0x11d0a0 p.1 p.2) ∧
      resetSw.all (fun p => !mayWrite 0x1006c0 p.1 p.2) := by decide +kernel

/-- Pinned handler, trace and restore bytes contain no absolute displacement
overlapping 0x117010. (About 2 s: kernel evaluation of the loop-built
`ServicePilotHandler.code`, a fixed 206-byte finite check.) -/
theorem handler_restore_free {b : ByteArray} (h : ServicePilotHandler.check b)
    (r : ServicePilotRestore.check b) :
    !nearAt (b.extract 0x1239 0x1307).data.toList && !nearAt (b.extract 0x1506 0x151d).data.toList &&
      !nearAt (b.extract 0x1337 0x135c).data.toList && !nearAt (b.extract 0x135c 0x1383).data.toList := by
  simp only [ServicePilotHandler.check, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨s1, s2⟩ := ServicePilotRestore.sites r
  rw [h.1.1, h.1.2, s1, s2]
  decide +kernel

/-- Linked: the checked image carries exactly these enter_guest and form_reset bytes. -/
theorem linked {b : ByteArray} (e : ServicePilotEnter.check b) (r : ServicePilotReset.check b) :
    b.extract 0x140f 0x1506 = ServicePilotEnter.bytes ∧
      b.extract 0x16c0 0x1724 = ⟨Backend.X64.Scrub.resetBytes.toArray⟩ := by
  simp only [ServicePilotReset.check, Bool.and_eq_true, beq_iff_eq] at r
  exact ⟨beq_iff_eq.mp e, r.2⟩

/-- Composition. The depth `savedDepth` assumed by `endService_stack` at the
single reset is the depth of the single writer of 0x117010 (relative to
enter_guest's entry, where `CALL enter_guest` pushed its return address), so
end_service's RET runs at depth 0 of enter_guest's frame. form_reset, the
only CALL from end_service, is balanced. -/
theorem saved_depth_discharged :
    stackOk endSv endServiceBytes.size [(0, none)] endDepths ∧
    endSv.filter (fun p => eff p.2 == some .reset) = [(0x68, [0x48,0x8b,0x24,0x25,0x10,0x70,0x11,0x00])] ∧
    (enterSw.zipIdx.filter (fun ((i, ins), _) => mayWrite 0x10040f i ins)).map
      (fun (_, k) => enterDepths.getD k none) = [some (some savedDepth)] ∧
    stackOkX enterSw ServicePilotEnter.bytes.size [(0, some 0)] enterDepths ∧
    endSv.all (fun p => !mayWrite 0x10051d p.1 p.2) ∧ ctrl.all (fun p => !mayWrite 0x11d0a0 p.1 p.2) ∧
    resetSw.all (fun p => !mayWrite 0x1006c0 p.1 p.2) ∧
    stackOkX resetSw 100 [(0, some 0)] resetDepths ∧
    (endSv.zipIdx).all (fun ((_, ins), k) => opcode ins != 0xc3 || endDepths.getD k none == some (some 0)) := by
  refine ⟨endService_stack, undecodedSite.1, ?_, enter_stack.1, unique_writer.1, unique_writer.2.1,
    unique_writer.2.2, reset_stack.1, endService_ret_reached⟩
  rw [enter_store.1]; exact congrArg (fun x => [x]) enter_store.2

end FormLang.Architecture.ServicePilotEnterDepth
