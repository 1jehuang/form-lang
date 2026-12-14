import FormLang.Architecture.ServicePilotCommitBytes

/-! Stack discipline for the swept commit-path bytes of `ServicePilotCommitBytes`.

`ServicePilotCommitBytes` trusts that every RET on the commit path returns to
its pushing CALL. This file checks, over the same linear-sweep instruction
boundaries (`endServiceLens`, `controllerLens`) and with interrupts excluded by
`commit_clean` (IF=0, so nothing else pushes onto this stack), a stack-depth
abstract interpretation:

* `eff` decodes the RSP effect of every instruction: PUSH/POP r (+8, -8),
  `FF /6` push m, `SUB/ADD RSP, imm8/imm32`, and `MOV RSP, m` (`Eff.reset`).
  Every other opcode is either in a closed table of instructions that do not
  write RSP (checked on the ModRM/REX register fields) or is reported as
  undecoded (`eff = none`); the check fails on any reachable undecoded
  instruction. CALL has net effect 0 (callee balanced, checked for in-sweep
  callees here, trusted for external ones);
* depths are bytes pushed since function entry (`some d`), or `none` when
  unknown (end_service is entered by JMP from the common handler with an
  unknown frame);
* `stackOk` requires: every reachable instruction is decoded, every fallthrough
  and in-sweep branch target agrees on its depth, and every RET runs at known
  depth 0, i.e. pops the return address that the entry CALL pushed.

Decoded results (`controller_stack`, `endService_stack`):
* .controller entries offer 0x11d0a0, 0x11d130, service 0x11d1a0, 0x11d540,
  0x11d780 and serial_cases 0x11da80 (all CALL targets in the sweep plus the
  two C-called entries) are balanced along every branch: all 13 RETs run at
  depth 0, including those of `service` (SUB/ADD RSP 0x48) and `serial_cases`
  (SUB/ADD RSP 0x28) on the commit path;
* end_service: the one instruction whose stack effect is not decodable from the
  bytes is `MOV RSP, [0x117010]` at 0x100585 (`undecodedSite`). It loads the
  stack saved by `enter_guest`. Assuming (`savedDepth`) that the saved RSP is
  `enter_guest`'s frame after its 6 callee-saved pushes, i.e. depth 48, the
  following `SUB/ADD RSP,8`, 6 POPs and RET are balanced, so that RET pops the
  return address of `CALL enter_guest` at 0x11d345 (into 0x11d34a).

Gaps (trusted): instruction lengths from objdump (as in the base file);
`savedDepth = 48` (enter_guest 0x10040f is outside the checked bytes, as is
the store to 0x117010); external callees enter_guest and form_reset are
assumed balanced; return-address slots are not overwritten by stores through
other pointers (no memory model); NMI/SMI excluded. -/
namespace FormLang.Architecture.ServicePilotRetCheck
open ServicePilotCommitBytes

inductive Eff | delta (d : Int) | reset
  deriving DecidableEq, Repr

/-- Last REX prefix byte (0 if none). -/
def rex (ins : List UInt8) : UInt8 :=
  ((ins.takeWhile isPrefix).filter (fun x => 0x40 ≤ x && x ≤ 0x4f)).getLastD 0

def modOf (m : UInt8) : Nat := m.toNat / 64
def regOf (m : UInt8) : Nat := m.toNat / 8 % 8
def rmOf (m : UInt8) : Nat := m.toNat % 8

/-- ModRM r/m is register RSP (or SPL/AH): conservatively a possible RSP write. -/
def rmRsp (ins : List UInt8) (m : UInt8) : Bool := modOf m == 3 && rmOf m == 4 && rex ins &&& 1 == 0
/-- ModRM reg is RSP. -/
def regRsp (ins : List UInt8) (m : UInt8) : Bool := regOf m == 4 && rex ins &&& 4 == 0

/-- Opcodes writing their ModRM r/m operand. -/
def rmWrite : List UInt8 :=
  [0x00,0x01,0x08,0x09,0x10,0x11,0x18,0x19,0x20,0x21,0x28,0x29,0x30,0x31,
   0x80,0x81,0x83,0x88,0x89,0xc0,0xc1,0xc6,0xc7,0xd1,0xd3,0xf6,0xf7]
/-- Opcodes writing their ModRM reg operand. -/
def regWrite : List UInt8 := [0x02,0x03,0x0a,0x0b,0x12,0x13,0x1a,0x1b,0x22,0x23,0x2a,0x2b,
  0x32,0x33,0x8a,0x8b,0x8d,0x69,0x6b]
/-- ModRM opcodes that write no register operand. -/
def cmpOnly : List UInt8 := [0x38,0x39,0x3a,0x3b,0x84,0x85]
/-- Opcodes without ModRM that never write RSP (B0..BF checked separately). -/
def plain : List UInt8 := [0x04,0x05,0x0c,0x0d,0x24,0x25,0x2c,0x2d,0x34,0x35,0x3c,0x3d,
  0x90,0x98,0x99,0xa4,0xa5,0xa8,0xa9,0xaa,0xab,0xac,0xad,0xae,0xaf,
  0xc3,0xe8,0xe9,0xeb,0xec,0xed,0xee,0xef,0xf4]

/-- Decoded RSP effect (bytes pushed), `none` = undecoded. -/
def eff (ins : List UInt8) : Option Eff :=
  match body ins with
  | [] => none
  | op :: r =>
    let m := r.headD 0
    if 0x50 ≤ op && op ≤ 0x57 then some (.delta 8)
    else if 0x58 ≤ op && op ≤ 0x5f then some (.delta (-8))
    else if (op == 0x83 || op == 0x81) && m == 0xec && rex ins &&& 1 == 0 then
      some (.delta (if op == 0x83 then sext8 (r.drop 1 |>.headD 0) else rel32 (r.drop 1)))
    else if (op == 0x83 || op == 0x81) && m == 0xc4 && rex ins &&& 1 == 0 then
      some (.delta (-(if op == 0x83 then sext8 (r.drop 1 |>.headD 0) else rel32 (r.drop 1))))
    else if op == 0x8b && regRsp ins m && modOf m != 3 then some .reset
    else if 0x70 ≤ op && op ≤ 0x7f then some (.delta 0)
    else if 0xb0 ≤ op && op ≤ 0xbf then
      if op % 8 == 4 && rex ins &&& 1 == 0 then none else some (.delta 0)
    else if plain.contains op then some (.delta 0)
    else if cmpOnly.contains op then some (.delta 0)
    else if rmWrite.contains op then if rmRsp ins m then none else some (.delta 0)
    else if regWrite.contains op then if regRsp ins m then none else some (.delta 0)
    else if op == 0xff then
      if regOf m == 6 then some (.delta 8)
      else if regOf m ≤ 1 && !rmRsp ins m then some (.delta 0) else none
    else if op == 0x0f then
      match r with
      | x :: m :: _ =>
        if x == 0x1f || (0x80 ≤ x && x ≤ 0x8f) then some (.delta 0)
        else if x == 0xb6 || x == 0xb7 || x == 0xbe || x == 0xbf || x == 0xaf then
          if regRsp ins m then none else some (.delta 0)
        else if 0x90 ≤ x && x ≤ 0x9f then if rmRsp ins m then none else some (.delta 0)
        else none
      | _ => none
    else none

/-- Stack depth assumed after `MOV RSP, [saved]`: enter_guest's 6 pushes. -/
def savedDepth : Int := 48

def apply : Eff → Option Int → Option Int
  | .delta k, d => d.map (· + k)
  | .reset, _ => some savedDepth

def fallsThrough (ins : List UInt8) : Bool :=
  let op := opcode ins; !(op == 0xc3 || op == 0xe9 || op == 0xeb)

/-- Instructions with sweep-relative offsets. -/
abbrev Sweep := List (Nat × List UInt8)

/-- Successor instruction indices within the sweep: fallthrough and in-range
branch target (CALL targets are not successors: net effect 0). -/
def succs (s : Sweep) (n : Nat) (k : Nat) (i : Nat) (ins : List UInt8) : List Nat :=
  let st := s.map (·.1)
  (if fallsThrough ins then [k+1] else []) ++
    (if opcode ins == 0xe8 then [] else
      match target i ins with
      | some t => if 0 ≤ t && t < n then [st.idxOf t.toNat] else []
      | none => [])

/-- Depth table, `none` = not reached from the entries. -/
abbrev Depths := List (Option (Option Int))

def unrle : List (Nat × Option (Option Int)) → Depths
  | [] => []
  | (c, v) :: r => List.replicate c v ++ unrle r

/-- The stack-discipline check (see module doc) for a depth certificate `dep`:
entries carry their given depth, every reached instruction is decoded, all
successors agree on the out-depth, and every reached RET is at depth 0. -/
def stackOk (s : Sweep) (n : Nat) (entries : List (Nat × Option Int)) (dep : Depths) : Bool :=
  let st := s.map (·.1)
  dep.length == s.length &&
  entries.all (fun (o, d) => st.contains o && dep.getD (st.idxOf o) none == some d) &&
  (s.zipIdx).all fun ((i, ins), k) =>
    match dep.getD k none with
    | none => true
    | some d =>
      match eff ins with
      | none => false
      | some e =>
        (opcode ins != 0xc3 || d == some 0) &&
          (succs s n k i ins).all fun j => j < s.length && dep.getD j none == some (apply e d)

def ctrl : Sweep := split controllerBytes.data.toList 0 controllerLens
def endSv : Sweep := split endServiceBytes.data.toList 0 endServiceLens

/-- .controller entries: offer, 0x11d130, service, 0x11d540, 0x11d780, serial_cases. -/
def ctrlEntries : List (Nat × Option Int) :=
  [(0x0, some 0), (0x90, some 0), (0x100, some 0), (0x4a0, some 0), (0x6e0, some 0), (0x9e0, some 0)]

/-- Depth certificate for .controller (generated by forward propagation). -/
def ctrlDepths : Depths := unrle [(28, some (some 0)), (1, none), (2, some (some 0)), (1, none), (3, some (some 0)), (2, none), (8, some (some 0)), (1, none), (16, some (some 0)), (1, none), (19, some (some 0)), (98, some (some 72)), (2, none), (12, some (some 72)), (1, some (some 0)), (1, none), (2, some (some 0)), (1, none), (8, some (some 0)), (1, none), (7, some (some 0)), (24, some (some 72)), (1, some (some 0)), (37, some (some 72)), (2, none), (1, some (some 0)), (31, some (some 88)), (1, some (some 0)), (1, none), (15, some (some 88)), (2, none), (43, some (some 88)), (2, none), (29, some (some 88)), (1, none), (6, some (some 88)), (1, none), (1, some (some 0)), (14, some (some 8)), (1, some (some 0)), (1, none), (149, some (some 8)), (3, none), (1, some (some 0)), (51, some (some 40)), (1, none), (34, some (some 40)), (1, some (some 0)), (1, none), (3, some (some 40)), (1, none), (3, some (some 40)), (1, none), (3, some (some 40)), (1, none), (82, some (some 40)), (1, none), (3, some (some 40)), (1, none), (3, some (some 40)), (1, none), (3, some (some 40)), (1, none), (10, some (some 40)), (1, none), (3, some (some 40))]

/-- Depth certificate for end_service (entered with unknown depth). -/
def endDepths : Depths := unrle [(18, some none), (1, some (some 48)), (5, some (some 56)), (15, some (some 48)), (1, some (some 40)), (1, some (some 32)), (1, some (some 24)), (1, some (some 16)), (1, some (some 8)), (1, some (some 0))]

/-- Every reachable controller instruction has a decoded stack effect, depths
agree across all branches, and each RET runs at depth 0. -/
theorem controller_stack : stackOk ctrl controllerBytes.size ctrlEntries ctrlDepths := by decide +kernel

/-- Same for end_service, modulo `savedDepth` at the stack switch. -/
theorem endService_stack : stackOk endSv endServiceBytes.size [(0, none)] endDepths := by decide +kernel

/-- The undecodable instruction: `MOV RSP, [0x117010]` at 0x100585. -/
theorem undecodedSite :
    endSv.filter (fun p => eff p.2 == some .reset) = [(0x68, [0x48,0x8b,0x24,0x25,0x10,0x70,0x11,0x00])] ∧
      ctrl.all (fun p => eff p.2 != some .reset) := by decide +kernel

/-- Instructions not reached from the entries are only NOP padding
(`90`, `0F 1F`), and every RET site is reached. -/
theorem controller_unreached_nops :
    (ctrl.zipIdx).all (fun ((_, ins), k) => (ctrlDepths.getD k none).isSome ||
      (opcode ins == 0x90 || (opcode ins == 0x0f && ((body ins).drop 1).headD 0 == 0x1f))) := by
  decide +kernel

/-- end_service's single RET is reached at known depth 0. -/
theorem endService_ret_reached :
    (endSv.zipIdx).all (fun ((_, ins), k) => opcode ins != 0xc3 || endDepths.getD k none == some (some 0)) := by
  decide +kernel

/-- Generic consequence: in a sweep passing `stackOk`, every reached RET runs
at known depth 0. -/
theorem ret_zero {s : Sweep} {n entries dep} (h : stackOk s n entries dep) {i ins k}
    (hk : ((i, ins), k) ∈ s.zipIdx) (hr : opcode ins = 0xc3) {d} (hd : dep.getD k none = some d) :
    d = some 0 := by
  simp only [stackOk, Bool.and_eq_true, List.all_eq_true] at h
  have := h.2 _ hk
  simp only [hd] at this
  split at this
  · simp at this
  · simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq, hr, not_true_eq_false,
      false_or, beq_iff_eq] at this
    exact this.1

end FormLang.Architecture.ServicePilotRetCheck
