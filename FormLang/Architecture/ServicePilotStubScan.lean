import FormLang.Architecture.ServicePilotIDT

/-! Byte scan of the pilot interrupt entry stubs `timer_gate` 0x100223,
`yield_gate` 0x100229 and `exit_gate` 0x100232, i.e. the 22 bytes
0x100223..0x100239 (file offset 0x1223) that `ServicePilotEnterDepth` lists as
not scanned. `BootGate.decode` only extracts a (vector, next) pair; here every
byte is decoded as an x86-64 instruction (PUSH imm8 `6A ib`, PUSH imm32
`68 id`, JMP rel8 `EB cb`; Intel SDM 325462 Vol. 2B) and executed on a
byte-addressed stack machine that records every store.

* `check`: the pinned bytes (read from the linked pilot ELF, `nm`:
  timer_gate/yield_gate/exit_gate/interrupt at 0x100223/229/232/239). Implied
  by `ServicePilotIDT.check` (`check_of_idt`).
* `listing`: the linear sweep decodes the 22 bytes into exactly 8 instructions
  with no gap or trailing byte.
* `run_gate`: from each gate entry, with any RSP ≥ 16, the stub reaches the
  shared CLD at 0x100239 after exactly its pushes, RSP decreases by 16, and the
  only stores are the 8-byte stores `[RSP-8] := 0`, `[RSP-16] := vector`.
  No load, no RIP-relative or absolute memory operand, no RET, no other exit.
* `slots_agree`: these stores are exactly `BootGate.push (vector g) (push 0 ·)`
  on the slot memory, so the abstraction used by `BootGate.enter` and
  `ServicePilotIDT.invoke` is faithful to the bytes.
* `delivered`: after `Sys.X86Trap.deliver` with the pilot TSS top
  `8*rsp0 = 0x10d000` (premise of `ServicePilotIDT.normalized`), the stores hit
  only 0x10cfd0 and 0x10cfc8, the two slots directly below the five-slot
  hardware frame, hence miss `pilot_sp` 0x117010 and every byte of the
  enter_guest stack [0x117020, 0x11b020) holding the saved return addresses
  (`miss_saved`).

Premises not discharged here: control reaches a stub only through IDT delivery
from CPL3 without IST and with RSP0 = 0x10d000 (as in ServicePilotIDT); no
fault, NMI or SMI during the stub; the instruction semantics above (PUSH imm
sign-extends nonnegative immediates < 2^7 resp. 2^31 to the same value). -/
namespace FormLang.Architecture.ServicePilotStubScan
open BootGate
open Sys.KBootPages (le)

def stubBytes : ByteArray := ⟨#[
  0x6a,0x00,0x6a,0x20,0xeb,0x10,
  0x6a,0x00,0x68,0x80,0x00,0x00,0x00,0xeb,0x07,
  0x6a,0x00,0x68,0x81,0x00,0x00,0x00]⟩

/-- The 22 stub bytes followed by the shared CLD (0xfc) at 0x100239. -/
def code : ByteArray := stubBytes.push 0xfc

def check (b : ByteArray) := b.extract 0x1223 0x123a == code

theorem check_of_idt {b : ByteArray} (ok : ServicePilotIDT.check b) : check b := by
  simp only [ServicePilotIDT.check,Bool.and_eq_true,beq_iff_eq] at ok
  simp only [check,beq_iff_eq,ok.2]
  decide +kernel

inductive Ins where
  | push (v : Nat)
  | jmp (d : Nat)
  deriving DecidableEq, Repr

/-- Decoder for the opcodes accepted in the stubs, returning the instruction
and its length. Any other byte (including CLD) is not a stub instruction. -/
def decodeAt (c : ByteArray) (off : Nat) : Option (Ins × Nat) :=
  match c[off]? with
  | some 0x6a => do
      let v ← c[off+1]?
      guard (v.toNat < 128)
      pure (.push v.toNat,2)
  | some 0x68 => do
      guard (off+5 ≤ c.size)
      let v := le c (off+1) 4
      guard (v < 2^31)
      pure (.push v,5)
  | some 0xeb => do
      let d ← c[off+1]?
      guard (d.toNat < 128)
      pure (.jmp d.toNat,2)
  | _ => none

/-- Linear sweep of the first `n` bytes. Fails on any undecodable byte or an
instruction crossing the end. -/
def sweep (c : ByteArray) (n : Nat) : Nat → Nat → Option (List (Nat × Ins × Nat))
  | 0, _ => none
  | fuel+1, off =>
    if off = n then some [] else do
      let (i,len) ← decodeAt c off
      guard (off+len ≤ n)
      let rest ← sweep c n fuel (off+len)
      pure ((off,i,len) :: rest)

/-- Every one of the 22 stub bytes belongs to exactly one decoded instruction. -/
theorem listing : sweep code 22 23 0 = some
    [(0,.push 0,2),(2,.push 32,2),(4,.jmp 16,2),
     (6,.push 0,2),(8,.push 128,5),(13,.jmp 7,2),
     (15,.push 0,2),(17,.push 129,5)] := by decide +kernel

/-- Byte-addressed machine. `stores` lists every 8-byte store (address, value). -/
structure M where
  pc : Nat
  rsp : Nat
  stores : List (Nat × Nat)
  deriving DecidableEq

def stop := 0x100239

def step (c : ByteArray) (m : M) : Option M := do
  guard (base ≤ m.pc && m.pc < stop)
  let (i,len) ← decodeAt c (m.pc - base)
  match i with
  | .push v => pure ⟨m.pc+len, m.rsp-8, m.stores ++ [(m.rsp-8,v)]⟩
  | .jmp d => pure ⟨m.pc+len+d, m.rsp, m.stores⟩

def run (c : ByteArray) : Nat → M → Option M
  | 0, m => if m.pc = stop then some m else none
  | k+1, m => if m.pc = stop then some m else (step c m).bind (run c k)

private theorem d0 : decodeAt code (0x100223-base) = some (.push 0,2) := by decide +kernel
private theorem d2 : decodeAt code (0x100225-base) = some (.push 32,2) := by decide +kernel
private theorem d4 : decodeAt code (0x100227-base) = some (.jmp 16,2) := by decide +kernel
private theorem d6 : decodeAt code (0x100229-base) = some (.push 0,2) := by decide +kernel
private theorem d8 : decodeAt code (0x10022b-base) = some (.push 128,5) := by decide +kernel
private theorem d13 : decodeAt code (0x100230-base) = some (.jmp 7,2) := by decide +kernel
private theorem d15 : decodeAt code (0x100232-base) = some (.push 0,2) := by decide +kernel
private theorem d17 : decodeAt code (0x100234-base) = some (.push 129,5) := by decide +kernel

private theorem step_push {pc rsp v len : Nat} {st : List (Nat × Nat)}
    (lo : base ≤ pc) (hi : pc < stop) (d : decodeAt code (pc-base) = some (.push v,len)) :
    step code ⟨pc,rsp,st⟩ = some ⟨pc+len,rsp-8,st++[(rsp-8,v)]⟩ := by
  simp [step,lo,hi,d]; rfl

private theorem step_jmp {pc rsp n len : Nat} {st : List (Nat × Nat)}
    (lo : base ≤ pc) (hi : pc < stop) (d : decodeAt code (pc-base) = some (.jmp n,len)) :
    step code ⟨pc,rsp,st⟩ = some ⟨pc+len+n,rsp,st⟩ := by
  simp [step,lo,hi,d]; rfl

private theorem run_succ {k : Nat} {m m' : M} (h : m.pc ≠ stop) (s : step code m = some m') :
    run code (k+1) m = run code k m' := by
  simp [run,h,s]

theorem run_gate (g : Gate) (rsp : Nat) :
    run code 3 ⟨base+offset g, rsp, []⟩ =
      some ⟨stop, rsp-8-8, [(rsp-8,0),(rsp-8-8,vector g)]⟩ := by
  cases g
  · show run code 3 ⟨0x100223,rsp,[]⟩ = _
    rw [run_succ (by simp [stop]) (step_push (pc := 0x100223) (by decide) (by decide) d0)]; simp only [Nat.reduceAdd]
    rw [run_succ (by simp [stop]) (step_push (pc := 0x100225) (by decide) (by decide) d2)]; simp only [Nat.reduceAdd]
    rw [run_succ (by simp [stop]) (step_jmp (pc := 0x100227) (by decide) (by decide) d4)]; simp [run, stop, vector]
  · show run code 3 ⟨0x100229,rsp,[]⟩ = _
    rw [run_succ (by simp [stop]) (step_push (pc := 0x100229) (by decide) (by decide) d6)]; simp only [Nat.reduceAdd]
    rw [run_succ (by simp [stop]) (step_push (pc := 0x10022b) (v := 128) (len := 5) (by decide) (by decide) d8)]; simp only [Nat.reduceAdd]
    rw [run_succ (by simp [stop]) (step_jmp (pc := 0x100230) (by decide) (by decide) d13)]; simp [run, stop, vector]
  · show run code 3 ⟨0x100232,rsp,[]⟩ = _
    rw [run_succ (by simp [stop]) (step_push (pc := 0x100232) (by decide) (by decide) d15)]; simp only [Nat.reduceAdd]
    rw [run_succ (by simp [stop]) (step_push (pc := 0x100234) (v := 129) (len := 5) (by decide) (by decide) d17)]; simp [run, stop, vector]

theorem run_gate_check {b : ByteArray} (ok : check b) (g : Gate) (rsp : Nat) :
    run (b.extract 0x1223 0x123a) 3 ⟨base+offset g, rsp, []⟩ =
      some ⟨stop, rsp-8-8, [(rsp-8,0),(rsp-8-8,vector g)]⟩ := by
  simp only [check,beq_iff_eq] at ok; rw [ok]; exact run_gate g rsp

/-- Apply recorded 8-byte stores to slot memory. -/
def commit (mem : Nat → Nat) : List (Nat × Nat) → Nat → Nat
  | [] => mem
  | (a,v) :: r => commit (Sys.X86Trap.upd mem (a/8) v) r

theorem slots_agree (g : Gate) (u : Sys.X86Trap.St) (h : 2 ≤ u.rsp) :
    run code 3 ⟨base+offset g, 8*u.rsp, []⟩ = some ⟨stop, 8*(push (vector g) (push 0 u)).rsp,
      [(8*(u.rsp-1),0),(8*(u.rsp-1-1),vector g)]⟩ ∧
    commit u.mem [(8*(u.rsp-1),0),(8*(u.rsp-1-1),vector g)] =
      (push (vector g) (push 0 u)).mem := by
  obtain ⟨k,hk⟩ : ∃ k, u.rsp = k+2 := ⟨u.rsp-2,by omega⟩
  refine ⟨?_,?_⟩
  · rw [run_gate]; simp only [push,hk]
    rw [show 8*(k+2)-8-8 = 8*(k+2-1-1) by omega, show 8*(k+2)-8 = 8*(k+2-1) by omega]
  · simp only [commit,push,hk,Nat.mul_div_cancel_left _ (by decide : 0 < 8)]

/-- Pilot delivery: TSS top 0x10d000, five hardware slots, then the two
stub stores. -/
theorem delivered (g : Gate) (gf : Nat → Nat) (u : Sys.X86Trap.St)
    (top : 8*u.rsp0 = 0x10d000) :
    run code 3 ⟨base+offset g, 8*(Sys.X86Trap.deliver (base+offset g) gf u).rsp, []⟩ =
      some ⟨stop, 0x10cfc8, [(0x10cfd0,0),(0x10cfc8,vector g)]⟩ := by
  rw [run_gate]; simp only [Sys.X86Trap.deliver]
  rw [show 8*(u.rsp0-5)-8-8 = 0x10cfc8 by omega, show 8*(u.rsp0-5)-8 = 0x10cfd0 by omega]

/-- Neither stub store overlaps `pilot_sp` [0x117010,0x117018) or the
enter_guest stack [0x117020,0x11b020), nor the hardware frame
[0x10cfd8,0x10d000); both lie in [0x10cfc8,0x10cfd8). -/
theorem miss_saved (g : Gate) :
    ∀ p ∈ [((0x10cfd0:Nat),(0:Nat)),(0x10cfc8,vector g)], ∀ k < 8,
      0x10cfc8 ≤ p.1+k ∧ p.1+k < 0x10cfd8 ∧ p.1+k ∉ [0x117010:0x117018] ∧
      p.1+k ∉ [0x117020:0x11b020] := by
  intro p hp k hk
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl <;> simp [Membership.mem] <;> omega

end FormLang.Architecture.ServicePilotStubScan
