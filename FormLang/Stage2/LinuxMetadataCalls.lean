import FormLang.Stage2.LinuxMetadataSites
import FormLang.Stage2.LinuxPackDigits

/-! Each reached command starts at the dispatch PC and stops at the RET
byte. `Returned` carries the actual final machine and its inherited TLB
hit. A source-level branch reads its slot, never a presumed syscall
verdict. The caller, kernel, CALL and RET are not instructions of this
trace. In particular `Gap` allows the caller's intervening packing work
without treating two snapshots with different path buffers as identical.
As in LinuxFile, physical mappings of private words are supplied by the
OS. The code image, their meaning and stability are external contracts. -/
namespace FormLang.Stage2.LinuxMetadata
open Backend.X64 LinuxPort
open LinuxFile (Reply Outcome Outside)
open NativeFileProtocol (Identity)

structure Cursor where
  frame : Nat
  x : XSt
  hit : Hit frame false x.m

structure Returned (r : Reply) where
  x : XSt
  hit : Hit r.frame true x.m

def Returned.next {r} (z : Returned r) : Cursor := ⟨r.frame, z.x, z.hit.read⟩

def Returned.value {r} (z : Returned r) : Nat := word r.frame z.x 9987

/-- An explicit source cut for commands 5/6. Those commands may change
private data, caches and registers, but not the syscall argument bank.
We do not infer the truth of a path name from this frame property. -/
structure Gap (r : Reply) where
  resume : Returned r → XSt
  ready : ∀ z, Hit r.frame false (resume z).m
  kept : ∀ z i, 9980 ≤ i → i ≤ 9987 → word r.frame (resume z) i = word r.frame z.x i

def Gap.next {r} (g : Gap r) (z : Returned r) : Cursor := ⟨_, g.resume z, g.ready z⟩

def Ran (x : Cursor) (s : Site) (r : Reply) (z : Returned r) : Prop :=
  Steps 0x180 (prepare x.frame x.x s) 0x2ef z.x [(call (word x.frame x.x) s, r.x)] 16 ∧
    fetch 0x2ef = some (.ret, 1)

/-- All sites use the checked bytes and the actual register order, even
when their trailing arguments still contain values from an earlier site. -/
theorem enter (x : Cursor) (s : Site) :
    ∃ u, Steps 0x180 (prepare x.frame x.x s) 0x2e9 u [] 14 ∧
      fetch 0x2e9 = some (.syscall, 2) ∧ args u = call (word x.frame x.x) s ∧
      u.r 3 = addr 9980 ∧ ∀ a, Outside x.frame a → u.m.mem a = x.x.m.mem a := by
  obtain ⟨cmd, _, req⟩ := prepare_exact x.frame x.x s
  obtain ⟨u, steps, sys, regs, ptr, mem, _⟩ := handoff cmd x.hit
  refine ⟨u, steps, sys, regs.trans req, ptr, fun a other => ?_⟩
  rw [mem, prepare_frame other]

theorem run (x : Cursor) (s : Site) (r : Reply) :
    ∃ z, Ran x s r z ∧ Outcome r.frame r.x z.x := by
  obtain ⟨u, pre, _, regs, ptr, _⟩ := enter x s
  obtain ⟨z, post, ret, mem, _, ready⟩ := return_store_ready ptr r.hit
  rw [regs] at post
  refine ⟨⟨z, ready⟩, ⟨pre.trans post, ret⟩, ?_, ?_, ready⟩
  · change word r.frame z 9987 = _
    rw [word, mem, X86.upd, ite_eq_left rfl]
  · intro a ne
    change z.m.mem a = _
    rw [mem, X86.upd, ite_eq_right ne]

theorem Ran.outcome {x s r z} (h : Ran x s r z) : Outcome r.frame r.x z.x := by
  obtain ⟨_, trace, out⟩ := run x s r
  exact (h.1.unique trace.1).2.symm ▸ out

theorem Ran.value {x s r z} (h : Ran x s r z) : z.value = r.x.r 0 := h.outcome.result

/-- Raw Linux error encodings fail the three different command guards.
Only errno 2 can enter the absence branch of `entry_stat`. -/
theorem Ran.errno {x s r z} (h : Ran x s r z) (e : Fin 4095)
    (err : r.x.r 0 = LinuxFile.returned (some e) 0) :
    z.value > 2147483647 ∧ z.value ≠ 16 ∧ z.value ≠ 0 ∧
    (z.value = 18446744073709551614 ↔ e.val + 1 = 2) := by
  rw [h.value, err, LinuxFile.returned]
  omega

/-- Reuse the existing transfer traces, including the result store. -/
def Transfer (x : Cursor) (k : LinuxFile.Site) (fd size : Nat) (r : Reply) (z : Returned r) : Prop :=
  LinuxFile.Ran x.frame x.x k fd size r.x z.x

theorem transfer (x : Cursor) (k fd size) (r : Reply) : ∃ z, Transfer x k fd size r z := by
  obtain ⟨z, trace, out⟩ := LinuxFile.run x.hit r.hit k fd size
  exact ⟨⟨z, out.ready⟩, trace⟩

/-- x86-64 stat words used by files.form. `phys` takes a virtual *byte*
address. No alignment of the kernel's result frame with the entry frame
or identity mapping of the stat buffer is needed. -/
structure Stat where
  reply : Reply
  phys : Nat → Nat
  apart : ∀ i, i ≤ 6 → Outside reply.frame (phys (addr (54000 + i)))
  destination : Outside reply.frame (phys (addr 55000))
  disjoint : ∀ i, i ≤ 6 → phys (addr (54000 + i)) ≠ phys (addr 55000)

structure Fields where
  id : Identity
  mode : Nat
  size : Nat

def Stat.cell (s : Stat) (x : XSt) (i : Nat) := x.m.mem (s.phys (addr (54000 + i)))

/-- The mode occupies only the low four bytes of the third word after
st_dev. In particular the high 32 bits (uid) are unconstrained. -/
def Stat.raw (s : Stat) : Fields :=
  let w := s.cell s.reply.x
  ⟨(w 0, w 1), w 3 % 2^32, w 6⟩

/-- Source stores at `regular`. Model the command-6 effect by its existing
one-cell little-endian specification, not by executing its machine loop. -/
private def modeSlots (f : Nat) (m : Nat → Nat) :=
  let m := X86.upd m (slot f 9995) 55000
  let m := X86.upd m (slot f 9996) 54003
  let m := X86.upd m (slot f 9997) 1
  let m := X86.upd m (slot f 9998) 4
  X86.upd m (slot f 9999) 6

private theorem modeSlots_keep {a f} (apart : ∀ i, 9995 ≤ i → i ≤ 9999 → a ≠ slot f i) (m) :
    modeSlots f m a = m a := by simp [modeSlots, X86.upd, apart]

private theorem modeSlots_exact (f m) :
    let arg i := modeSlots f m (slot f i)
    arg 9995 = 55000 ∧ arg 9996 = 54003 ∧ arg 9997 = 1 ∧ arg 9998 = 4 ∧ arg 9999 = 6 := by
  simp [modeSlots, X86.upd, slot, addr]

private def modeMemory (s : Stat) (z : Returned s.reply) : Nat → Nat :=
  let m := modeSlots s.reply.frame z.x.m.mem
  let arg i := m (slot s.reply.frame i)
  let src := m (s.phys (addr (arg 9996)))
  let mode := (HostPacking.unpack (arg 9998) (Backend.Rv64.le src (arg 9998)) (arg 9997)).headD 0
  if arg 9999 = 6 then X86.upd m (s.phys (addr (arg 9995))) mode else m

private def unpackMode (s : Stat) (z : Returned s.reply) : XSt :=
  { z.x with m := { z.x.m with mem := modeMemory s z } }

private theorem mode_patch (s : Stat) (z : Returned s.reply) :
    let m := modeSlots s.reply.frame z.x.m.mem
    let mode := (HostPacking.unpack 4 (Backend.Rv64.le (m (s.phys (addr 54003))) 4) 1).headD 0
    (unpackMode s z).m.mem = X86.upd m (s.phys (addr 55000)) mode := by
  obtain ⟨dst, src, n, k, cmd⟩ := modeSlots_exact s.reply.frame z.x.m.mem
  simp only [unpackMode, modeMemory, dst, src, n, k, cmd, ite_true]

private theorem hit_mem {r} (z : Returned r) (mem : Nat → Nat) :
    Hit r.frame false { z.x.m with mem } := z.hit.read

def Stat.unpack (s : Stat) : Gap s.reply where
  resume := unpackMode s
  ready z := hit_mem z (modeMemory s z)
  kept z i lo hi := by
    have dst := (s.destination i lo (by omega)).symm
    simp only [word, mode_patch, X86.upd, ite_eq_right dst]
    apply modeSlots_keep
    intro j hj hj'
    unfold slot addr
    omega

def Stat.fields (s : Stat) (z : Returned s.reply) : Fields :=
  let x := s.unpack.resume z
  let w := s.cell x
  ⟨(w 0, w 1), x.m.mem (s.phys (addr 55000)), w 6⟩

/-- No unpack command is reached on a failed stat. -/
def Stat.next (s : Stat) (z : Returned s.reply) : Cursor :=
  if z.value = 0 then s.unpack.next z else z.next

/-- The modeled stat unpack writes only its argument slots and the single
mode destination, even if the 32-bit field is malformed. -/
theorem Stat.unpack_frame (s : Stat) (z : Returned s.reply) {i : Nat}
    (sep : Outside s.reply.frame i) (dst : i ≠ s.phys (addr 55000)) :
    (s.unpack.next z).x.m.mem i = z.x.m.mem i := by
  simp only [Gap.next, Stat.unpack, mode_patch, X86.upd, ite_eq_right dst]
  exact modeSlots_keep (fun j lo hi => sep j (by omega) hi) _

theorem Stat.next_frame (s : Stat) (z : Returned s.reply) {i : Nat}
    (sep : Outside s.reply.frame i) (dst : i ≠ s.phys (addr 55000)) :
    (s.next z).x.m.mem i = z.x.m.mem i := by
  unfold next
  split
  · exact s.unpack_frame z sep dst
  · rfl

theorem mode_word (w : Nat) : HostPacking.unpack 4 (Backend.Rv64.le w 4) 1 = [w % 2^32] := by
  have low : w % 256^4 < 256^4 := Nat.mod_lt _ (by decide)
  have enc : HostPacking.pack 4 [w % 256^4] = some (Backend.Rv64.le w 4) :=
    HostPacking.pack_exact.mpr ⟨by decide, by simpa using low, by
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, LinuxPack.le_low]⟩
  exact HostPacking.unpack_pack enc

/-- Recover the copied fields across RET and the modeled unpack by physical
frame separation. The resulting [55000] is not supplied by the caller.
This equality also holds for a hypothetical unpack of stale data, but a
failed stat neither executes that unpack nor authorizes publication. -/
theorem Ran.fields {x k} {s : Stat} {z} (h : Ran x k s.reply z) : s.fields z = s.raw := by
  have kept (i) (hi : i ≤ 6) :
      modeSlots s.reply.frame z.x.m.mem (s.phys (addr (54000+i))) = s.cell s.reply.x i := by
    have apart := s.apart i hi
    rw [modeSlots_keep (fun j lo hi => apart j (by omega) hi)]
    exact h.outcome.frame _ (apart 9987 (by decide) (by decide))
  have same (i) (hi : i ≤ 6) : s.cell (s.unpack.resume z) i = s.cell s.reply.x i := by
    simp only [Stat.cell, Stat.unpack, mode_patch, X86.upd, ite_eq_right (s.disjoint i hi)]
    exact kept i hi
  have low : (s.unpack.resume z).m.mem (s.phys (addr 55000)) = s.cell s.reply.x 3 % 2^32 := by
    simp only [Stat.unpack, mode_patch, X86.upd, ite_true, mode_word, List.headD_cons]
    exact congrArg (· % 2^32) (kept 3 (by decide))
  simp only [Stat.fields, Stat.raw, same 0 (by decide), same 1 (by decide), same 6 (by decide), low]

def regular (rc : Nat) (v : Fields) : Bool :=
  rc == 0 && decide (32768 ≤ v.mode) && decide (v.mode < 36864)

/-- Distinguish stat errors and nonregular files (`none`) from ENOENT
(`some none`). Neither packet supplies a regular descriptor identity. -/
def lookup (rc : Nat) (v : Fields) : Option (Option Identity) :=
  if regular rc v then some (some v.id)
  else if rc = 18446744073709551614 then some none else none

theorem lookup_absent (rc : Nat) (v : Fields) :
    lookup rc v = some none ↔ rc = 18446744073709551614 := by
  by_cases missing : rc = 18446744073709551614
  · simp [lookup, regular, missing]
  · simp [lookup, missing]

theorem regular_iff (rc : Nat) (v : Fields) :
    regular rc v = true ↔ rc = 0 ∧ 32768 ≤ v.mode ∧ v.mode < 36864 := by
  simp [regular, and_assoc]

/-- The source compares the device and inode separately. -/
def identical (a b : Identity) := a.1 == b.1 && a.2 == b.2

theorem identical_iff (a b : Identity) : identical a b = true ↔ a = b := by
  simp only [identical, Bool.and_eq_true, beq_iff_eq, Prod.ext_iff]

end FormLang.Stage2.LinuxMetadata
