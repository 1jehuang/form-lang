import FormLang.Stage2.LinuxPort
import FormLang.Stage2.HostPackingMeasure

/-! Four command-4 sites in `bootstrap/files.form`. We interpret the small
straight-line store lists below at the *source* level, assuming the host
stores reach their mapped slots and the CALL enters dispatch with the last
stored value in RDX. `site_source` checks their entire spelling and the
following return-count guards. From dispatch up to RET we use the actual
byte execution of `LinuxPort`, not a syscall assignment primitive. -/
namespace FormLang.Stage2.LinuxFile
open Backend.X64 LinuxPort

def source : String := include_str "../../bootstrap/files.form"

inductive Site where
  | input | write | pread | close

inductive Value where
  | lit (n : Nat)
  | fd | size | probe

def Value.eval (fd size : Nat) : Value → Nat
  | .lit n => n
  | .fd => fd
  | .size => size
  | .probe => size + 1

def Value.text : Value → List Char
  | .lit n => Nat.toDigits 10 n
  | .fd => "fd".toList
  | .size => "size".toList
  | .probe => "size + 1".toList

def writes : Site → List (Nat × Value)
  | .input => [(9980, .lit 0), (9981, .fd), (9982, .lit 348435456),
      (9983, .probe), (9999, .lit 4)]
  | .write => [(9980, .lit 1), (9981, .fd), (9982, .lit 348435456),
      (9983, .size), (9999, .lit 4)]
  | .pread => [(9980, .lit 17), (9981, .fd), (9982, .lit 364435456),
      (9983, .size), (9984, .lit 0), (9999, .lit 4)]
  | .close => [(9980, .lit 3), (9981, .fd), (9999, .lit 4)]

def text (k : Site) : List (List Char) :=
  (writes k).map fun (i, v) => '[' :: Nat.toDigits 10 i ++ "] = ".toList ++ v.text

def expected : Site → Value
  | .close => .lit 0
  | _ => .size

def checkedText (k : Site) (failure : String) : List (List Char) :=
  text k ++ ["if [9987] != ".toList ++ (expected k).text ++ " goto ".toList ++ failure.toList]

-- Only the fixed source text is evaluated. Include the compare loop's
-- inclusive continuation condition and its two literal base addresses.
set_option maxRecDepth 20000 in
theorem site_source :
    let region := lines source 153 (393 - 153 + 1)
    region.take 22 = checkedText .input "read_error" ++ checkedText .close "halt" ++
      ["if count == 0 goto success".toList, "[9995] = data".toList, "[9996] = 10000000".toList,
       "[9997] = count".toList, "[9998] = width".toList, "[9999] = 6".toList,
       "goto success".toList, "read_error:".toList] ++ text .close ++ ["goto halt".toList] ∧
    (region.drop (296 - 153)).take 6 = checkedText .write "abort_stage" ∧
    (region.drop (334 - 153)).take 16 = checkedText .pread "abort_stage" ++
      ["p = 0".toList, "compare:".toList,
       "if [10000000 + p] != [12000000 + p] goto abort_stage".toList,
       "p = p + 1".toList, "if p <= last goto compare".toList] ++
      checkedText .close "cleanup" ∧
    region.drop (389 - 153) = ["abort_stage:".toList] ++ text .close ++ ["cleanup:".toList] := by
  unfold lines source
  rw [String.toList_ofList]
  decide +kernel

/-- Only these writes and RDX matter on entry. The rest of the snapshot
(including unused argument slots) can be arbitrarily dirty. -/
def prepare (f : Nat) (x : XSt) (k : Site) (fd size : Nat) : XSt :=
  let mem := (writes k).foldl (fun m (i, v) => X86.upd m (slot f i) (v.eval fd size)) x.m.mem
  let y := { x with m := { x.m with mem } }
  y.set 2 (word f y 9999)

/-- Linux argument registers for `read`, `write`, `pread64` at offset zero,
and `close`. Unused arguments are not necessarily zero. -/
def call (f : Nat) (x : XSt) (fd size : Nat) (k : Site) : Call :=
  let m := word f x
  match k with
  | .input => ⟨0, fd, addr 10000000, size + 1, m 9984, m 9985, m 9986⟩
  | .write => ⟨1, fd, addr 10000000, size, m 9984, m 9985, m 9986⟩
  | .pread => ⟨17, fd, addr 12000000, size, 0, m 9985, m 9986⟩
  | .close => ⟨3, fd, m 9982, m 9983, m 9984, m 9985, m 9986⟩

theorem prepare_exact (f x k fd size) :
    let y := prepare f x k fd size
    y.r 2 = 4 ∧ word f y 9999 = 4 ∧ request f y = call f x fd size k := by
  cases k <;> simp [prepare, request, writes, Value.eval, call, word, X86.upd, slot, addr]

/-- Outside the physical command slots, not merely a different virtual address. -/
def Outside (f a : Nat) : Prop := ∀ i, 9980 ≤ i → i ≤ 9999 → a ≠ slot f i

theorem prepare_frame {f a} (other : Outside f a) (x k fd size) :
    (prepare f x k fd size).m.mem a = x.m.mem a := by
  unfold Outside at other
  cases k <;> simp [prepare, writes, XSt.set, X86.upd, other]

/-- Bounds hold at the largest admissible size, including the one-byte
input probe. Addresses are byte addresses, spans are counted in bytes. -/
theorem bounds {data size width s} (ok : HostPacking.measure data size width = some s)
    (f x fd) :
    let c := call f x fd size
    (c .input).arg2 + (c .input).arg3 ≤ addr 12000000 ∧
    (c .write).arg2 + (c .write).arg3 ≤ addr 12000000 ∧
    (c .pread).arg2 + (c .pread).arg3 ≤ addr 14000000 ∧
    addr 14000000 < addr 0x2000000 ∧ addr 0x2000000 < 2^64 := by
  have room := (HostPacking.measure_room ok).1
  simp only [call, addr]; omega

def Ran (f : Nat) (x : XSt) (k : Site) (fd size : Nat) (reply z : XSt) : Prop :=
  Steps 0x180 (prepare f x k fd size) 0x2ef z [(call f x fd size k, reply)] 16 ∧
    fetch 0x2ef = some (.ret, 1)

/-- Snapshot at the actual SYSCALL, in particular the memory visible to `write`. -/
theorem enter {x : XSt} {f} (entry : Hit f false x.m) (k fd size) :
    ∃ u, Steps 0x180 (prepare f x k fd size) 0x2e9 u [] 14 ∧
      fetch 0x2e9 = some (.syscall, 2) ∧ args u = call f x fd size k ∧
      u.r 3 = addr 9980 ∧ ∀ a, Outside f a → u.m.mem a = x.m.mem a := by
  obtain ⟨cmd, _, args⟩ := prepare_exact f x k fd size
  have start : Hit f false (prepare f x k fd size).m := entry
  obtain ⟨u, steps, sys, regs, ptr, mem, _⟩ := handoff cmd start
  refine ⟨u, steps, sys, regs.trans args, ptr, fun a other => ?_⟩
  rw [mem, prepare_frame other]

structure Outcome (g : Nat) (reply z : XSt) : Prop where
  result : word g z 9987 = reply.r 0
  frame : ∀ a, a ≠ slot g 9987 → z.m.mem a = reply.m.mem a
  ready : Hit g true z.m

theorem run {x reply : XSt} {f g} (entry : Hit f false x.m) (back : Hit g true reply.m)
    (k fd size) : ∃ z, Ran f x k fd size reply z ∧ Outcome g reply z := by
  obtain ⟨u, pre, _, regs, ptr, _⟩ := enter entry k fd size
  obtain ⟨z, post, ret, mem, _, ready⟩ := return_store_ready ptr back
  rw [regs] at post
  refine ⟨z, ⟨pre.trans post, ret⟩, ?_, ?_, ready⟩
  · rw [word, mem, X86.upd, ite_eq_left rfl]
  · intro a ne; rw [mem, X86.upd, ite_eq_right ne]

theorem Ran.outcome {f x k fd size reply z g} (r : Ran f x k fd size reply z)
    (entry : Hit f false x.m) (back : Hit g true reply.m) : Outcome g reply z := by
  obtain ⟨_, steps, out⟩ := run entry back k fd size
  exact (r.1.unique steps.1).2.symm ▸ out

/-- The *fall-through* branch of the source guard, not a test of RAX. -/
def passes (g : Nat) (z : XSt) (k : Site) (fd size : Nat) : Bool :=
  word g z 9987 == (expected k).eval fd size

theorem Outcome.passes_iff {g reply z} (out : Outcome g reply z) (k fd size) :
    passes g z k fd size = true ↔ reply.r 0 = (expected k).eval fd size := by
  rw [passes, out.result, beq_iff_eq]

/-- Encode an independent short/full return or one of all 4095 Linux errors.
An error is never encoded as a count of zero. -/
def returned (err : Option (Fin 4095)) (n : Nat) : Nat :=
  match err with
  | none => n
  | some e => 2^64 - (e.val + 1)

theorem returned_exact {size : Nat} (cap : size ≤ 8388608) (err n) :
    returned err n = size ↔ err = none ∧ n = size := by
  cases err with
  | none => simp [returned]
  | some e => simp only [returned, reduceCtorEq, false_and, iff_false]; omega

/-- Linux negative errno values -1 through -4095 are not close success,
valid descriptors, or any admitted byte count (including zero). -/
theorem error_rejected {x env : XSt} {f g} (entry : Hit f false x.m) (back : Hit g true env.m)
    (k fd size) (cap : size ≤ 8388608) (err : Fin 4095) :
    ∃ z, Ran f x k fd size (env.set 0 (2^64 - (err.val + 1))) z ∧
      word g z 9987 > 2147483647 ∧ word g z 9987 ≠ size ∧ word g z 9987 ≠ 0 ∧
      passes g z k fd size = false := by
  obtain ⟨z, steps, out⟩ := run (reply := env.set 0 (2^64 - (err.val + 1))) entry back k fd size
  refine ⟨z, steps, ?_⟩
  rw [passes, out.result, set_r, ite_eq_left rfl, beq_eq_false_iff_ne]
  cases k <;> simp only [expected, Value.eval] <;> omega

end FormLang.Stage2.LinuxFile
