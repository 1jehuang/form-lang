import FormLang.Architecture.ServicePilotFinalScan
import FormLang.Backend.X64Receipt

/-! Diagnostic bytes at the pilot's terminal console. Project the checked
`native/console.inc` instructions with intact control flow, forward LODSB,
unchanged code and strings, and completing IN/OUT operations as in FinalScan.
The terminal counter is not the earlier four-call gate observation. The trace
counts line-status reads and records OUT payloads, not UART delivery. -/
namespace FormLang.Architecture.ServicePilotReceiptHeader
open Backend.X64
open ServicePilotConsole (poll send limit count)
open ServicePilotFinalScan (checks successRoute Post Output)
open ServicePilotLoadedRun (load pilot_segments layout installed)
open ServicePilotLoadedText (window)
open ServicePilotWitnessElf (pilot pilot_size)
open Sys.KBootPages (le)

def code := pilot.extract 0x1601 0x1629

private theorem console : code = ServicePilotConsole.header ∧
    pilot.extract 0x1633 0x1664 = ServicePilotConsole.writer ∧
    pilot.extract 0x17c0 0x17e1 = ServicePilotConsole.messages := by
  have h := checks.2.1
  simp only [ServicePilotConsole.check, Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

private theorem cleanup : ServicePilotWipe.code pilot = ServicePilotWipe.bytes :=
  beq_iff_eq.mp (Bool.and_eq_true_iff.mp checks.2.2).2

private theorem byte (ram : BootByteWalk.Bytes) (p a : Nat)
    (seg : (0x100000 ≤ p ∧ p < 0x100963 ∧ p = a+0xff000) ∨
      (0x11d000 ≤ p ∧ p < 0x11ddbf ∧ p = a+0x105000)) :
    load pilot ram p = pilot[a]?.getD 0 := by
  simp only [load, pilot_segments, layout, List.foldl_cons, List.foldl_nil, installed]
  rw [ite_eq_right (by omega)]
  rcases seg with h | h
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
      ite_eq_left (by omega), show 0x1000 + (p-0x100000) = a by omega]
  · rw [ite_eq_left (by omega), ite_eq_left (by omega), show 0x18000 + (p-0x11d000) = a by omega]

private theorem read_only (ram : BootByteWalk.Bytes) (p stop a e : Nat)
    (seg : (0x100000 ≤ p ∧ stop ≤ 0x100963 ∧ p = a+0xff000 ∧ stop = e+0xff000) ∨
      (0x11d000 ≤ p ∧ stop ≤ 0x11ddbf ∧ p = a+0x105000 ∧ stop = e+0x105000)) :
    window (load pilot ram) p stop = (pilot.extract a e).data.toList := by
  apply List.ext_getElem
  · simp only [window, List.length_ofFn, Array.length_toList]
    change stop - p = (pilot.extract a e).size
    rw [ByteArray.size_extract, pilot_size]; omega
  · intro j hj h
    simp only [window, List.length_ofFn] at hj
    simp only [window, List.getElem_ofFn, Array.getElem_toList]
    have bound : j < (pilot.extract a e).size := h
    rw [byte ram (p+j) (a+j) (by omega), getElem?_pos pilot _ (ByteArray.getElem_extract_aux bound)]
    exact (ByteArray.getElem_extract bound).symm

/-- The PT_LOAD image supplies all the checked slices, regardless of initial RAM.
The live counter value, unlike the instruction loading it, comes from `x`. -/
theorem image (ram : BootByteWalk.Bytes) :
    let w := window (load pilot ram)
    w 0x1005f9 0x100601 = (pilot.extract 0x15f9 0x1601).data.toList ∧
    w 0x100601 0x100629 = code.data.toList ∧
    w 0x100633 0x100664 = (pilot.extract 0x1633 0x1664).data.toList ∧
    w 0x1007c0 0x1007e1 = (pilot.extract 0x17c0 0x17e1).data.toList ∧
    w 0x11d000 0x11d059 = (ServicePilotWipe.code pilot).data.toList := by
  dsimp only [code, ServicePilotWipe.code]
  repeat' apply And.intro
  all_goals apply read_only; decide

/-- The absolute address in MOV RDI,[pilot_calls] agrees with the start gate. -/
def source := le (pilot.extract 0x15f9 0x1601) 4 4

theorem source_eq : source = 0x117018 := by
  obtain ⟨_, _, _, _, _, gate, same⟩ := ServicePilotStart.linked checks.1
  exact same.trans gate

/-- MOV ESI,done_msg in the header, or MOV ESI,fail_msg after the first wipe. -/
def pointer (success : Bool) :=
  if success then le code 29 4 else le (ServicePilotWipe.code pilot) 70 4

theorem pointer_eq (s : Bool) : pointer s = if s then 0x1007c0 else 0x1007d1 := by
  rw [pointer, console.1, cleanup]
  cases s <;> decide +kernel

/-- Both paths meet at `pilot_finish`. The two CALLs target `pilot_putc`.
The signed LOOP branch returns to ROL, not to the ECX initialization. -/
theorem linked :
    let w := pilot.extract 0x1633 0x1664
    le code 1 4 = 16 ∧ [8,12,14,18,20].map (fun i => le code i 1) = [4,15,10,39,48] ∧
    0x100612 + le code 16 1 = 0x100614 ∧
    0x10061b + le code 22 4 = 0x10063f ∧
    0x10061d + le code 27 1 = 0x100606 + 2^8 ∧
    0x100629 + le code 39 1 = 0x100633 ∧
    0x11d054 + le (ServicePilotWipe.code pilot) 80 4 = 0x100633 + 2^32 ∧
    0x100638 + le w 4 1 = 0x100664 ∧ 0x10063d + le w 6 4 = 0x10063f ∧
    0x10063f + le w 11 1 = 0x100633 + 2^8 ∧
    0x100650 + le w 28 1 = 0x10065c ∧ 0x100655 + le w 33 1 = 0x10064b + 2^8 ∧
    le w 35 4 = 17 ∧ 0x10065c + le w 40 1 = 0x100664 ∧
    le w 16 2 = 0x3fd ∧ le w 26 1 = 0x20 ∧ le w 45 2 = 0x3f8 := by
  rw [console.1, console.2.1, cleanup]
  decide +kernel

/-- ROL RDI, MOV EAX,EDI, AND AL, CMP/JB, conditional ADD, ADD, CALL, LOOP.
The space after the digits comes from done_msg, not from this loop. -/
def loop (h : ByteArray) : Nat → Receipt.Word → List UInt8
  | 0, _ => []
  | n+1, r =>
    let next := r.rotateLeft (le h 8 1)
    let al := next.toNat % 256 &&& le h 12 1
    let d := if al < le h 14 1 then al else al + le h 18 1
    UInt8.ofNat (d + le h 20 1) :: loop h n next

private theorem loop_eq (n : Nat) (r : Receipt.Word) :
    loop ServicePilotConsole.header n r ++ [32] = Receipt.hexLoop n r := by
  have low (x : Nat) : (x % 256 &&& le ServicePilotConsole.header 12 1) = x % 16 := by
    rw [show le ServicePilotConsole.header 12 1 = 2^4-1 by decide +kernel,
      Nat.and_two_pow_sub_one_eq_mod]
    omega
  induction n generalizing r with
  | zero => rfl
  | succ n ih =>
    simp only [loop, List.cons_append, ih, low]
    rfl

def header (counter : Nat) := loop code (le code 1 4) (BitVec.ofNat 64 counter)

/-- All 64 bits, most significant digit first, including leading zeroes. -/
theorem hexadecimal (counter : Nat) : header counter = Receipt.digits 16 (counter % 2^64) := by
  rw [header, console.1, show le ServicePilotConsole.header 1 4 = 16 by decide +kernel]
  exact List.append_cancel_right ((loop_eq 16 (BitVec.ofNat 64 counter)).trans (Receipt.hex_eq _))

/-- Sequential LODSB stops at the first NUL, before issuing a putc for it. -/
def trailer (s : Bool) := Receipt.puts
  ((pilot.extract 0x17c0 0x17e1).data.toList.drop (pointer s - 0x1007c0))

theorem trailer_eq (s : Bool) : trailer s =
    (if s then " FORM BOOT DONE\n" else "FORM BOOT FAIL\n").toUTF8.data.toList := by
  rw [trailer, console.2.2, pointer_eq]
  cases s <;> decide +kernel

def message (success : Bool) (counter : Nat) : List UInt8 :=
  (if success then header counter else []) ++ trailer success

def loaded (x : XSt) (s : Bool) := message s (x.m.mem source)

theorem loaded_eq (x : XSt) (s : Bool) : loaded x s = message s (x.m.mem 0x117018) := by
  rw [loaded, source_eq]

theorem success (n : Nat) : message true n =
    Receipt.digits 16 (n % 2^64) ++ " FORM BOOT DONE\n".toUTF8.data.toList := by
  rw [message, hexadecimal, trailer_eq]; rfl

theorem failure (n : Nat) : message false n = "FORM BOOT FAIL\n".toUTF8.data.toList := by
  rw [message, trailer_eq]; rfl

/-- Parsing the entire field recovers the loaded word and leaves the exact trailer. -/
theorem readback (n : Nat) : Receipt.readDigits 16 (message true n) =
    some (n % 2^64, " FORM BOOT DONE\n".toUTF8.data.toList) := by
  rw [success]
  exact Receipt.roundtrip 16 _ _ (Nat.mod_lt n (show 0 < 2^64 by decide))

private theorem one_digit (k n : Nat) (h : n < 16) :
    Receipt.digits (k+1) n = List.replicate k 48 ++ [Receipt.ascii n] := by
  induction k with
  | zero => simp [Receipt.digits]
  | succ k ih =>
    have lt := Nat.lt_of_lt_of_le h (Nat.le_self_pow (Nat.succ_ne_zero k) 16)
    rw [Receipt.digits, Nat.div_eq_of_lt lt, Nat.mod_eq_of_lt lt, ih, List.replicate_succ]
    rfl

theorem small (n : Nat) (h : n ≤ 10) : message true n =
    List.replicate 15 48 ++ [Receipt.ascii n] ++ " FORM BOOT DONE\n".toUTF8.data.toList := by
  rw [success, Nat.mod_eq_of_lt (show n < 2^64 by omega), one_digit 15 n (by omega)]

theorem regular : message true 7 = "0000000000000007 FORM BOOT DONE\n".toUTF8.data.toList := by
  rw [small 7 (by decide)]; decide +kernel

theorem maximum : message true 6 = "0000000000000006 FORM BOOT DONE\n".toUTF8.data.toList := by
  rw [small 6 (by decide)]; decide +kernel

theorem message_length (s : Bool) (n : Nat) : (message s n).length = if s then 32 else 15 := by
  cases s
  · rw [failure]; decide +kernel
  · have len (k x : Nat) : (Receipt.digits k x).length = k := by
      induction k generalizing x <;> simp_all [Receipt.digits]
    rw [success, List.length_append, len]; decide +kernel

theorem limit_eq : limit pilot = 1000000 := by
  rw [limit, console.2.1]; decide +kernel

theorem count_eq (s : Bool) : count pilot s = if s then 32 else 15 := by
  have h : pilot.extract 0x1601 0x1629 = ServicePilotConsole.header := console.1
  simp only [count, h, ByteArray.size_extract, pilot_size]
  cases s <;> decide +kernel

/-- `reads` is the final index into the line-status oracle, starting from `i`.
`success` here means all bytes written, even if the message reports failure. -/
structure Trace where
  reads : Nat
  success : Bool
  emitted : List UInt8

def write (ready : Nat → Bool) (budget i : Nat) : List UInt8 → Trace
  | [] => ⟨i, true, []⟩
  | b :: bs =>
    let r := poll ready i budget
    if r.2 then
      let t := write ready budget r.1 bs
      { t with emitted := b :: t.emitted }
    else ⟨r.1, false, []⟩

theorem write_send (ready : Nat → Bool) (budget i : Nat) (bs : List UInt8) :
    let t := write ready budget i bs
    (t.reads, t.success) = send ready budget i bs.length := by
  induction bs generalizing i with
  | nil => rfl
  | cons b bs ih =>
    simp only [write, List.length_cons, send]
    split
    · exact ih _
    · next h => exact Prod.ext rfl (Bool.eq_false_iff.mpr h).symm

theorem write_prefix (ready : Nat → Bool) (budget i : Nat) (bs : List UInt8) :
    (write ready budget i bs).emitted <+: bs := by
  induction bs generalizing i with
  | nil => exact List.nil_prefix
  | cons b bs ih =>
    simp only [write]; split
    · exact (List.prefix_cons_inj b).mpr (ih _)
    · exact List.nil_prefix

theorem write_full_iff (ready : Nat → Bool) (budget i : Nat) (bs : List UInt8) :
    (write ready budget i bs).emitted = bs ↔ (write ready budget i bs).success := by
  induction bs generalizing i with
  | nil => simp [write]
  | cons b bs ih =>
    simp only [write]; split
    · simp only [List.cons.injEq, true_and, ih]
    · simp

/-- The failed byte and everything after it are absent. All preceding bytes
completed, followed by one full poll budget and no further status reads. -/
theorem write_timeout (ready : Nat → Bool) (budget i : Nat) (bs : List UInt8)
    (halt : (write ready budget i bs).success = false) :
    let t := write ready budget i bs
    ∃ b rest j, bs = t.emitted ++ b :: rest ∧ send ready budget i t.emitted.length = (j, true) ∧
      poll ready j budget = (t.reads, false) ∧ t.reads = j + budget := by
  induction bs generalizing i with
  | nil => simp [write] at halt
  | cons b bs ih =>
    by_cases ok : (poll ready i budget).2
    · simp only [write, ite_eq_left ok] at halt ⊢
      obtain ⟨a, rest, j, splitAt, sent, stopped, reads⟩ := ih _ halt
      refine ⟨a, rest, j, congrArg (List.cons b) splitAt, ?_, stopped, reads⟩
      simp only [List.length_cons, send, ite_eq_left ok, sent]
    · have failed := Bool.eq_false_iff.mpr ok
      simp only [write, ite_eq_right ok]
      exact ⟨b, bs, i, rfl, rfl, Prod.ext rfl failed, (ServicePilotConsole.polls ready i budget).2 failed⟩

def diagnostic (x : XSt) (s : Bool) (ready : Nat → Bool) := write ready (limit pilot) 0 (loaded x s)

theorem diagnostic_send (x : XSt) (s : Bool) (ready : Nat → Bool) :
    let t := diagnostic x s ready
    (t.reads, t.success) = send ready (limit pilot) 0 (count pilot s) := by
  have h := write_send ready (limit pilot) 0 (loaded x s)
  rw [count_eq, ← message_length s (x.m.mem 0x117018), ← loaded_eq]
  exact h

/-- The first wipe on the failure path does not affect its constant message. -/
theorem loaded_before (x : XSt) (s : Bool) :
    loaded (ServicePilotFinalScan.before x s) s = loaded x s := by
  cases s
  · rw [loaded_eq, loaded_eq, failure, failure]
  · rfl

theorem route_full (x : XSt) (s : Bool) (ready : Nat → Bool) :
    (diagnostic x s ready).emitted = message s (x.m.mem 0x117018) ↔
      (send ready 1000000 0 (if s then 32 else 15)).2 := by
  have full : (diagnostic x s ready).emitted = loaded x s ↔
      (diagnostic x s ready).success := write_full_iff _ _ _ _
  have sent := congrArg Prod.snd (diagnostic_send x s ready)
  dsimp only at sent
  rw [loaded_eq, sent, limit_eq, count_eq] at full
  exact full

/-- Even a complete failure diagnostic is too short to be a success receipt. -/
theorem diagnostic_full_iff (x : XSt) (s : Bool) (ready : Nat → Bool) :
    (diagnostic x s ready).emitted = message true (x.m.mem 0x117018) ↔
      s ∧ (send ready 1000000 0 32).2 := by
  cases s
  · have pre : (diagnostic x false ready).emitted <+: loaded x false := write_prefix _ _ _ _
    have bound := pre.length_le
    rw [loaded_eq, message_length] at bound
    simp only [Bool.false_eq_true, false_and, iff_false]
    intro full
    rw [full, message_length] at bound
    exact absurd bound (by decide)
  · simpa only [true_and, ↓reduceIte] using route_full x true ready

/-- For any FinalScan run satisfying its postcondition (including `terminalWith`),
the writer consumes exactly the observed reads. Status 16 characterizes the
full success payload, not merely a successful route or a nonempty prefix. -/
theorem receipt {x : XSt} {boot calls serial : Nat} {ready : Nat → Bool} {o : Output}
    (post : Post x boot calls serial ready o) :
    let s := successRoute boot calls serial
    let t := diagnostic x s ready
    t.reads = o.reads ∧ t.emitted <+: message s (x.m.mem 0x117018) ∧
    (t.emitted = message s (x.m.mem 0x117018) ↔ t.success) ∧
    (o.status = 16 ↔ t.emitted = message true (x.m.mem 0x117018)) := by
  intro s t
  have observed : o.reads = (send ready (limit pilot) 0 (count pilot s)).1 := by
    simpa only [ServicePilotFinalScan.observe, post.earlyScan, ServicePilotConsole.result,
      Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte] using congrArg Prod.fst post.observed
  have pre : t.emitted <+: loaded x s := write_prefix _ _ _ _
  have full : t.emitted = loaded x s ↔ t.success := write_full_iff _ _ _ _
  rw [loaded_eq] at pre full
  refine ⟨(congrArg Prod.fst (diagnostic_send x s ready)).trans observed.symm, pre, full, ?_⟩
  have route : s = true ↔ boot = 1 ∧ calls = 4 ∧ serial = 1 := by
    rw [show s = successRoute boot calls serial by rfl, successRoute, post.route]
    by_cases h : boot = 1 ∧ calls = 4 ∧ serial = 1 <;> simp [h]
  rw [post.success, ← route]
  exact (diagnostic_full_iff x s ready).symm

#print axioms image
#print axioms linked
#print axioms hexadecimal
#print axioms readback
#print axioms small
#print axioms regular
#print axioms maximum
#print axioms ServicePilotReceiptHeader.failure
#print axioms write_timeout
#print axioms diagnostic_send
#print axioms receipt

end FormLang.Architecture.ServicePilotReceiptHeader
