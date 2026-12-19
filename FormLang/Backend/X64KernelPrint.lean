import Std

/-!
# The supervisor's actual kPuts loop and putByte body

The offsets here are relative to the RX mapping, not ELF file offsets.
Long mode, coherent immutable code and literal bytes, a disjoint private
stack, ordinary near CALL/RET (no shadow stack), successful port writes,
no faults or interference. Instruction meanings are the projection used
below (Intel SDM 325383-086US vol. 2). This is not device delivery.

The five stack words, low to high, are the CALL return slot, ch, p, saved
RBP and the caller return address. SP and the active BP are offsets from
the lowest word. The caller BP is an opaque saved value. Option-valued
slots reject reads before assignment, even when re-entering the loop.
-/
namespace FormLang.Backend.KernelPrint

abbrev Memory := Nat → Option UInt8

def puts : Nat := 0x8f3
def putByte : Nat := 0x5b0

/-- Decoded instructions at this site, including the actual displacements.
Using an encoding witness lets us reject branches into instruction middles
without having to describe all possible x86 decodings at arbitrary offsets. -/
inductive Op where
  | pushBP | setBP | reserve | saveDI | saveAX | getPtr | byteAtAX
  | saveCh | getCh | argCh | setCX (n : UInt8) | zeroAX | cmp | je
  | call | setAL (b : UInt8) | out | clear | movDI | add | jmp | leave | ret

def encode : Op → List UInt8
  | .pushBP => [0x55]
  | .setBP => [0x48,0x89,0xe5]
  | .reserve => [0x48,0x83,0xec,0x10]
  | .saveDI => [0x48,0x89,0x7d,0xf8]
  | .saveAX => [0x48,0x89,0x45,0xf8]
  | .getPtr => [0x48,0x8b,0x45,0xf8]
  | .byteAtAX => [0x48,0x0f,0xb6,0x00]
  | .saveCh => [0x48,0x89,0x45,0xf0]
  | .getCh => [0x48,0x8b,0x45,0xf0]
  | .argCh => [0x48,0x8b,0x7d,0xf0]
  | .setCX n => [0x48,0xc7,0xc1,n,0,0,0]
  | .zeroAX => [0x48,0xc7,0xc0,0,0,0,0]
  | .cmp => [0x48,0x39,0xc8]
  | .je => [0x74,0x1d]
  | .call => [0xe8,0x8c,0xfc,0xff,0xff]
  | .setAL b => [0xb0,b]
  | .out => [0xe6,0xe9]
  | .clear => [0x31,0xc0]
  | .movDI => [0x89,0xf8]
  | .add => [0x48,0x01,0xc8]
  | .jmp => [0xeb,0xc7]
  | .leave => [0xc9]
  | .ret => [0xc3]

def scan : List Op := [.pushBP,.setBP,.reserve,.saveDI,.getPtr,.byteAtAX,
  .saveCh,.getCh,.setCX 0,.cmp,.je,.argCh,.call,.getPtr,.setCX 1,.add,.saveAX,
  .jmp,.zeroAX,.leave,.ret]

def emit : List Op := [.setAL 3,.out,.setAL 1,.out,.clear,.out,.movDI,.out,.ret]

def lookup : List Op → Nat → Option Op
  | [], _ => none
  | i :: is, n => if n == 0 then some i else
      if (encode i).length ≤ n then lookup is (n - (encode i).length) else none

def fetch (pc : Nat) : Option Op :=
  if puts ≤ pc then lookup scan (pc - puts)
  else if putByte ≤ pc then lookup emit (pc - putByte) else none

structure State where
  pc : Nat
  sp : Nat
  bp : Nat
  ax : Nat
  cx : Nat
  di : Nat
  zf : Bool
  back : Nat
  saved : Option Nat
  ptr : Option Nat
  ch : Option Nat
  link : Option Nat
  reads : List Nat
  port : List UInt8

/-- Offsets are from the following instruction. Decode the signed fields
of the 74 1d, E8 8c fc ff ff and EB c7 encodings. -/
def act (m : Memory) (s : State) (i : Op) : Option State := do
  let pc := s.pc + (encode i).length
  match i with
  | .pushBP =>
    guard (s.sp == 32)
    return {s with pc, sp := 24, saved := some s.bp}
  | .setBP => return {s with pc, bp := s.sp}
  | .reserve =>
    guard (s.sp == 24)
    return {s with pc, sp := 8}
  | .saveDI | .saveAX =>
    guard (s.bp == 24)
    return {s with pc, ptr := some (match i with | .saveDI => s.di | _ => s.ax)}
  | .getPtr =>
    guard (s.bp == 24)
    return {s with pc, ax := ← s.ptr}
  | .byteAtAX =>
    let byte ← m s.ax
    return {s with pc, ax := byte.toNat, reads := s.ax :: s.reads}
  | .saveCh =>
    guard (s.bp == 24)
    return {s with pc, ch := some s.ax}
  | .getCh =>
    guard (s.bp == 24)
    return {s with pc, ax := ← s.ch}
  | .argCh =>
    guard (s.bp == 24)
    return {s with pc, di := ← s.ch}
  | .setCX n => return {s with pc, cx := n.toNat}
  | .zeroAX => return {s with pc, ax := 0}
  | .cmp => return {s with pc, zf := s.ax == s.cx}
  | .je => return {s with pc := if s.zf then pc + 0x1d else pc}
  | .call =>
    guard (s.sp == 8)
    return {s with pc := pc - (2^32 - 0xfffffc8c), link := some pc, sp := 0}
  | .setAL b => return {s with pc, ax := s.ax / 256 * 256 + b.toNat}
  | .out => return {s with pc, port := UInt8.ofNat s.ax :: s.port}
  | .clear => return {s with pc, ax := 0}
  | .movDI => return {s with pc, ax := s.di % (2^32)}
  | .add => return {s with pc, ax := (s.ax + s.cx) % (2^64)}
  | .jmp => return {s with pc := pc - (256 - 0xc7)}
  | .leave =>
    guard (s.bp == 24)
    return {s with pc, sp := 32, bp := ← s.saved}
  | .ret =>
    if s.sp == 0 then return {s with pc := ← s.link, sp := 8}
    guard (s.sp == 32)
    return {s with pc := s.back, sp := 40}

def step (m : Memory) (s : State) := (fetch s.pc).bind (act m s)

def run (m : Memory) : Nat → State → Option State
  | 0, s => some s
  | n+1, s => (step m s).bind (run m n)

theorem chain {m n a b} (h : run m n a = some b) (k : Nat) :
    run m (n+k) a = run m k b := by
  induction n generalizing a with
  | zero => simp [run] at h; subst b; rw [Nat.zero_add]
  | succ n ih =>
    rw [Nat.succ_add, run]; rw [run] at h
    cases hs : step m a with
    | none => simp [hs] at h
    | some t => simp only [hs, Option.bind_some] at h ⊢; exact ih h

/-- Literal memory may be absent everywhere outside these exact bytes. -/
def Literal (m : Memory) (p : Nat) : List UInt8 → Prop
  | [] => m p = some 0
  | b :: xs => m p = some b ∧ b ≠ 0 ∧ Literal m (p+1) xs

def head (s : State) (p : Nat) : State :=
  {s with pc := puts + 12, sp := 8, bp := 24, ptr := some p}

theorem enter (m : Memory) (s : State) :
    run m 4 {s with pc := puts, sp := 32} = some (head {s with saved := some s.bp} s.di) := by
  simp only [run, step, act, head, show fetch puts = some .pushBP by rfl,
    show fetch (puts+1) = some .setBP by rfl,
    show fetch (puts+4) = some .reserve by rfl,
    show fetch (puts+8) = some .saveDI by rfl,
    Option.bind_some, Option.bind_eq_bind, Option.pure_def, guard, beq_self_eq_true, ↓reduceIte,
    encode, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.add_assoc]

def tested (s : State) (p : Nat) (b : UInt8) : State :=
  {head s p with
    pc := puts + 38, ax := b.toNat, cx := 0, zf := b.toNat == 0
    ch := some b.toNat, reads := p :: s.reads}

theorem probe (m : Memory) (s : State) {p : Nat} {b : UInt8} (ok : m p = some b) :
    run m 6 (head s p) = some (tested s p b) := by
  simp only [run, step, act, head, tested, ok,
    show fetch (puts+12) = some .getPtr by rfl,
    show fetch (puts+16) = some .byteAtAX by rfl,
    show fetch (puts+20) = some .saveCh by rfl,
    show fetch (puts+24) = some .getCh by rfl,
    show fetch (puts+28) = some (.setCX 0) by rfl,
    show fetch (puts+35) = some .cmp by rfl,
    Option.bind_some, Option.bind_eq_bind, Option.pure_def, guard, beq_self_eq_true, ↓reduceIte,
    encode, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.add_assoc]
  <;> rfl

def returned (s : State) (saved p : Nat) : State :=
  {tested s p 0 with pc := s.back, sp := 40, bp := saved}

theorem stop (m : Memory) (s : State) (p saved : Nat) (hs : s.saved = some saved) :
    run m 4 (tested s p 0) = some (returned s saved p) := by
  simp only [run, step, act, head, tested, returned, hs,
    show fetch (puts+38) = some .je by rfl,
    show fetch (puts+69) = some .zeroAX by rfl,
    show fetch (puts+76) = some .leave by rfl,
    show fetch (puts+77) = some .ret by rfl,
    show (0:UInt8).toNat = 0 by rfl, Nat.reduceBEq,
    Option.bind_some, Option.bind_eq_bind, Option.pure_def, guard, ↓reduceIte,
    encode, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.add_assoc]
  <;> rfl

def calling (s : State) (p : Nat) (b : UInt8) : State :=
  {tested s p b with pc := putByte, sp := 0, di := b.toNat, link := some (puts+49), zf := false}

theorem invoke (m : Memory) (s : State) (p : Nat) {b : UInt8} (hb : b ≠ 0) :
    run m 3 (tested s p b) = some (calling s p b) := by
  have nz : (b.toNat == 0) = false := by
    simp
    intro h
    apply hb
    simpa using congrArg UInt8.ofNat h
  simp only [run, step, act, head, tested, calling, nz, Bool.false_eq_true,
    show fetch (puts+38) = some .je by rfl,
    show fetch (puts+40) = some .argCh by rfl,
    show fetch (puts+44) = some .call by rfl,
    Option.bind_some, Option.bind_eq_bind, Option.pure_def, guard, beq_self_eq_true, ↓reduceIte,
    encode, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.add_assoc]
  <;> rfl

def sent (s : State) (p : Nat) (b : UInt8) : State :=
  {calling s p b with pc := puts+49, sp := 8, port := b :: 0 :: 1 :: 3 :: s.port}

/-- The four port writes come from the linked body, not a postcondition
assumed of the callee. The inner RET consumes the saved call site. -/
theorem transmit (m : Memory) (s : State) (p : Nat) (b : UInt8) :
    run m 9 (calling s p b) = some (sent s p b) := by
  have small : b.toNat < 256 := b.toNat_lt
  have wide : b.toNat < 2^32 := by omega
  simp only [run, step, act, calling, tested, head, sent,
    show fetch putByte = some (.setAL 3) by rfl,
    show fetch (putByte+2) = some .out by rfl,
    show fetch (putByte+4) = some (.setAL 1) by rfl,
    show fetch (putByte+6) = some .out by rfl,
    show fetch (putByte+8) = some .clear by rfl,
    show fetch (putByte+10) = some .out by rfl,
    show fetch (putByte+12) = some .movDI by rfl,
    show fetch (putByte+14) = some .out by rfl,
    show fetch (putByte+16) = some .ret by rfl,
    Nat.div_eq_of_lt small, Nat.mod_eq_of_lt wide, UInt8.ofNat_toNat,
    Option.bind_some, Option.bind_eq_bind, Option.pure_def, beq_self_eq_true, ↓reduceIte,
    encode, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.add_assoc]
  <;> rfl

def next (s : State) (p : Nat) (b : UInt8) : State :=
  {sent s p b with ax := p+1, cx := 1}

theorem advance (m : Memory) (s : State) (p : Nat) (b : UInt8) (room : p+1 < 2^64) :
    run m 5 (sent s p b) = some (head (next s p b) (p+1)) := by
  simp only [run, step, act, next, sent, calling, tested, head,
    show fetch (puts+49) = some .getPtr by rfl,
    show fetch (puts+53) = some (.setCX 1) by rfl,
    show fetch (puts+60) = some .add by rfl,
    show fetch (puts+63) = some .saveAX by rfl,
    show fetch (puts+67) = some .jmp by rfl,
    show (1:UInt8).toNat = 1 by rfl, Nat.mod_eq_of_lt room,
    Option.bind_some, Option.bind_eq_bind, Option.pure_def, guard, beq_self_eq_true, ↓reduceIte,
    encode, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.add_assoc]
  <;> rfl

def packet (b : UInt8) : List UInt8 := [3,1,0,b]

/-- Reads include the NUL. Port records exclude it. -/
structure Result (s : State) (saved p : Nat) (xs : List UInt8) (t : State) : Prop where
  ret : t.pc = s.back
  stack : t.sp = 40
  restored : t.bp = saved
  zero : t.ax = 0
  addresses : t.reads = (List.range' p (xs.length+1)).reverse ++ s.reads
  bytes : t.port = (xs.flatMap packet).reverse ++ s.port

theorem loop (m : Memory) (saved : Nat) (xs : List UInt8) (s : State) (p : Nat)
    (hs : s.saved = some saved) (bounds : p + xs.length < 2^64) (h : Literal m p xs) :
    ∃ t, run m (23 * xs.length + 10) (head s p) = some t ∧ Result s saved p xs t := by
  induction xs generalizing s p with
  | nil =>
    change m p = some 0 at h
    refine ⟨returned s saved p, ?_, ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩⟩
    exact (chain (probe m s h) 4).trans (stop m s p saved hs)
  | cons b xs ih =>
    obtain ⟨ok, nonzero, tail⟩ := h
    rw [List.length_cons] at bounds
    obtain ⟨t, runTail, res⟩ := ih (next s p b) (p+1) hs (by omega) tail
    refine ⟨t, ?_, res.ret, res.stack, res.restored, res.zero, ?_, ?_⟩
    · rw [List.length_cons, show 23 * (xs.length+1) + 10 =
        6 + (3 + (9 + (5 + (23*xs.length + 10)))) by omega]
      rw [chain (probe m s ok), chain (invoke m s p nonzero), chain (transmit m s p b),
          chain (advance m s p b (by omega))]
      exact runTail
    · rw [List.length_cons, List.range'_succ, List.reverse_cons, List.append_assoc, res.addresses]
      rfl
    · rw [res.bytes, List.flatMap_cons, List.reverse_append, List.append_assoc]
      rfl

/-- All finite NUL-terminated arguments in the stated span, including the
empty string, with arbitrary earlier logs and scratch register contents. -/
theorem execute (m : Memory) (s : State) (xs : List UInt8)
    (bounds : s.di + xs.length < 2^64) (h : Literal m s.di xs) :
    ∃ t, run m (23 * xs.length + 14) {s with pc := puts, sp := 32} = some t ∧
      Result s s.bp s.di xs t := by
  obtain ⟨t,hRun,post⟩ := loop m s.bp xs {s with saved := some s.bp} s.di rfl bounds h
  rw [show 23 * xs.length + 14 = 4 + (23*xs.length + 10) by omega, chain (enter m s)]
  exact ⟨t,hRun,post.ret,post.stack,post.restored,post.zero,post.addresses,post.bytes⟩

/-- A successful fetch starts on a real instruction boundary. The bytes
of that instruction appear at exactly this offset, even for back edges. -/
theorem lookup_bytes {code : List Op} {n : Nat} {op : Op} (got : lookup code n = some op) :
    ∃ rest, (code.flatMap encode).drop n = encode op ++ rest := by
  induction code generalizing n with
  | nil => simp [lookup] at got
  | cons i code ih =>
    rw [lookup] at got
    split at got
    · rename_i hz
      cases Option.some.inj got
      exact ⟨code.flatMap encode, by simp [beq_iff_eq.mp hz]⟩
    · split at got
      · rename_i h
        rw [List.flatMap_cons, List.drop_append, List.drop_eq_nil_of_le h, List.nil_append]
        exact ih got
      · contradiction

theorem observed {m p xs} (h : Literal m p xs) {a : Nat} (lo : p ≤ a) (hi : a ≤ p + xs.length) :
    ∃ b, m a = some b := by
  induction xs generalizing p with
  | nil => simp at hi; exact ⟨0, Nat.le_antisymm hi lo ▸ h⟩
  | cons c xs ih =>
    obtain ⟨first,_,tail⟩ := h
    by_cases e : p = a
    · exact ⟨c,e ▸ first⟩
    · rw [List.length_cons] at hi
      exact ih tail (by omega) (by omega)

/-- The suffix only extends the reverse chronological read log. -/
theorem reads_suffix {m n s t} (h : run m n s = some t) : s.reads <:+ t.reads := by
  induction n generalizing s with
  | zero => simp [run] at h; subst t; exact List.suffix_refl _
  | succ n ih =>
    rw [run] at h
    obtain ⟨u, hu, rest⟩ := Option.bind_eq_some_iff.mp h
    have one : s.reads <:+ u.reads := by
      obtain ⟨i, _, hit⟩ := Option.bind_eq_some_iff.mp hu
      cases i <;> simp only [act, guard, Option.pure_def, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hit
      case' ret =>
        split at hit <;> simp only [Option.bind_eq_some_iff, Option.some.injEq] at hit
      all_goals
        first | subst u | obtain ⟨_, _, rfl⟩ := hit | obtain ⟨_, _, _, _, rfl⟩ := hit
        simp
    exact one.trans (ih rest)

private theorem split_run {m n s t} (h : run m n s = some t) (j : Nat) (le : j ≤ n) :
    ∃ u, run m j s = some u ∧ run m (n-j) u = some t := by
  induction j generalizing s n with
  | zero => exact ⟨s, rfl, h⟩
  | succ j ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [run] at h
      obtain ⟨v, stepV, rest⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨u, early, late⟩ := ih rest (by omega)
      exact ⟨u, by rw [run, stepV]; exact early, by simpa using late⟩

/-- In particular, not just at a successful return: every earlier prefix
executes, and every data read so far is initialized and inside the string. -/
theorem prefix_safe (m : Memory) (s : State) (xs : List UInt8)
    (bounds : s.di + xs.length < 2^64) (h : Literal m s.di xs)
    (j : Nat) (le : j ≤ 23 * xs.length + 14) :
    ∃ u, run m j {s with pc := puts, sp := 32, reads := []} = some u ∧
      ∀ a ∈ u.reads, s.di ≤ a ∧ a ≤ s.di + xs.length ∧ ∃ b, m a = some b := by
  obtain ⟨t, complete, result⟩ := execute m {s with reads := []} xs bounds h
  obtain ⟨u, early, late⟩ := split_run complete j le
  refine ⟨u,early,?_⟩
  intro a mem
  have all := (reads_suffix late).subset mem
  rw [result.addresses] at all
  simp only [List.append_nil, List.mem_reverse, List.mem_range'_1] at all
  change s.di ≤ a ∧ a < s.di + (xs.length + 1) at all
  exact ⟨all.1, by omega, observed h all.1 (by omega)⟩

/-- Exact locations in a supervisor image after Seal's PT_LOAD check. No
symbol resolution, decoding from a relocated entry, or CPU fidelity is
implied by this equality. -/
def installed (image : ByteArray) (offset : Nat) (code : List Op) : Prop :=
  let bytes := code.flatMap encode
  (image.extract (4096+offset) (4096+offset+bytes.length)).data.toList = bytes

def admit (image : ByteArray) : Bool :=
  let atOffset := fun (start : Nat) (code : List Op) =>
    let bytes := code.flatMap encode
    (image.extract (4096+start) (4096+start+bytes.length)).data.toList == bytes
  atOffset puts scan && atOffset putByte emit

theorem admit_iff (image : ByteArray) :
    admit image = true ↔ installed image puts scan ∧ installed image putByte emit := by
  simp [admit, installed]

theorem fetch_bytes {image : ByteArray} (accepted : admit image = true)
    {pc : Nat} {op : Op} (got : fetch pc = some op) :
    ∃ start code rest, installed image start code ∧ start ≤ pc ∧
      (code.flatMap encode).drop (pc - start) = encode op ++ rest := by
  obtain ⟨hs,he⟩ := (admit_iff image).mp accepted
  unfold fetch at got
  split at got
  · rename_i h
    obtain ⟨tail,t⟩ := lookup_bytes got
    exact ⟨puts,scan,tail,hs,h,t⟩
  split at got
  · rename_i h
    obtain ⟨tail,t⟩ := lookup_bytes got
    exact ⟨putByte,emit,tail,he,h,t⟩
  cases got

/-- Every successful lookup is backed by this exact slice of the loaded
file. An instruction cannot straddle a gap or depend on an unverified tail. -/
theorem fetch_at {image : ByteArray} (accepted : admit image = true)
    {pc : Nat} {op : Op} (got : fetch pc = some op) :
    (image.extract (4096+pc) (4096+pc+(encode op).length)).data.toList = encode op := by
  obtain ⟨start, code, rest, whole, le, suffix⟩ := fetch_bytes accepted got
  simp only [installed, ByteArray.data_extract, Array.toList_extract, List.extract,
    Nat.add_sub_cancel_left] at whole ⊢
  have span := congrArg List.length suffix
  rw [List.length_drop, List.length_append] at span
  rw [← whole, List.drop_take, List.drop_drop] at suffix
  have take := congrArg (List.take (encode op).length) suffix
  rw [List.take_left, List.take_take, Nat.min_eq_left (by omega),
      show 4096 + start + (pc-start) = 4096 + pc by omega] at take
  exact take

/-- Unlike a symbolic lookup alone, every step of this executor also
checks the actual bytes at the dynamically chosen address. -/
def fileStep (image : ByteArray) (m : Memory) (s : State) : Option State := do
  let op ← fetch s.pc
  let start := 4096+s.pc
  guard ((image.extract start (start+(encode op).length)).data.toList == encode op)
  act m s op

def fileRun (image : ByteArray) (m : Memory) : Nat → State → Option State
  | 0, s => some s
  | n+1, s => (fileStep image m s).bind (fileRun image m n)

theorem fileStep_eq {image : ByteArray} (accepted : admit image = true) (m : Memory) (s : State) :
    fileStep image m s = step m s := by
  unfold fileStep step
  cases got : fetch s.pc with
  | none => rfl
  | some op =>
    simp only [Option.bind_eq_bind, Option.bind_some, fetch_at accepted got, beq_self_eq_true]
    rfl

theorem fileRun_eq {image : ByteArray} (accepted : admit image = true) (m : Memory) (n : Nat) :
    fileRun image m n = run m n := by
  induction n with
  | zero => rfl
  | succ n ih => funext s; rw [fileRun, run, fileStep_eq accepted, ih]

end FormLang.Backend.KernelPrint
