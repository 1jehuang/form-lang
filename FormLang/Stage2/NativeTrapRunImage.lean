import FormLang.Stage2.NativeTrapRunMemory

/-! Instruction RAM in the installed image. The hypotheses are readback from
an ELF and placement of its single segment, not successful instruction
fetch. The platform must still provide coherent physical reads. -/
namespace FormLang.Stage2.NativeTrapRun
open Backend.Rv64 NativeBootstrap NativePhysical

private def At (m : Bytes) (base : Nat) (bs : Artifact.Bytes) : Prop :=
  ∀ i x, bs[i]? = some x → m (base+i) = x

private theorem At.drop {m base bs} (h : At m base bs) (k : Nat) :
    At m (base+k) (bs.drop k) := by
  intro i x get
  rw [Nat.add_assoc]
  exact h _ _ (List.getElem?_drop ▸ get)

private theorem At.take {m base bs} (h : At m base bs) (k : Nat) :
    At m base (bs.take k) := by
  intro i x get
  obtain ⟨lt, _⟩ := List.getElem?_eq_some_iff.mp get
  rw [List.length_take] at lt
  exact h _ _ ((List.getElem?_take_of_lt (by omega)).symm.trans get)

private theorem head32 {bs w ws} (read : read32 bs = some (w :: ws)) :
    ∃ a b c d tail, bs = a :: b :: c :: d :: tail ∧ read32 tail = some ws ∧
      w = a.toNat + 256*b.toNat + 65536*c.toNat + 16777216*d.toNat := by
  match bs with
  | [] | [_] | [_, _] | [_, _, _] => cases read
  | a :: b :: c :: d :: tail =>
    rw [read32, Option.map_eq_some_iff] at read
    obtain ⟨_, rest, eq⟩ := read
    cases eq
    exact ⟨_, _, _, _, _, rfl, rest, rfl⟩

private theorem At.read {m base bs ws} {i : Nat} {w} (h : At m base bs)
    (read : read32 bs = some ws) (fetch : ws[i]? = some w) :
    4*i + 4 ≤ bs.length ∧ readLE m (base + 4*i) 4 = w := by
  induction i generalizing base bs ws with
  | zero =>
    cases ws with
    | nil => cases fetch
    | cons x xs =>
      obtain ⟨a, b, c, d, tail, rfl, _, eq⟩ := head32 read
      cases fetch
      have ma : m base = a := h 0 _ rfl
      have mb : m (base+1) = b := h 1 _ rfl
      have mc : m (base+2) = c := h 2 _ rfl
      have md : m (base+3) = d := h 3 _ rfl
      refine ⟨by simp, ?_⟩
      simp only [Nat.mul_zero, Nat.add_zero, readLE, ma, mb, mc, md, eq]
      omega
  | succ i ih =>
    cases ws with
    | nil => cases fetch
    | cons x xs =>
      obtain ⟨a, b, c, d, tail, rfl, rest, _⟩ := head32 read
      obtain ⟨len, word⟩ := ih (base := base+4) (h.drop 4) rest (show xs[i]? = some w from fetch)
      change 4*i+4 ≤ tail.length at len
      rw [show base + 4*(i+1) = base+4+4*i by omega]
      exact ⟨by simp only [List.length_cons]; omega, word⟩

private theorem loaded {file ws} (f : Artifact.Bytes → Artifact.Bytes)
    (read : ((NativeLoader.load file).map fun img => f img.segment).bind read32 = some ws) :
    read32 (f (file.drop 4096)) = some ws := by
  dsimp only [NativeLoader.load] at read
  split at read
  · exact read
  · cases read

/-- Boot and monitor fetches read exactly the generated words at the physical
addresses used by reset and MTVEC respectively. -/
theorem Resident.boot_word {file m} (image : Resident file m)
    (read : bootWords file = some (boot (RAM + 0x800))) {i w : Nat}
    (fetch : (boot (RAM + 0x800))[i]? = some w) : readLE m (RAM + 4*i) 4 = w :=
  ((At.take image _).read (loaded (·.take (4*(boot (RAM + 0x800)).length)) read) fetch).2

theorem Resident.handler_word {file m} (image : Resident file m)
    (read : handlerWords file = some handler) {i w : Nat} (fetch : handler[i]? = some w) :
    readLE m (RAM + 0x800 + 4*i) 4 = w :=
  (((At.drop image 0x800).take _).read
    (loaded (fun s => (s.drop 0x800).take (4*handler.length)) read) fetch).2

theorem Resident.table_word {file m ws} (image : Resident file m)
    (read : tableWords file = some ws) {i w : Nat} (fetch : ws[i]? = some w) :
    readLE m (ROOT + 4*i) 4 = w :=
  (((At.drop image 0x1000).take _).read
    (loaded (fun s => (s.drop 0x1000).take 0x3000) read) fetch).2

private theorem mapped {ws : List Nat} {P : List RInstr} {i : Nat} {inst}
    (dec : ws.mapM NativeDecode.decode = some P) (fetch : P[i]? = some inst) :
    ∃ w, ws[i]? = some w ∧ NativeDecode.decode w = some inst := by
  induction ws generalizing P i with
  | nil => cases dec; cases fetch
  | cons w ws ih =>
    rw [List.mapM_cons] at dec
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at dec
    obtain ⟨inst₀, first, P, tail, rfl⟩ := dec
    cases i with
    | zero => cases fetch; exact ⟨w, rfl, first⟩
    | succ i => exact ih (i := i) tail fetch

/-- Includes ECALL itself. Its *last byte*, not just the start address,
precedes the scratch and is part of the same resident image. -/
theorem Resident.payload_word {file m P pc inst} (image : Resident file m) (fit : Fits file)
    (dec : decodePayload file = some P) (fetch : fetchR P pc = some inst) :
    PAYLOAD + 4*pc.toNat + 4 ≤ DIGITS ∧
    readLE m (PAYLOAD + 4*pc.toNat) 4 = inst.encode := by
  obtain ⟨ws, read, words⟩ := Option.bind_eq_some_iff.mp dec
  unfold fetchR at fetch
  split at fetch
  · obtain ⟨w, hit, ok⟩ := mapped words fetch
    obtain ⟨len, value⟩ := (At.drop image 0x4000).read (loaded (·.drop 0x4000) read) hit
    refine ⟨?_, ?_⟩
    · rw [List.length_drop] at len
      unfold PAYLOAD
      unfold Fits at fit
      omega
    · dsimp only [NativeDecode.decode] at ok
      split at ok
      · rename_i enc; cases ok; exact value.trans enc.symm
      · cases ok
  · cases fetch

private theorem packed_length (ws : List Nat) : (words32 ws).length = 4 * ws.length := by
  induction ws with
  | nil => rfl
  | cons x xs ih =>
    change (le x 4 ++ words32 xs).length = _
    rw [List.length_append, show (le x 4).length = 4 from rfl, ih, List.length_cons]
    omega

theorem image_fits {xs : List RInstr} (size : xs.length * 4 ≤ 0xec000) :
    Fits (compilerImage xs).data.toList := by
  have h := NativeLoader.compiler_payload xs size
  dsimp only [NativeLoader.load] at h
  split at h
  · rw [Option.map_some, Option.some.injEq] at h
    have len := congrArg List.length h
    rw [List.length_drop, packed_length, List.length_map] at len
    unfold Fits DIGITS
    dsimp only at len
    omega
  · cases h

end FormLang.Stage2.NativeTrapRun
