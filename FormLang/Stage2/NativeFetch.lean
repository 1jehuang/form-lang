import FormLang.Stage2.NativeFetchBytes
import FormLang.Stage2.NativeFetchPC
import FormLang.Stage2.NativeLiveRun

/-! Fetching the ordinary scalar ELF, with no list of decoded instructions
provided to the executing machine. See `NativeFetchBytes` for the platform
preconditions. PC and retirement indices are those of `NativePhysical.RamRun`.
The terminating ECALL is fetched but not retired. -/
namespace FormLang.Stage2.NativeFetch
open Backend.Rv64 NativeBootstrap NativePhysical NativeTrapRun NativeBootStub

/-- Scalar success already excludes the virtual zero temporary. Consequently
the production image builder emits the same image used by `compilerImage`. -/
theorem production_image {C xs} (ok : lowerA C = .ok xs) (size : xs.length * 4 ≤ 0xec000) :
    image C = .ok (NativeElf.bootImage (xs.map RInstr.encode)) := by
  have normal := ordinary (admission (C := C) (k := 0) (rest := C) ok).1
  have words : Reloc.words C = .ok (xs.map RInstr.encode) := by
    rw [Reloc.words_eq, lower, lowerProgram, ite_eq_right (by simp [normal]), ok]
    rfl
  exact NativeElf.image_eq _ _ words (by rw [List.length_map]; unfold NativeElf.maxWords; omega)

/-- Feed the straight-line M-mode reset model words read directly from the
physical placement. Only the number of words comes from the stub layout. -/
def coldStart (text : List Nat) (m : Bytes) (counter : Nat) : Option State :=
  NativeBootStub.run ((List.range (boot (RAM + 0x800)).length).map fun i =>
    readLE m (RAM + 4*i) 4) (reset (cold text) counter)

/-- Readback gives exactly the boot computation used by the trap interface,
so a caller may keep an already chosen boot witness. -/
theorem cold_start_eq {file m} (image : Resident file m)
    (bootRead : bootWords file = some (boot (RAM + 0x800))) (text : List Nat) (counter : Nat) :
    coldStart text m counter = NativeBootStub.run (boot (RAM + 0x800))
      (reset (cold text) counter) := by
  have words : ((List.range (boot (RAM + 0x800)).length).map fun i =>
      readLE m (RAM + 4*i) 4) = boot (RAM + 0x800) := by
    apply List.ext_getElem
    · rw [List.length_map, List.length_range]
    · intro i _ hi
      rw [List.getElem_map, List.getElem_range]
      exact image.boot_word bootRead (List.getElem?_eq_getElem hi)
  rw [coldStart, words]

theorem cold_start {file m} (image : Resident file m)
    (bootRead : bootWords file = some (boot (RAM + 0x800))) (text : List Nat) (counter : Nat) :
    ∃ t, coldStart text m counter = some t ∧ NativeBootStub.Ready (cold text) t := by
  rw [cold_start_eq image bootRead]
  exact boot_correct _ _

/-- All four translations and the exact encoding are available at the end
of *every* prefix, before knowing whether another instruction can retire.
This includes the empty program, loops, and PCs inside an expansion. -/
theorem prefix_fetched {C xs s t m u q v b n} (ok : lowerA C = .ok xs)
    (size : xs.length * 4 ≤ 0xec000) (ready : NativeBootStub.Ready s t)
    (image : Resident (compilerImage xs).data.toList m)
    (path : RamRun (xs.map NativeDecode.canonical) 0 u m q v b n) :
    ∃ i, fetchR (xs.map NativeDecode.canonical) q = some i ∧ Fetched t b q i := by
  obtain ⟨i, hit⟩ := ((Inside.zero C).prefix ok path).hit ok
  exact ⟨i, hit, after_prefix ready image (image_fits size) (reload_tables xs size)
    (decode_image ok size) path hit⟩

/-- Agreement is proved, not postulated, for *all* in-image PCs, even those
skipped by the current execution. -/
theorem fetch_eq {C xs s t m pc} (ok : lowerA C = .ok xs) (size : xs.length * 4 ≤ 0xec000)
    (ready : NativeBootStub.Ready s t) (image : Resident (compilerImage xs).data.toList m)
    (inside : Inside C pc) : fetch t m pc = fetchR (xs.map NativeDecode.canonical) pc := by
  obtain ⟨_, hit⟩ := inside.hit ok
  exact (fetched ready image (image_fits size) (reload_tables xs size)
    (decode_image ok size) hit).decoded.trans hit.symm

/-- At each step use the same current physical RAM for instruction bytes,
page-table loads and the data operation. The boot state supplies the stable
entry PC and CSR configuration, not the executing registers. -/
inductive Run (t : State) : Int → RSt → Bytes → Int → RSt → Bytes → Nat → Prop where
  | refl {pc u m} : Run t pc u m pc u m 0
  | step {pc u m i q v b endPC w c n} : fetch t m pc = some i → next i pc u = some q →
      NativeLive.Exec t i u m v b → Run t q v b endPC w c n → Run t pc u m endPC w c (n+1)

def Halt (t : State) (u : RSt) (m : Bytes) (q : Int) (v : RSt) (b : Bytes) (n : Nat) : Prop :=
  Run t 0 u m q v b n ∧ fetch t b q = some .ecall

/-- General readback direction. Each step recovers its instruction from RAM,
then the one-step frame transports the image to the next physical memory. -/
theorem of_ram {file P s t pc u m q v b n} (ready : NativeBootStub.Ready s t)
    (image : Resident file m) (fit : Fits file)
    (tables : tableWords file = some (pageTables.toList.flatMap fun x => [x, 0]))
    (dec : decodePayload file = some P) (path : RamRun P pc u m q v b n) :
    Run t pc u m q v b n := by
  induction path with
  | refl => exact .refl
  | step hit advance op _ ih =>
    exact .step (fetched ready image fit tables dec hit).decoded advance
      ((NativeLive.exec_iff image tables ready).mpr op)
      (ih (image.payload fit (.step hit advance op .refl)))

theorem of_halt {file s t u m q v b n} (ready : NativeBootStub.Ready s t)
    (image : Resident file m) (fit : Fits file)
    (tables : tableWords file = some (pageTables.toList.flatMap fun x => [x, 0]))
    (halt : RamHalt file u m q v b n) : Halt t u m q v b n := by
  obtain ⟨_, dec, path, stop⟩ := halt
  exact ⟨of_ram ready image fit tables dec path,
    (after_prefix ready image fit tables dec path stop).decoded⟩

/-- Reflection cannot silently read code after the ELF or before the entry:
every branch and jump in a successful ordinary lowering stays in the image. -/
theorem Run.to_ram {C xs s t pc u m q v b n} (path : Run t pc u m q v b n)
    (ok : lowerA C = .ok xs) (size : xs.length * 4 ≤ 0xec000)
    (ready : NativeBootStub.Ready s t) (image : Resident (compilerImage xs).data.toList m)
    (inside : Inside C pc) : RamRun (xs.map NativeDecode.canonical) pc u m q v b n := by
  induction path with
  | refl => exact .refl
  | step hit advance op _ ih =>
    rw [fetch_eq ok size ready image inside] at hit
    have tables := reload_tables xs size
    exact .step hit advance ((NativeLive.exec_iff image tables ready).mp op)
      (ih (NativeLive.exec_resident image (image_fits size) tables ready op)
        (next_inside ok hit advance))

/-- Exact correspondence of arbitrary prefixes, not just terminating runs. -/
theorem run_iff {C xs s t u m q v b n} (ok : lowerA C = .ok xs) (size : xs.length * 4 ≤ 0xec000)
    (ready : NativeBootStub.Ready s t) (image : Resident (compilerImage xs).data.toList m) :
    Run t 0 u m q v b n ↔ RamRun (xs.map NativeDecode.canonical) 0 u m q v b n :=
  ⟨fun path => path.to_ram ok size ready image (Inside.zero C),
    of_ram ready image (image_fits size) (reload_tables xs size) (decode_image ok size)⟩

/-- Inspect any numbered transition of the live trace. Both walks use `c`,
the physical result of exactly `k` retirements. The next fetch will use `d`,
the result of this very instruction's data effects. -/
theorem Run.at_step {C xs s t u m q v b n} (path : Run t 0 u m q v b n)
    (ok : lowerA C = .ok xs) (size : xs.length * 4 ≤ 0xec000)
    (ready : NativeBootStub.Ready s t) (image : Resident (compilerImage xs).data.toList m)
    {k : Nat} (lt : k < n) :
    ∃ x r c i y w d, Run t 0 u m x r c k ∧ fetchR (xs.map NativeDecode.canonical) x = some i ∧
      Fetched t c x i ∧ next i x r = some y ∧ NativeLive.Exec t i r c w d ∧
      Run t y w d q v b (n-(k+1)) ∧ NativeLive.Intact t (compilerImage xs).data.toList m c ∧
      NativeLive.Intact t (compilerImage xs).data.toList m d := by
  have fit := image_fits size
  have tables := reload_tables xs size
  have dec := decode_image ok size
  have ram := (run_iff ok size ready image).mp path
  obtain ⟨_, _, _, _, _, _, _, pre, hit, branch, _, op, rest, before, after⟩ :=
    (NativeLive.throughout image fit tables ready ram).step k lt
  exact ⟨_, _, _, _, _, _, _, of_ram ready image fit tables dec pre, hit,
    fetched ready before.resident fit tables dec hit, branch, op,
    of_ram ready after.resident fit tables dec rest, before, after⟩

theorem halt_iff {C xs s t u m q v b n} (ok : lowerA C = .ok xs) (size : xs.length * 4 ≤ 0xec000)
    (ready : NativeBootStub.Ready s t) (image : Resident (compilerImage xs).data.toList m) :
    Halt t u m q v b n ↔ RamHalt (compilerImage xs).data.toList u m q v b n := by
  refine ⟨?_, of_halt ready image (image_fits size) (reload_tables xs size)⟩
  rintro ⟨path, stop⟩
  have ram := (run_iff ok size ready image).mp path
  have eq := fetch_eq ok size ready (image.payload (image_fits size) ram)
    ((Inside.zero C).prefix ok ram)
  exact ⟨_, decode_image ok size, ram, eq.symm.trans stop⟩

/-- A single reset witness works for every prefix, register file and RAM
result, including every stopping observation. The left sides of `runs` and
`halts` take no file, instruction list or assumed decoded output. -/
structure Installed (xs : List RInstr) (file : Artifact.Bytes) (text : List Nat)
    (m : Bytes) (counter : Nat) (t : State) : Prop where
  start : coldStart text m counter = some t
  ready : NativeBootStub.Ready (cold text) t
  entry : t.cpu = initialTarget text
  runs : ∀ {q v b n}, Run t 0 t.cpu m q v b n ↔
    RamRun (xs.map NativeDecode.canonical) 0 (initialTarget text) m q v b n
  instructions : ∀ {q v b n}, Run t 0 t.cpu m q v b n →
    ∃ i, fetchR (xs.map NativeDecode.canonical) q = some i ∧ Fetched t b q i
  halts : ∀ {q v b n}, Halt t t.cpu m q v b n ↔ RamHalt file (initialTarget text) m q v b n

theorem Installed.ecall {xs file text m counter t q v b n}
    (h : Installed xs file text m counter t) (halt : Halt t t.cpu m q v b n) :
    Fetched t b q .ecall := by
  obtain ⟨_, _, read⟩ := h.instructions halt.1
  cases Option.some.inj (read.decoded.symm.trans halt.2)
  exact read

/-- Place the actual output of `Rv64.image` on arbitrary surrounding bytes,
execute the resident boot words and use that very SATP and RAM for all live
fetches. No premise about data initialization, progress or termination. -/
theorem production {C xs} (ok : lowerA C = .ok xs) (size : xs.length * 4 ≤ 0xec000)
    (text : List Nat) (m : Bytes) (counter : Nat) :
    ∃ img t, image C = .ok img ∧
      let file := (elf img).data.toList
      Installed xs file text (place file m) counter t := by
  let file := (compilerImage xs).data.toList
  have resident := placed file m
  obtain ⟨t, start, ready⟩ := cold_start resident (reload_boot xs size) text counter
  refine ⟨_, t, production_image ok size, ?_⟩
  change Installed xs file text (place file m) counter t
  refine ⟨start, ready, ready.entry, ?_, ?_, ?_⟩
  · intro q v b n
    rw [ready.entry]
    exact run_iff ok size ready resident
  · intro q v b n path
    exact prefix_fetched ok size ready resident ((run_iff ok size ready resident).mp path)
  · intro q v b n
    rw [ready.entry]
    exact halt_iff ok size ready resident

/-- Replace the flags byte of the production code PTE, 0xcf, by 0xc7. -/
def withoutX (m : Bytes) : Bytes := fun a => if a = ROOT + 8*2 then 0xc7 else m a

private theorem withoutX_frame {m : Bytes} {p : Nat} (lo : ROOT + 8*2 < p) (n : Nat) :
    readLE (withoutX m) p n = readLE m p n := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    have same : withoutX m p = m p := ite_eq_right (Nat.ne_of_gt lo)
    rw [readLE, readLE, same, ih (by omega)]

private theorem nx_at_entry {s t m} (ready : NativeBootStub.Ready s t)
    (actual : readLE m (ROOT + 8*2) 8 = pteLeafRWX RAM) :
    fetch t (withoutX m) 0 = none := by
  have pte : readLE (withoutX m) (ROOT + 8*2) 8 = pteLeafRW RAM := by
    rw [readLE, show pteLeafRWX RAM = 0xcf + 256*0x200000 by decide] at actual
    have low : (withoutX m (ROOT + 8*2)).toNat = 0xc7 := by simp [withoutX]
    rw [readLE, low, withoutX_frame (by omega),
      show pteLeafRW RAM = 0xc7 + 256*0x200000 by decide]
    have := (m (ROOT + 8*2)).toNat_lt
    omega
  have slot : NativeLive.entry (withoutX m) ROOT 2 = some (pteLeafRW RAM) := by
    rw [NativeLive.entry, pte]; decide
  have denied : translate t (withoutX m) t.pc = none := by
    unfold translate
    split
    · simp only [ready.pc, NativeLive.boot_root ready,
        show PAYLOAD / 0x40000000 % 512 = 2 by decide, slot, Option.bind_eq_bind, Option.bind_some]
      rfl
    · rfl
  unfold fetch word
  dsimp only [Int.toNat_zero, Nat.mul_zero, Nat.add_zero]
  split
  · rw [read, denied]; rfl
  · rfl

/-- Regression at both boundaries: the empty program fetches ECALL without
retiring a payload instruction. Clearing X in its installed PTE preserves
the physical ECALL word but prevents the very same fetch. This perturbation
is external to `Run`, not an allowed scalar store. -/
theorem execute_bit (text : List Nat) (m : Bytes) (counter : Nat) :
    let b := place (compilerImage [.ecall]).data.toList m
    let nx := withoutX b
    ∃ t, coldStart text b counter = some t ∧ NativeBootStub.Ready (cold text) t ∧
      Halt t t.cpu b 0 t.cpu b 0 ∧ Fetched t b 0 .ecall ∧
      readLE nx PAYLOAD 4 = ecall ∧ fetch t nx 0 = none := by
  intro b nx
  have ok : lowerA [] = .ok [.ecall] := rfl
  have size : [RInstr.ecall].length * 4 ≤ 0xec000 := by decide
  have resident : Resident (compilerImage [.ecall]).data.toList b := placed _ _
  obtain ⟨t, start, ready⟩ := cold_start resident (reload_boot _ size) text counter
  have first : Fetched t b 0 .ecall :=
    fetched ready resident (image_fits size) (reload_tables _ size) (decode_image ok size) rfl
  have pte := NativeLive.code_pte resident (reload_tables _ size)
  refine ⟨t, start, ready, ⟨.refl, first.decoded⟩, first, ?_, nx_at_entry ready pte⟩
  have physical := first.physical
  rw [ready.pc] at physical
  exact (withoutX_frame (m := b) (p := PAYLOAD) (by decide) 4).trans physical

end FormLang.Stage2.NativeFetch
