import FormLang.Machine.VectorCheck

namespace FormLang.Machine.VectorBoot
open Stage2 Backend.Rv64 Stage2.NativeBootstrap Stage2.NativeTrapRun Stage2.ProofVector
open Stage2.ProofVector.Boot Simd.VectorMixed

private def elfPrefix (n : Nat) : List UInt8 :=
  let header := [0x7f, 0x45, 0x4c, 0x46, 2, 1, 1, 0].map (·.toUInt8) ++ le 0 8 ++
    le 2 2 ++ le 0xf3 2 ++ le 1 4 ++ le RAM 8 ++ le 64 8 ++ le 0 8 ++ le 0 4 ++
    le 64 2 ++ le 56 2 ++ le 1 2 ++ le 64 2 ++ le 0 2 ++ le 0 2
  let ph := le 1 4 ++ le 7 4 ++ le 4096 8 ++ le RAM 8 ++ le RAM 8 ++ le n 8 ++ le n 8 ++
    le 4096 8
  header ++ ph ++ List.replicate (4096 - 64 - 56) 0

private theorem elfPrefix_length (n : Nat) : (elfPrefix n).length = 4096 := by
  simp only [elfPrefix, List.length_append, le, List.length_map, List.length_range,
    List.length_replicate]
  rfl

private theorem elf_bytes (img : ByteArray) : (elf img).data.toList =
    elfPrefix img.size ++ img.data.toList := by
  unfold elf
  simp only [ByteArray.data_append, Array.toList_append]
  rfl

private theorem slice {a b : Artifact.Bytes} (same : a.take 0x4000 = b.take 0x4000)
    (off n : Nat) (room : off + n ≤ 0x4000) :
    (a.drop off).take n = (b.drop off).take n := by
  have h := congrArg (List.take n) (congrArg (List.drop off) same)
  rw [List.drop_take, List.drop_take, List.take_take, List.take_take,
    Nat.min_eq_left (by omega)] at h
  exact h

private theorem words_length (ws : List Nat) : (words32 ws).length = ws.length * 4 := by
  induction ws with
  | nil => rfl
  | cons x xs ih =>
    unfold words32 at *
    rw [List.flatMap_cons, List.length_append, ih, List.length_cons, Nat.succ_mul,
      show (le x 4).length = 4 from rfl, Nat.add_comm]

private theorem fixedPrefix (ws : List Nat) :
    (NativeElf.bootImage []).data.toList.take 0x4000 =
    (NativeElf.bootImage ws).data.toList.take 0x4000 := by
  have len : (NativeElf.bootImage []).data.toList.length = 0x4000 := by
    unfold NativeElf.bootImage
    simp only [List.append_nil]
    rw [words_length]
    let read (m : Nat → Nat) (p n : Nat) := (List.range n).map fun i => m (p+i)
    have length (m : Nat → Nat) (p n : Nat) : (read m p n).length = n := by
      unfold read
      rw [List.length_map, List.length_range]
    exact congrArg (· * 4) (length _ _ 4096)

  have eq : (NativeElf.bootImage ws).data.toList =
      (NativeElf.bootImage []).data.toList ++ words32 ws := by
    simp only [NativeElf.bootImage,List.toList_toArray,List.append_nil,words32,List.flatMap_append]
  rw [eq,List.take_left' len, List.take_of_length_le (Nat.le_of_eq len)]

private theorem transfer {a b x y : Artifact.Bytes}
    (old : NativeLoader.load a = some ⟨RAM,RAM,x⟩)
    (new : NativeLoader.load b = some ⟨RAM,RAM,y⟩)
    (pre : x.take 0x4000 = y.take 0x4000) (drop : b.drop 4096 = y) (fit : Fits b)
    (stub : bootWords a = some (boot (RAM+0x800))) (monitor : handlerWords a = some handler)
    (tables : tableWords a = some (pageTables.toList.flatMap fun x => [x,0])) : Image b := by
  obtain ⟨_,_,_,bootRoom,handlerRoom,_⟩ := addresses
  have bootBound := Nat.le_of_add_le_add_left bootRoom
  have handlerBound : 0x800 + 4 * handler.length ≤ 0x1000 :=
    Nat.le_of_add_le_add_left (Nat.le_trans
      (Nat.le_of_eq (Nat.add_assoc RAM 0x800 (4 * handler.length)).symm) handlerRoom)
  refine ⟨by rw [drop]; exact new,fit,?_,?_,?_⟩
  · have same := slice pre 0 (4 * (boot (RAM + 0x800)).length)
      (by rw [Nat.zero_add]; exact Nat.le_trans bootBound (by decide))
    rw [List.drop_zero,List.drop_zero] at same
    simpa only [bootWords,old,new,Option.map_some,Option.bind_some,same] using stub
  · have same := slice pre 0x800 (4 * handler.length) (Nat.le_trans handlerBound (by decide))
    simpa only [handlerWords,old,new,Option.map_some,Option.bind_some,same] using monitor
  · have same := slice pre 0x1000 0x3000 (by decide)
    simpa only [tableWords,old,new,Option.map_some,Option.bind_some,same] using tables

private theorem sizeBound {file : Artifact.Bytes} {img : ByteArray} (fit : Fits file) (drop : file.drop 4096 = img.data.toList) : img.size < 2^64 := by
  unfold Fits DIGITS at fit
  simp only [drop, Array.length_toList] at fit
  change img.data.size < 2^64
  omega

private theorem mixedImage (P : List RInstr) (size : P.length * 4 ≤ 0xec000) (img : ByteArray) (pre : (NativeElf.bootImage (P.map RInstr.encode)).data.toList.take 0x4000 = img.data.toList.take 0x4000) (fit : Fits (elf img).data.toList) :
    Image (elf img).data.toList := by
  have drop : (elf img).data.toList.drop 4096 =
      img.data.toList := by
    rw [elf_bytes,List.drop_left' (elfPrefix_length img.size)]
  have new := NativeLoader.load_elf img (sizeBound fit drop)
  have old := NativeLoader.load_compilerImage P size

  have stub := reload_boot P size
  have monitor := reload_handler P size
  have tables := reload_tables P size
  exact transfer old new pre drop fit stub monitor tables

theorem checkedImage {rows file : ByteArray} (ok : VectorCheck.check rows file = true)
    (fit : Fits file.data.toList) : Image file.data.toList := by
  obtain ⟨p,_,raw,_,_,eq,_⟩ := VectorCheck.sound ok
  rw [← eq] at fit ⊢
  exact mixedImage [] (by decide) _ (fixedPrefix _) fit

/-- The checker does not test the monitor scratch boundary, so placement
requires Fits. The reset bytes, registers and initial vector state are arbitrary.
ECALL is fetched, not retired. Live transfer is forward for every prefix. -/
theorem cold {rows file : ByteArray} (ok : VectorCheck.check rows file = true)
    (fit : Fits file.data.toList) :
    let src := unpack 8 rows.data.toList
    ∃ p, VectorCheck.recover rows = some p ∧ ∀ d : Input, ∃ t,
      Start file.data.toList d t ∧ bytes t = place file.data.toList d.ram ∧
      ∀ e, (Entry e 0 (d.project t) ↔ Capable e d) ∧
      let step := native e (code file.data.toList (bytes t))
      (∀ i v n, Path step 0 (d.project t) i v n →
        ∃ u, Live.Prefix d t e i u n ∧ u.project d = v ∧ Resident file.data.toList u.ram) ∧
      (Capable e d → ScalarRAM src 0 d.source →
        (∀ out, (∃ n, Path (source src) 0 d.source p.length out n) ↔
          ∃ i u k w, Path step 0 (d.project t) i (u.project d) k ∧
            Live.Prefix d t e i u k ∧ fetch (code file.data.toList (bytes t)) i = some (.rv .ecall) ∧
            Live.Fetched t u.ram i w (.rv .ecall) ∧
            observe (u.project d) = out) ∧
        (Unbounded (source src) 0 d.source ↔ Unbounded step 0 (d.project t))) := by
  obtain ⟨p,_,_,hp,_,_,correct⟩ := VectorCheck.sound ok
  refine ⟨p,hp,?_⟩
  intro d
  obtain ⟨t,h⟩ := (checkedImage ok fit).start d
  refine ⟨t,h,h.memory,?_⟩
  intro e
  refine ⟨h.entry_iff e,?_,?_⟩
  · intro i v n path
    obtain ⟨u,run,same⟩ := Live.lift h path
    exact ⟨u,run,same,run.resident h h.resident⟩
  intro can safe
  have entry := (h.entry_iff e).mpr can
  rw [← h.observation] at safe
  rw [← h.observation,h.code_eq]
  refine ⟨?_,correct.unbounded_iff entry safe⟩
  intro out
  rw [correct.halt_iff entry safe]
  rw [← h.code_eq]
  constructor
  · rintro ⟨i,v,k,path,hit,obs⟩
    obtain ⟨u,run,rfl⟩ := Live.lift h path
    obtain ⟨w,f⟩ := Live.fetched h (run.resident h h.resident) hit
    exact ⟨i,u,k,w,path,run,hit,f,obs⟩
  · rintro ⟨i,u,k,w,path,run,hit,f,obs⟩
    exact ⟨i,_,k,path,hit,obs⟩

end FormLang.Machine.VectorBoot
