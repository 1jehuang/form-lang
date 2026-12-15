import FormLang.Architecture.ServiceResidentWitnessElf
import FormLang.Architecture.ServicePilotLiveDecode
import FormLang.Architecture.ServicePilotFrameMachine
import FormLang.Architecture.ServicePilotProbeSetup

/-! Transport only the table, guest text and probe observations. Neither the
complete files nor the results of loading them are assumed equal. -/
namespace FormLang.Architecture.ServiceResidentWitnessElf.Common
open Backend.X64 Sys.KBootPages
open BootByteWalk (Bytes readLE word)
open ServicePilotLoadedRun (load segments decode installed pilot_segments layout)
open ServicePilotWitnessElf (pilot pilotView pilot_pages pilot_size)
open ServicePilotFrameMachine (Source)
open ServicePilotLiveDecode (Text)

private theorem transfer {b c : ByteArray} {x : XSt} (hb : accept b) (hc : accept c)
    (h : Source b x) : Source c x := by
  simp only [accept, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hb hc
  constructor
  · intro t l hl i hi
    rw [checked hc.1 t l hl i hi, ← checked hb.1 t l hl i hi]
    exact h.entries t l hl i hi
  · rw [h.root, hb.2 .a (by simp), hc.2 .a (by simp)]

theorem source {x : XSt} : Source resident x ↔ Source pilot x :=
  let hr := (ServiceResidentPages.checked resident_pages).2.1
  ⟨transfer hr pilot_pages, transfer pilot_pages hr⟩

theorem guest : resident.extract 0x19000 0x191a2 = pilot.extract 0x19000 0x191a2 := by
  rw [residentView.extract, pilotView.extract]
  apply congrArg (fun xs : List UInt8 => ByteArray.mk xs.toArray)
  decide +kernel

private theorem segment_map : segments resident =
    [⟨0x1000,0x100000,0x7d8,0x7d8⟩, ⟨0x2000,0x101000,0x16000,0x1c1f0⟩,
     ⟨0x18000,0x11e000,0xcef,0xcef⟩, ⟨0x19000,0x200000,0x1a2,0x1a2⟩] := by
  delta segments decode
  simp only [residentView.le]
  decide +kernel

private theorem index_slice (b : ByteArray) (start stop : Nat) (sz : stop ≤ b.size) (i : Nat) (hi : i < stop - start) :
    b[start+i]? = (b.extract start stop)[i]? := by
  have bound : i < (b.extract start stop).size := by rw [ByteArray.size_extract]; omega
  simp only [getElem?_pos b (start+i) (by omega), getElem?_pos (b.extract start stop) i bound]
  exact congrArg some (ByteArray.getElem_extract bound).symm

/-- Beyond the last segment both loaders leave the same arbitrary RAM in place. -/
theorem byte (ram : Bytes) (a : Nat) (lo : 0x200000 ≤ a) :
    load resident ram a = load pilot ram a := by
  simp only [load, segment_map, pilot_segments, layout, List.foldl_cons, List.foldl_nil, installed]
  by_cases hi : a < 0x2001a2
  · rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega),
      ite_eq_left (by omega), index_slice resident 0x19000 0x191a2 (by rw [resident_size]; decide) _ (by omega),
      index_slice pilot 0x19000 0x191a2 (by rw [pilot_size]; decide) _ (by omega), guest]
  · repeat' rw [ite_eq_right (by omega)]

private theorem read {m n : Bytes} (eq : ∀ a, 0x200000 ≤ a → m a = n a)
    (k a : Nat) (lo : 0x200000 ≤ a) : readLE m a k = readLE n a k := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih => rw [readLE, readLE, eq a lo, ih _ (by omega)]

theorem text (ram : Bytes) (x : XSt) : Text (load resident ram) x ↔ Text (load pilot ram) x := by
  unfold Text word
  exact ⟨fun h a lo hi => (h a lo hi).trans (read (byte ram) 8 a lo),
    fun h a lo hi => (h a lo hi).trans (read (byte ram) 8 a lo).symm⟩

/-- The operands of `ServicePilotProbeSetup.Sites` on the resident. Rebase
only the common XOR/JMP tail, excluding the different preceding code. -/
abbrev Sites : Prop :=
    let p := resident.extract 0x13a7 0x13d6
    let f := resident.extract 0x1405 0x140f
    [0x1003a7,0x1003b8,0x1003c9].map (fun pc =>
      let i := pc - 0x1003a7
      (le p i 4, le p (i+4) 4, le p (i+8) 4, le p (i+12) 1)) =
      [(0x2504c748,0x117000,6,0xe8),(0x2504c748,0x117000,32,0xe8),
       (0x2504c748,0x117000,129,0xe8)] ∧
    0x1003b8 + le p 13 4 = 0x100405 ∧ 0x1003c9 + le p 30 4 = 0x100405 ∧
    le f 0 8 = 0xc931d231f631ff31 ∧
    le f 8 1 = 0xeb ∧ 0x10040f + le f 9 1 = 0x10040f

theorem probe_sites : Sites := by
  unfold Sites
  simp only [residentView.extract]
  decide +kernel

#print axioms source
#print axioms text
#print axioms probe_sites

end FormLang.Architecture.ServiceResidentWitnessElf.Common
