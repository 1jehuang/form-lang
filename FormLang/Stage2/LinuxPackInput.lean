import FormLang.Stage2.LinuxPackWindow
import FormLang.Stage2.LinuxFileRead

/-! From the actual post-close file bytes to the qwords of the caller's
RAM. Command 6 does not look at a padding or probe byte, including when
the payload ends on a word boundary. No assumption that the read or close
succeeded is needed for the command itself. The final bridge applies at
the source site's two passing guards, with an explicit caller gap. -/
namespace FormLang.Stage2.LinuxPack
open Backend.X64 (XSt)
open LinuxPort (addr)
open LinuxFile (Window)
open HostPacking (Span)
open Artifact (Bytes)

variable {p : Layout} {x z : XSt} {f data size width base n : Nat} {s : Span}
  {w : Window f 10000000} {file bs : Bytes} {ws : List Nat}

theorem Holds.take {a} (h : Holds p x a bs) (n : Nat) : Holds p x a (bs.take n) := by
  rw [← List.take_append_drop n bs] at h
  exact (Holds.append.mp h).1

/-- A byte patch for a list of full qwords determines the exact physical
values. `fits` rules out pre-existing bits above bit 63 in the Nat model. -/
theorem Patch.words (patch : Patch p x z (addr base) (wire 8 ws))
    (len : ws.length = n) (small : ∀ v ∈ ws, v < 2^64)
    (fits : ∀ i < n, x.m.mem (p.phys (addr (base+i))) < 2^64) :
    ramWords p z base n = ws := by
  have orig : HostPacking.pack 8 ws = some (wire 8 ws) :=
    HostPacking.pack_exact.mpr ⟨by decide,small,rfl⟩
  have copied : HostPacking.pack 8 (ramWords p z base n) = some (wire 8 ws) := by
    refine HostPacking.pack_exact.mpr ⟨by decide,?_,?_⟩
    · intro v hv
      obtain ⟨i,mem,rfl⟩ := List.mem_map.mp hv
      exact patch.fits _ (fits i (List.mem_range.mp mem))
    · rw [← wire]
      exact patch.wrote.unique (holds_ramWords p z base n) (by simp [len])
  have a := HostPacking.unpack_pack orig
  have b := HostPacking.unpack_pack copied
  rw [len] at a
  rw [ramWords_length] at b
  exact b.symm.trans a

structure UnpackSite (p : Layout) (w : Window f 10000000) (x : XSt)
    (data size width : Nat) (s : Span) : Prop where
  entry : Entry f (unpackRequest data width s) x
  src : Mapped p x (addr 10000000) size false
  dst : Mapped p x (addr data) (8*s.count) true
  layout : ∀ i ≤ s.last, w.phys (addr (10000000+i)) = p.phys (addr (10000000+i))
  fits : ∀ i < s.count, x.m.mem (p.phys (addr (data+i))) < 2^64

/-- No assumption on the contents of the private window. Repacking the
actual output RAM recovers exactly the measured input bytes. -/
theorem unpack_window (seed : LinuxSeed.verify file = true)
    (span : HostPacking.measure data size width = some s)
    (site : UnpackSite p w x data size width s) :
    ∃ z, Returns (image file) x z ∧ Stable x z ∧
      ramWords p z data s.count = HostPacking.unpack width ((w.octets x s.last).take size) s.count ∧
      HostPacking.pack width (ramWords p z data s.count) = some ((w.octets x s.last).take size) := by
  obtain ⟨_,hw,_,_,_,len,last⟩ := HostPacking.measure_exact.mp span
  let bs := (w.octets x s.last).take size
  have whole : bs.length = size := by
    apply List.length_take_of_le
    rw [Window.octets,window_words site.layout,← wire,wire_length,ramWords_length,last]
    omega
  have input : Holds p x (addr 10000000) bs := by
    unfold bs
    rw [Window.octets,window_words site.layout,← wire]
    exact (holds_ramWords p x 10000000 (s.last+1)).take size
  have bounds := measured_bounds span
  have buffers : Buffers p x (addr 10000000) (addr data) bs.length (8*s.count) := by
    rw [whole]; exact ⟨site.src,site.dst,.inr bounds.2.2⟩
  obtain ⟨z,run,st,_,patch⟩ := unpack seed site.entry rfl bounds.2.1 hw (whole.trans len) buffers input
  have packed := HostPacking.pack_unpack hw (whole.trans len)
  have words := patch.words (unpack_length ..) (fits64 hw (HostPacking.pack_exact.mp packed).2.1)
    site.fits
  refine ⟨z,run,st,words,?_⟩
  rw [show ramWords p z data s.count = HostPacking.unpack width bs s.count from words]
  exact packed

/-- At the successful guards, discharge the source-level unpack in
`inputResult` by the actual command. Only the measured prefix need survive
between close and command 6; the mappings and command frame may change. -/
theorem unpack_input {g h fd u y} {after : Window h 10000000}
    (seed : LinuxSeed.verify file = true) (span : HostPacking.measure data size width = some s)
    (site : UnpackSite p w x data size width s)
    (rd : LinuxFile.passes g u .input fd size = true)
    (cl : LinuxFile.passes h y .close fd size = true)
    (gap : (w.octets x s.last).take size = (after.octets y s.last).take size) :
    ∃ z, Returns (image file) x z ∧ Stable x z ∧
      LinuxFile.inputResult g h fd size width s u y after = some (ramWords p z data s.count) := by
  obtain ⟨z,run,st,words,_⟩ := unpack_window seed span site
  refine ⟨z,run,st,?_⟩
  rw [LinuxFile.inputResult,rd,cl,words,gap]; rfl

/-- On the actual zero-count path `files.form` skips command 6 entirely. -/
theorem unpack_input_empty {g h fd u y} {after : Window h 10000000}
    (span : HostPacking.measure data size width = some s) (empty : s.count = 0)
    (rd : LinuxFile.passes g u .input fd size = true)
    (cl : LinuxFile.passes h y .close fd size = true) :
    size = 0 ∧ LinuxFile.inputResult g h fd size width s u y after = some [] := by
  obtain ⟨_,_,_,_,_,len,_⟩ := HostPacking.measure_exact.mp span
  rw [empty,Nat.mul_zero] at len
  refine ⟨len,?_⟩
  rw [LinuxFile.inputResult,rd,cl,empty]; rfl

end FormLang.Stage2.LinuxPack
