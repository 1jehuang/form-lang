import FormLang.Stage2.ProofUnpackCommand

/-! One reached payload command from the verified image. The descriptor,
close, measured scratch bytes, one physical cell per byte at the destination
and the repacking of those cells all describe the same snapshot. No clean
padding or word alignment of the file length is required. -/
namespace FormLang.Stage2.ProofInbox.ReadPort
open Backend.X64 (XSt)
open Artifact (Bytes codes)
open LinuxPort (addr)
open LinuxPack (Returns image ramWords)

/-- The trace stops at RET. `result` ties the source read to this very
execution. `words` and `packed` describe its measured physical RAM. -/
structure Unpacked (p : ReadPort) (file : Bytes) (d m : Nat) (g : Handoff) (u y z : XSt) : Prop where
  verified : LinuxSeed.verify file = true
  read : p.Execution d m u y
  guards : p.Guards u y
  nonempty : p.size ≠ 0
  access : g.Access p d
  run : Returns (image file) (g.prepare d p.size) z
  stable : LinuxPack.Stable (g.prepare d p.size) z
  closed : p.payload y = p.contents
  result : p.result u y = some (ramWords g.layout z d p.size)
  words : ramWords g.layout z d p.size = codes p.contents
  packed : HostPacking.pack 1 (ramWords g.layout z d p.size) = some p.contents

variable {file : Bytes} {p : ReadPort} {d m : Nat} {g : Handoff} {u y z : XSt}

private theorem Regular.codes (reg : p.Regular) :
    HostPacking.unpack 1 p.contents p.size = Artifact.codes p.contents := by
  rw [← reg.stable,HostPath.unpack_codes]

/-- Use the actual post-close prefix, then identify the measured-window
and `inputResult` executions by determinism, not equality of expected lists. -/
theorem Execution.unpack (ran : p.Execution d m u y) (seed : LinuxSeed.verify file = true)
    (ok : p.Guards u y) (nz : p.size ≠ 0) (access : g.Access p d) :
    ∃ z, p.Unpacked file d m g u y z := by
  have site := access.site ran
  have gap := access.gap ran
  obtain ⟨z,ret,st,result⟩ := LinuxPack.unpack_input (after := p.after) seed ran.span site
    ok.1 ok.2 gap
  obtain ⟨_,_,closed⟩ := ran.delivered result
  obtain ⟨_,other,_,words,packed⟩ := LinuxPack.unpack_window seed ran.span site
  cases ret.unique other
  have input := gap.trans closed
  rw [input,ran.regular.codes] at words
  rw [input] at packed
  exact ⟨z,seed,ran,ok,nz,access,ret,st,closed,result,words,packed⟩

/-- In particular a byte in a partially occupied final input word is
expanded in full, without incorporating any stale high bytes. -/
theorem Unpacked.cell (h : p.Unpacked file d m g u y z) (i : Nat) (lt : i < p.size) :
    z.m.mem (g.layout.phys (addr (d+i))) =
      (p.contents[i]'(by rw [h.read.regular.stable]; exact lt)).toNat := by
  have seen := congrArg (fun ws => ws[i]?) h.words
  simpa [ramWords,codes,
    List.getElem?_eq_getElem (show i < p.contents.length by rw [h.read.regular.stable]; exact lt),
    List.getElem?_range,lt] using seen

/-- Recover both cursor endpoints and the physical byte and word frames
for the same return. No locations outside the measured target are written. -/
theorem Unpacked.effect (h : p.Unpacked file d m g u y z) :
    LinuxPack.Cursor z (addr 10000000 + p.size) (addr d + 8*p.size) 0 ∧
    LinuxPack.Patch g.layout (g.prepare d p.size) z (addr d) (LinuxPack.wire 8 (codes p.contents)) := by
  have site := h.access.site h.read
  have buf : LinuxPack.Buffers g.layout (g.prepare d p.size) (addr 10000000) (addr d)
      p.contents.length (8*p.size) := by
    rw [h.read.regular.stable]
    exact ⟨site.src,site.dst,.inr (LinuxPack.measured_bounds h.read.span).2.2⟩
  have src : LinuxPack.Holds g.layout (g.prepare d p.size) (addr 10000000) p.contents := by
    rw [← (h.access.gap h.read).trans h.closed,LinuxFile.Window.octets,
      LinuxPack.window_words site.layout,← LinuxPack.wire]
    exact (LinuxPack.holds_ramWords _ _ _ _).take _
  obtain ⟨_,ret,_,cursor,patch⟩ := LinuxPack.unpack h.verified site.entry rfl
    (LinuxPack.measured_bounds h.read.span).2.1 (.inl rfl)
    (by simpa [LinuxPack.unpackRequest] using h.read.regular.stable) buf src
  cases h.run.unique ret
  rw [h.read.regular.stable] at cursor
  dsimp only [LinuxPack.unpackRequest] at patch
  rw [h.read.regular.codes] at patch
  exact ⟨cursor,patch⟩

/-- Even the stale suffix of the final private qword (or the extra probe
word of an aligned file) survives both the command setup and its execution.
This is a frame relative to the handoff, not to a prior kernel mapping. -/
theorem Unpacked.scratch (h : p.Unpacked file d m g u y z) :
    g.scratch.words z (p.size / 8) = g.scratch.words g.x (p.size / 8) := by
  apply List.map_congr_left
  intro i hi
  have index : i ≤ p.size / 8 := Nat.le_of_lt_succ (List.mem_range.mp hi)
  have room : p.size / 8 < 2000000 := (HostPacking.measure_room h.read.span).2
  have outside := g.scratch.apart i (Nat.lt_of_le_of_lt index room)
  unfold LinuxFile.Window.cell
  rw [h.effect.2.frame _ ?_,Handoff.prepare_frame outside]
  intro b _ bound eq
  rw [h.access.layout i index] at eq
  have same := g.layout.distinct (a := addr (10000000+i)) (b := b)
    (by rw [LinuxPack.addr_cell]; exact eq)
  rw [LinuxPack.addr_cell] at same
  rw [LinuxPack.wire_length,codes,List.length_map,h.read.regular.stable] at bound
  have high : addr d + 8*p.size ≤ addr 10000000 := (LinuxPack.measured_bounds h.read.span).2.2
  unfold Backend.X64.cell addr at same
  unfold addr at high bound
  omega

end FormLang.Stage2.ProofInbox.ReadPort
