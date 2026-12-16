import FormLang.Stage2.LinuxPackHost
import FormLang.Stage2.LinuxFileMemory

/-! At the `pack_data` cut in `bootstrap/files.form`, derive the physical
`LinuxFile.Window.Padded` contract used by the write and pread proofs.
Only the inclusive last scratch qword is assumed cleared on entry, as at
`narrow:`. Scratch addresses need agree with the command layout only on
the measured words. Preparing the command and preserving the private
window across subsequent caller work remain external obligations. -/
namespace FormLang.Stage2.LinuxPack
open Backend.X64 (XSt cell)
open LinuxPort (addr)
open LinuxFile (Window)
open HostPacking (Span)
open Artifact (Bytes)

variable {p : Layout} {x z : XSt} {f data size width base last : Nat} {s : Span}
  {w : Window f 10000000} {file bs : Bytes}

def packRequest (data width : Nat) (s : Span) : Request :=
  ⟨.pack,10000000,data,s.count,width⟩

def unpackRequest (data width : Nat) (s : Span) : Request :=
  ⟨.unpack,data,10000000,s.count,width⟩

/-- The launcher checks `count` *words* even at the narrow endpoint.
The private byte buffer need not actually map that many qwords. -/
theorem measured_bounds (span : HostPacking.measure data size width = some s) :
    (packRequest data width s).Bounds ∧ (unpackRequest data width s).Bounds ∧
    addr data + 8*s.count ≤ addr 10000000 := by
  obtain ⟨_,_,_,hi,room,_,_⟩ := HostPacking.measure_exact.mp span
  simp only [Request.Bounds,packRequest,unpackRequest,LinuxSeed.hostWords,addr]
  omega

theorem window_words {w : Window f base}
    (layout : ∀ i ≤ last, w.phys (addr (base+i)) = p.phys (addr (base+i))) (x : XSt) :
    w.words x last = ramWords p x base (last+1) := by
  apply List.map_congr_left
  intro i hi
  rw [List.mem_range] at hi
  rw [Window.cell,layout i (by omega)]

/-- The byte frame on the partial last word matters. A frame only on
untouched physical cells would not suffice for this step. -/
private theorem padding (atEnd : last = bs.length / 8)
    (zero : x.m.mem (p.phys (addr (base+last))) = 0)
    (patch : Patch p x z (addr base) bs) : Holds p z (addr base) (HostPacking.pad bs) := by
  refine Holds.append.mpr ⟨patch.wrote,patch.keeps ?_ (.inr (Nat.le_refl _))⟩
  intro i b h
  obtain ⟨hi,eq⟩ := List.getElem?_eq_some_iff.mp h
  rw [List.getElem_replicate] at eq
  rw [List.length_replicate] at hi
  have word : cell (addr base + bs.length + i) = addr (base+last) := by
    unfold cell addr; omega
  rw [byte,word,zero,← eq]
  simp [digit,Isa.getB]

/-- A zeroed endpoint plus a precise byte patch proves the entire physical
padding assertion, including the extra word for aligned or empty payloads. -/
theorem Patch.padded {w : Window f base} (patch : Patch p x z (addr base) bs)
    (atEnd : last = bs.length / 8)
    (layout : ∀ i ≤ last, w.phys (addr (base+i)) = p.phys (addr (base+i)))
    (fits : ∀ i ≤ last, w.cell x i < 2^64) (zero : w.cell x last = 0) :
    w.Padded z last bs := by
  rw [Window.cell,layout last (Nat.le_refl _)] at zero
  refine HostPacking.pack_exact.mpr ⟨by decide,?_,?_⟩
  · intro v hv
    obtain ⟨i,mem,rfl⟩ := List.mem_map.mp hv
    rw [List.mem_range] at mem
    exact patch.fits _ (fits i (by omega))
  · rw [window_words layout,← wire]
    exact (padding atEnd zero patch).unique (holds_ramWords p z base (last+1))
      (by rw [HostPacking.pad_length,wire_length,ramWords_length,atEnd])

structure PackSite (p : Layout) (w : Window f 10000000) (x : XSt)
    (data size width : Nat) (s : Span) : Prop where
  entry : Entry f (packRequest data width s) x
  src : Mapped p x (addr data) (8*s.count) false
  dst : Mapped p x (addr 10000000) size true
  layout : ∀ i ≤ s.last, w.phys (addr (10000000+i)) = p.phys (addr (10000000+i))
  fits : ∀ i ≤ s.last, w.cell x i < 2^64
  zero : w.cell x s.last = 0

theorem PackSite.buffers (site : PackSite p w x data size width s)
    (span : HostPacking.measure data size width = some s) :
    Buffers p x (addr data) (addr 10000000) (8*s.count) (width*s.count) := by
  rw [← (HostPacking.measure_exact.mp span).2.2.2.2.2.1]
  exact ⟨site.src,site.dst,.inl (measured_bounds span).2.2⟩

theorem pack_window (seed : LinuxSeed.verify file = true)
    (span : HostPacking.measure data bs.length width = some s)
    (site : PackSite p w x data bs.length width s)
    (packed : HostPacking.pack width (ramWords p x data s.count) = some bs) :
    ∃ z, Returns (image file) x z ∧ Stable x z ∧ w.Padded z s.last bs := by
  obtain ⟨z,run,st,_,patch⟩ := pack seed site.entry rfl (measured_bounds span).1
    (site.buffers span) packed
  have last := (HostPacking.measure_exact.mp span).2.2.2.2.2.2
  exact ⟨z,run,st,patch.padded last site.layout site.fits site.zero⟩

/-- Transport to any reached RET, not just an existentially chosen run. -/
theorem pack_window_stable (seed : LinuxSeed.verify file = true)
    (span : HostPacking.measure data bs.length width = some s)
    (site : PackSite p w x data bs.length width s)
    (packed : HostPacking.pack width (ramWords p x data s.count) = some bs)
    (run : Returns (image file) x z) : Stable x z ∧ w.Padded z s.last bs := by
  obtain ⟨_,ret,stable,padded⟩ := pack_window seed span site packed
  rw [run.unique ret]
  exact ⟨stable,padded⟩

theorem pack_window_of_return (seed : LinuxSeed.verify file = true)
    (span : HostPacking.measure data bs.length width = some s)
    (site : PackSite p w x data bs.length width s)
    (packed : HostPacking.pack width (ramWords p x data s.count) = some bs)
    (run : Returns (image file) x z) : w.Padded z s.last bs :=
  (pack_window_stable seed span site packed run).2

/-- `files.form` actually skips command 5 for a zero count. No command
registers, payload translations or RAM data are needed in this case. -/
theorem pack_window_empty (span : HostPacking.measure data size width = some s)
    (empty : s.count = 0) (zero : w.cell x s.last = 0) : size = 0 ∧ w.Padded x s.last [] := by
  obtain ⟨_,_,_,_,_,len,last⟩ := HostPacking.measure_exact.mp span
  rw [empty,Nat.mul_zero] at len
  rw [len] at last
  rw [last] at zero ⊢
  refine ⟨len,?_⟩
  change HostPacking.pack 8 [w.cell x 0] = _
  rw [zero]; rfl

end FormLang.Stage2.LinuxPack
