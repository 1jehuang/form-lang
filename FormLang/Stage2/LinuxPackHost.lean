import FormLang.Stage2.LinuxPackLoop

/-! The command-5/6 contract for a source-verified seed. RAM words are
observations of physical memory, not extra inputs to execution. Bounds,
alignment, both cursors and the full byte effect are derived from the slot
loads, comparisons and loop. As in `LinuxPackMachine`, execution begins
at the command CALL target and stops at RET or the exit SYSCALL. -/
namespace FormLang.Stage2.LinuxPack
open Backend.X64 (XSt cell)
open LinuxPort (addr)
open LinuxSeed (hostWords)
open HostPacking (Width)
open Artifact (Bytes)

variable {p : Layout} {x y z : XSt} {q : Request} {f base n k i o : Nat}
  {file bs : Bytes} {ws : List Nat}

/-- Host RAM, indexed in qwords. `Layout.phys` takes a virtual byte address. -/
def ramWords (p : Layout) (x : XSt) (base count : Nat) : List Nat :=
  (List.range count).map fun i => x.m.mem (p.phys (addr (base+i)))

@[simp] theorem ramWords_length (p x base n) : (ramWords p x base n).length = n := by
  simp [ramWords]

theorem addr_aligned (base : Nat) : addr base % 8 = 0 := by unfold addr; omega

theorem addr_cell (base : Nat) : cell (addr base) = addr base := by
  rw [cell,addr_aligned,Nat.sub_zero]

theorem holds_ramWords (p x base n) : Holds p x (addr base) (wire 8 (ramWords p x base n)) := by
  induction n with
  | zero => exact Holds.nil p x (addr base)
  | succ n ih =>
    rw [ramWords,List.range_succ,List.map_append,← ramWords,wire_append,Holds.append,
      wire_length,ramWords_length,show addr base + 8*n = addr (base+n) by unfold addr; omega]
    have h := Holds.field p x (a := addr (base+n)) (k := 8) (by simp [addr_aligned])
    rw [addr_cell,addr_aligned,Isa.getB,Nat.pow_zero,Nat.div_one,le_low] at h
    simpa only [List.map_cons,List.map_nil,wire_cons,show wire 8 [] = [] from rfl,
      List.append_nil] using And.intro ih h

theorem Returns.unique {P} (h : Returns P x y) (g : Returns P x z) : y = z := by
  obtain ⟨_,run,ret⟩ := h
  obtain ⟨_,other,stop⟩ := g
  exact (run.unique other ret stop rfl rfl).2

/-- Rejected indices, spans and nonempty unsupported widths touch no
payload, so do not require even read access to the buffers. -/
theorem invalid (seed : LinuxSeed.verify file = true) (entry : Entry f q x) (bad : ¬q.Valid) :
    ∃ z, Rejects (image file) x z ∧ Dry x z := by
  rw [verified_image seed]
  exact guard_reject entry bad

/-- In contrast to `HostPacking.pack`, a zero-count command bypasses
*all* width checks. The bounds tests are still mandatory. -/
theorem empty (seed : LinuxSeed.verify file = true) (entry : Entry f q x) (bounds : q.Bounds)
    (zero : q.count = 0) : ∃ z, Returns (image file) x z ∧ Dry x z ∧ Ready q z := by
  rw [verified_image seed]
  exact zero_count entry bounds zero

theorem Request.pack_dims (cmd : q.dir = .pack) (hw : Width q.width) :
    q.loop.input = 8 ∧ q.loop.output = q.width := by
  rcases hw with h | h | h <;> rw [Request.loop,h,cmd] <;> exact ⟨rfl,rfl⟩

theorem Request.unpack_dims (cmd : q.dir = .unpack) (hw : Width q.width) :
    q.loop.input = q.width ∧ q.loop.output = 8 := by
  rcases hw with h | h | h <;> rw [Request.loop,h,cmd] <;> exact ⟨rfl,rfl⟩

private theorem geometry (hw : Width k) (ok : base + n ≤ hostWords) :
    addr base % k = 0 ∧ addr base + k*n < 2^64 := by
  unfold addr hostWords at *
  rcases hw with rfl | rfl | rfl <;> omega

/-- Enter the selected loop for any nonempty command. It is *not*
necessary that every value fit the destination. -/
theorem start_batch (entry : Entry f q x) (bounds : q.Bounds) (hw : Width q.width)
    (nz : q.count ≠ 0) (dims : q.loop.input = i ∧ q.loop.output = o)
    (buffers : Buffers p x (addr q.src) (addr q.dst) (i*q.count) (o*q.count))
    (len : ws.length = q.count) (fits : ∀ w ∈ ws, w < 256^i)
    (source : Holds p x (addr q.src) (wire i ws)) :
    ∃ y, Steps 0x180 x q.loop.first y ∧ Dry x y ∧ Batch p q.loop y (addr q.src) (addr q.dst) ws := by
  obtain ⟨y,steps,dry,r⟩ := guard_pass entry ⟨bounds,.inr hw⟩
  rw [Request.start,ite_eq_right nz] at steps
  obtain ⟨sa,sr⟩ := geometry q.loop.widths.1 bounds.2.2.2
  obtain ⟨da,dr⟩ := geometry q.loop.widths.2 bounds.2.2.1
  obtain ⟨rfl,rfl⟩ := dims
  refine ⟨y,steps,dry,⟨⟨r.df,r.src,r.dst,?_⟩,?_,sa,da,?_,?_,fits,source.congr dry.mem⟩⟩
  all_goals rw [len]
  · exact r.count
  · exact buffers.keep dry.toStable
  · exact sr
  · exact dr

private theorem transfer (seed : LinuxSeed.verify file = true) (entry : Entry f q x)
    (bounds : q.Bounds) (hw : Width q.width) (dims : q.loop.input = i ∧ q.loop.output = o)
    (buffers : Buffers p x (addr q.src) (addr q.dst) (i*q.count) (o*q.count))
    (len : ws.length = q.count) (fits : ∀ w ∈ ws, w < 256^i)
    (source : Holds p x (addr q.src) (wire i ws)) (ok : ∀ w ∈ ws, w < 256^o) :
    ∃ z, Returns (image file) x z ∧ Stable x z ∧
      Cursor z (addr q.src+i*q.count) (addr q.dst+o*q.count) 0 ∧
      Patch p x z (addr q.dst) (wire o ws) := by
  by_cases zero : q.count = 0
  · obtain ⟨z,run,dry,r⟩ := empty seed entry bounds zero
    rw [zero,Nat.mul_zero,Nat.mul_zero,Nat.add_zero,Nat.add_zero,
      List.length_eq_zero_iff.mp (len.trans zero)]
    exact ⟨z,run,dry.toStable,⟨r.df,r.src,r.dst,r.count.trans zero⟩,
      (Patch.empty p x _).after dry.mem⟩
  obtain ⟨_,start,dry,batch⟩ := start_batch entry bounds hw zero dims buffers len fits source
  obtain ⟨z,steps,st,c,patch⟩ := batch.finish (by rw [dims.2]; exact ok)
  rw [Loop.pc,len,ite_eq_right zero] at steps
  rw [len,dims.1,dims.2] at c
  rw [dims.2] at patch
  rw [verified_image seed]
  exact ⟨z,⟨_,start.trans steps,q.loop.ret⟩,dry.toStable.trans st,c,patch.before dry.mem⟩

theorem fits64 (hw : Width k) (fits : ∀ w ∈ ws, w < 256^k) : ∀ w ∈ ws, w < 2^64 := by
  intro w mem
  have h := fits w mem
  rcases hw with rfl | rfl | rfl <;> omega

/-- Command 5 from actual RAM. A successful `HostPacking.pack` supplies
the full-width source bound as well as the narrower destination bound. -/
theorem pack (seed : LinuxSeed.verify file = true) (entry : Entry f q x) (cmd : q.dir = .pack)
    (bounds : q.Bounds)
    (buffers : Buffers p x (addr q.src) (addr q.dst) (8*q.count) (q.width*q.count))
    (ok : HostPacking.pack q.width (ramWords p x q.src q.count) = some bs) :
    ∃ z, Returns (image file) x z ∧ Stable x z ∧
      Cursor z (addr q.src+8*q.count) (addr q.dst+bs.length) 0 ∧ Patch p x z (addr q.dst) bs := by
  obtain ⟨hw,fits,bytes⟩ := HostPacking.pack_exact.mp ok
  rw [HostPacking.pack_length ok,ramWords_length,bytes]
  exact transfer seed entry bounds hw (Request.pack_dims cmd hw) buffers (ramWords_length ..)
    (fits64 hw fits) (holds_ramWords p x q.src q.count) fits

theorem unpack_length (k n : Nat) (bs : Bytes) : (HostPacking.unpack k bs n).length = n := by
  induction n generalizing bs with
  | zero => rfl
  | succ n ih => rw [HostPacking.unpack,List.length_cons,ih]

/-- Command 6, with no constraint on bytes beyond the supplied prefix.
`Patch` records a full eight-byte store of each zero-extended value. -/
theorem unpack (seed : LinuxSeed.verify file = true) (entry : Entry f q x) (cmd : q.dir = .unpack)
    (bounds : q.Bounds) (hw : Width q.width) (len : bs.length = q.width*q.count)
    (buffers : Buffers p x (addr q.src) (addr q.dst) bs.length (8*q.count))
    (source : Holds p x (addr q.src) bs) :
    ∃ z, Returns (image file) x z ∧ Stable x z ∧
      Cursor z (addr q.src+bs.length) (addr q.dst+8*q.count) 0 ∧
      Patch p x z (addr q.dst) (wire 8 (HostPacking.unpack q.width bs q.count)) := by
  obtain ⟨_,fits,bytes⟩ := HostPacking.pack_exact.mp (HostPacking.pack_unpack hw len)
  rw [len] at buffers ⊢
  apply transfer seed entry bounds hw (Request.unpack_dims cmd hw) buffers (unpack_length ..)
    fits _ (fits64 hw fits)
  rw [bytes] at source
  exact source

end FormLang.Stage2.LinuxPack
