import FormLang.Stage2.LinuxPathCaller

/-! The full getrandom reply supplies two packed physical qwords, not a
proposed suffix. `random` is just an observation until the return-slot
check passes. Command 6 expands *those* sixteen octets, even with zero
bytes, and leaves the basename and both path slots intact. -/
namespace FormLang.Stage2.LinuxPath
open Artifact (Bytes codes)
open Backend.X64 (XSt)
open LinuxPack (Layout Mapped Holds ramWords wire)
open LinuxPort (addr)
open LinuxMetadata (Ran Returned Cursor)

/-- No assumptions about entropy, freshness or the following byte. -/
def random (l : Layout) (x : XSt) : Bytes := wire 8 (ramWords l x 55000 2)

@[simp] theorem random_length (l x) : (random l x).length = 16 := by simp [random]

def unpackRandom : LinuxPack.Request := ⟨.unpack,55100,55000,16,1⟩

structure RandomAccess (l : Layout) (f : Nat) (x : XSt) : Prop where
  launch : Launch l f x
  src : Mapped l x (addr 55000) 16 false
  dst : Mapped l x (addr 55100) 128 true
  fits : ∀ i < 16, ram l x (55100+i) < 2^64

structure Unpacked (file : Bytes) (l : Layout) (f : Nat) (x y : XSt) : Prop where
  command : Sent file l f x unpackRandom y (wire 8 (codes (random l x)))
  words : ramWords l y 55100 16 = codes (random l x)

variable {file bs : Bytes} {l : Layout} {f i : Nat} {x y : XSt} {r : LinuxFile.Reply}
  {z : Returned r} {u : Cursor}

/-- The post-SYSCALL memory of the packet, not the pre-call memory. -/
theorem random_reply (ran : Ran u .random r z) (bank : Bank l r.frame) :
    random l z.x = random l r.x := by
  apply congrArg (wire 8)
  apply words_eq
  intro j _
  have out := bank.outside (i := 55000+j) (.inr (by omega))
  exact ran.outcome.frame _ (out 9987 (by decide) (by decide))

theorem random_exact (h : Holds l x (addr 55000) bs) (full : bs.length = 16) :
    random l x = bs :=
  (LinuxPack.holds_ramWords l x 55000 2).unique h ((random_length l x).trans full.symm)

private theorem decoded (full : bs.length = 16) :
    HostPacking.unpack 1 bs 16 = codes bs ∧ (codes bs).length = 16 ∧
    ∀ v ∈ codes bs, v < 2^64 := by
  refine ⟨by rw [← full,HostPath.unpack_codes],by simp [codes,full],?_⟩
  exact LinuxPack.fits64 (k := 1) (by decide) (HostPacking.pack_exact.mp (HostPath.pack_codes bs)).2.1

/-- No content assumption on the unpack destination. `fits` is only the
64-bit representation invariant needed for reading back entire qwords. -/
theorem unpack_run (seed : LinuxSeed.verify file = true) (access : RandomAccess l f x) :
    ∃ y, Unpacked file l f x y := by
  have bounds : unpackRandom.Bounds := by unfold LinuxPack.Request.Bounds unpackRandom; decide
  obtain ⟨entry,cmd⟩ := access.launch.entry bounds rfl
  have src : ramWords l (issue f x unpackRandom) 55000 2 = ramWords l x 55000 2 :=
    words_eq fun _ _ => issue_frame access.launch.bank (.inr (by omega))
  have bytes : Holds l (issue f x unpackRandom) (addr 55000) (random l x) := by
    rw [random,← src]; exact LinuxPack.holds_ramWords _ _ _ _
  have buffers : LinuxPack.Buffers l (issue f x unpackRandom) (addr 55000) (addr 55100)
      (random l x).length 128 := by
    rw [random_length]
    exact ⟨fun j hj => access.src j hj,fun j hj => access.dst j hj,.inl (by decide)⟩
  obtain ⟨y,run,stable,cursor,patch⟩ := LinuxPack.unpack seed entry rfl bounds (by decide)
    (random_length l x) buffers bytes
  obtain ⟨eq,len,fit⟩ := decoded (random_length l x)
  change LinuxPack.Patch l _ _ (addr 55100) (wire 8 (HostPacking.unpack 1 (random l x) 16)) at patch
  rw [eq] at patch
  rw [random_length] at cursor
  have words := patch.words len fit (fun j lt => by
    change ram l (issue f x unpackRandom) (55100+j) < _
    rw [issue_frame access.launch.bank (.inr (by omega))]
    exact access.fits j lt)
  exact ⟨y,⟨access.launch,entry,cmd,run,stable,cursor,patch⟩,words⟩

theorem Unpacked.frame (h : Unpacked file l f x y) (slotFree : i < 9995 ∨ 9999 < i)
    (away : i < 55100 ∨ 55116 ≤ i) : ram l y i = ram l x i := by
  apply h.command.frame slotFree
  simp only [addr,unpackRandom,LinuxPack.wire_length,codes,List.length_map,random_length]
  omega

/-- Read exactly the actual unpacked cells used by `hex`, not the reply
again. Narrowing here is lossless by `Unpacked.words`. -/
def octets (l : Layout) (y : XSt) := (ramWords l y 55100 16).map Nat.toUInt8

theorem Unpacked.octets (h : Unpacked file l f x y) : octets l y = random l x := by
  simp [LinuxPath.octets,h.words,codes,List.map_map,Function.comp_def]

end FormLang.Stage2.LinuxPath
