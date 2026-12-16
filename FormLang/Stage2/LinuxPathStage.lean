import FormLang.Stage2.LinuxPathRandom

/-! `hex` and `pack_stage` on the machine returned by command 6. The
literal, lowercase digit stores and `[q] = 0` are source effects. The
digit algorithm is `HostPath.hexWords` (including repeated subtraction)
applied to the actual unpacked cells. The final selector rereads the
original caller's first basename cell, not the packed target. -/
namespace FormLang.Stage2.LinuxPath
open Artifact (Bytes)
open Backend.X64 (XSt)
open LinuxPack (Layout ramWords)
open LinuxPort (addr)
open HostPath (Memory Parts stageName)

/-- The literal includes its optional dot. `q` advances by two cells for
one input byte and the terminator follows immediately. -/
def stageText (l : Layout) (y : XSt) : List Nat :=
  [46,97,114,116,105,102,97,99,116,45] ++ HostPath.hexWords (octets l y) ++ [0]

def stageBuf (l : Layout) (y : XSt) := copy l y 56000 (stageText l y)

def stageStart (l : Layout) (x : XSt) (ptr : Nat) :=
  if ram l x ptr = 46 then 56001 else 56000

def stageCount (p : Nat) := 56010 + 2 * 16 - p + 1

def stageRequest (l : Layout) (y : XSt) (ptr : Nat) :=
  let p := stageStart l (stageBuf l y) ptr
  pack 53000 p (stageCount p)

structure StageAccess (l : Layout) (f : Nat) (x : XSt) (ptr : Nat) : Prop where
  unpack : RandomAccess l f x
  pack : PackAccess l x 53000 (stageStart l x ptr) (stageCount (stageStart l x ptr))

/-- Both command entries use the same pinned layout. No source,
destination or cursor state is spliced in between them. -/
structure StagePack (file : Bytes) (l : Layout) (f : Nat) (x : XSt) (ptr : Nat)
    (target : Bytes) (y z : XSt) : Prop where
  expanded : Unpacked file l f x y
  packed : Sent file l f (stageBuf l y) (stageRequest l y ptr) z
    (stageName target (random l x) ++ [0])

variable {file target : Bytes} {l : Layout} {f ptr i : Nat} {x y z : XSt} {m : Memory} {s : Parts}

private theorem text_length (h : Unpacked file l f x y) : (stageText l y).length = 43 := by
  obtain ⟨digits,len,_⟩ := HostPath.hex_exact (random_length l x)
  rw [stageText,h.octets,digits,List.length_append,List.length_append,Artifact.codes,List.length_map,len]
  rfl

private theorem reread (h : Unpacked file l f x y) (lo : 100000 ≤ ptr) :
    ram l (stageBuf l y) ptr = ram l x ptr := by
  rw [stageBuf,copy_frame _ (.inr (by rw [text_length h]; omega))]
  exact h.frame (.inr (by omega)) (.inr (by omega))

private theorem stage_slice (h : Unpacked file l f x y) (p : Nat) (pos : p = 56000 ∨ p = 56001) :
    ramWords l (stageBuf l y) p (stageCount p) =
      ((stageText l y).drop (p-56000)).take (stageCount p) := by
  have slice := copy_slice (l := l) (x := y) (a := 56000) (i := p-56000) (n := stageCount p)
    (stageText l y) (by rw [text_length h]; unfold stageCount; omega)
  rw [show 56000 + (p-56000) = p by omega] at slice
  exact slice

/-- The *physical* span the command reads is exactly the one calculated
by the caller algorithm, including the possibly skipped leading dot. -/
theorem stage_words (valid : HostPath.Valid m (m 50001) (m 50000) s)
    (first : ram l x (name m s) = m (name m s)) (h : Unpacked file l f x y) :
    let p := stageStart l (stageBuf l y) (name m s)
    ramWords l (stageBuf l y) p (stageCount p) = HostPath.stageWords m (m 50001) s (random l x) := by
  have lo := valid.window.1
  have kept := (reread h (ptr := name m s) (by unfold name; omega)).trans first
  dsimp only
  rw [stage_slice h _ (by unfold stageStart; split <;> simp),stageText,h.octets,stageStart,kept]
  rfl

/-- Called only on the full-response arm in `stageGap`. The start address
and count are evaluated *after* the literal/digit stores. -/
theorem stage_run (seed : LinuxSeed.verify file = true)
    (valid : HostPath.Valid m (m 50001) (m 50000) s)
    (first : ram l x (name m s) = m (name m s)) (maps : StageAccess l f x (name m s)) :
    ∃ y z, StagePack file l f x (name m s) s.name y z := by
  obtain ⟨y,h⟩ := unpack_run seed maps.unpack
  have packed := HostPath.pack_stage valid (random_length l x)
  rw [← stage_words valid first h] at packed
  let p := stageStart l (stageBuf l y) (name m s)
  have lo := valid.window.1
  have same : p = stageStart l x (name m s) := by
    unfold p stageStart; rw [reread h (by unfold name; omega)]
  have pos : p = 56000 ∨ p = 56001 := by unfold p stageStart; split <;> simp
  have fit : 56000 ≤ p ∧ p + stageCount p ≤ 10000000 := by unfold stageCount; omega
  have short : stageCount p ≤ 4096 := by unfold stageCount; omega
  have access : PackAccess l (stageBuf l y) 53000 p (stageCount p) := by
    rw [same]; exact (maps.pack.after h.command).copied ..
  obtain ⟨z,issued⟩ := pack_run seed (h.command.launch.copied ..) access (by decide) fit short packed
  exact ⟨y,z,h,issued⟩

theorem StagePack.sibling (h : StagePack file l f x ptr target y z) :
    CString l z (addr 53000) (stageName target (random l x)) :=
  ⟨(HostPath.stageName_safe target (random_length l x)).2.1,h.packed.patch.wrote⟩

/-- A complete qword frame for both commands and all caller stores in the
packName gap. The last affected packed word may contain unused lanes. -/
def Untouched (i : Nat) : Prop :=
  (i < 9995 ∨ 9999 < i) ∧ (i < 53000 ∨ 53006 ≤ i) ∧
  (i < 55100 ∨ 55116 ≤ i) ∧ (i < 56000 ∨ 56043 ≤ i)

theorem StagePack.frame (h : StagePack file l f x ptr target y z) (away : Untouched i) :
    ram l z i = ram l x i := by
  obtain ⟨bank,dst,exp,buf⟩ := away
  have size := (HostPath.stageName_safe target (random_length l x)).1
  have max : (stageName target (random l x)).length ≤ 42 := by rw [size]; split <;> decide
  rw [h.packed.frame bank (by
    simp only [stageRequest,pack,addr,List.length_append,List.length_singleton]; omega),
    stageBuf,copy_frame _ (by rw [text_length h.expanded]; omega),h.expanded.frame bank exp]

theorem StagePack.privateData (h : StagePack file l f x ptr target y z) :
    Keeps l x z 10000000 14000000 := by
  intro j lo _
  exact h.frame (by unfold Untouched; omega)

theorem StagePack.paths (h : StagePack file l f x ptr target y z) :
    Keeps l x z 51000 53000 := by
  intro j lo hi
  exact h.frame (by unfold Untouched; omega)

theorem StagePack.unique {v w other} (h : StagePack file l f x ptr target y z)
    (g : StagePack file l f x ptr other v w) : y = v ∧ z = w := by
  obtain rfl := h.expanded.command.unique g.expanded.command
  exact ⟨rfl,h.packed.unique g.packed⟩

end FormLang.Stage2.LinuxPath
