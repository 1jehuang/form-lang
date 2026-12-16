import FormLang.Stage2.LinuxPathLive

/-! Bind `directory`, the initial no-follow lookup, getrandom and the
exclusive open to the caller's split. Only the local frame of the data
preparation between `pack_path` and `directory` is needed. No existence
of a directory, of an absent target, or of a successful creation is
assumed. Kernel frames are relative to the actual reached commands. -/
namespace FormLang.Stage2.LinuxPath
open Artifact (Bytes)
open Backend.X64 (XSt)
open LinuxPack (Layout)
open LinuxPort (addr)
open LinuxMetadata (Cursor Returned Ran Passive Plan Opened Opening Release available)
open HostPath (Memory Parts)

/-- A frame, not assumed target contents. In addition to the two packed
slots, only the first word of the *original* basename is reread later. -/
structure ToDirectory (l : Layout) (z : XSt) (v : Cursor) (ptr : Nat) : Prop where
  slots : Keeps l z v.x 51000 53000
  first : ram l v.x ptr = ram l z ptr
  apart : Apart l v.frame 51000 53000

def Needed (ptr i : Nat) := (52000 ≤ i ∧ i < 53000) ∨ i = ptr

/-- The mode unpack at the prior lookup can touch [55000], but not the
saved destination or the original basename. No packing access is required
for an error or short getrandom. -/
def NameFrame (l : Layout) (p : Plan) (d : Returned p.directory)
    (t : Returned p.prior.reply) (ptr : Nat) : Prop :=
  ∀ r, Ran (p.prior.next t) .random p.random r → r.value = 16 →
    (∀ i, Needed ptr i → StatQuiet (l.phys (addr i)) d.next (.target d.value) p.prior ∧
      Passive (l.phys (addr i)) (p.prior.next t) .random p.random) ∧
    StageAccess l p.random.frame r.x ptr ∧ CreateFrame l p (p.packName.next r) d.value

def OpeningFrame (l : Layout) (v : Cursor) (p : Plan) (mode : HostFile.Mode) (ptr : Nat) : Prop :=
  ∀ d, Ran v .directory p.directory d → d.value ≤ 2147483647 →
    (∀ i, Needed ptr i → Passive (l.phys (addr i)) v .directory p.directory) ∧
    ∀ t prior, Ran d.next (.target d.value) p.prior.reply t →
      available mode t.value (p.prior.fields t) = some prior → NameFrame l p d t ptr

def NameSites (file : Bytes) (l : Layout) (p : Plan) (v : Cursor) (parent : Nat)
    (prior : Option NativeFileProtocol.Identity) (out : Option (Opened p))
    (ptr : Nat) (target : Bytes) : Prop :=
  ∃ r, RandomCall v p.random r ∧
    if r.value = 16 then
      (∃ y, StagePack file l p.random.frame r.x ptr target y (p.packName.next r).x) ∧
      CreateSites l p (p.packName.next r) parent prior out target
    else Release p r.next parent ∧ out = none

def OpeningSites (file : Bytes) (l : Layout) (v : Cursor) (p : Plan) (mode : HostFile.Mode)
    (out : Option (Opened p)) (ptr : Nat) (s : Parts) : Prop :=
  ∃ d, PathCall l v .directory p.directory d 51000 s.parent ∧
    if d.value > 2147483647 then out = none
    else ∃ t, PathCall l d.next (.target d.value) p.prior.reply t 52000 s.name ∧
      match available mode t.value (p.prior.fields t) with
      | none => Release p (p.prior.next t) d.value ∧ out = none
      | some prior => NameSites file l p (p.prior.next t) d.value prior out ptr s.name

variable {file : Bytes} {l : Layout} {m : Memory} {s : Parts} {f : Nat} {x y z : XSt}
  {v : Cursor} {p : Plan} {mode : HostFile.Mode} {out : Option (Opened p)}
  {d : Returned p.directory} {t : Returned p.prior.reply} {r : Returned p.random}

private theorem stage_live (seed : LinuxSeed.verify file = true)
    (valid : HostPath.Valid m (m 50001) (m 50000) s)
    (installed : p.packName = stageGap file l (name m s) p.random)
    (target : CString l d.x (addr 52000) s.name) (first : ram l d.x (name m s) = m (name m s))
    (lookup : Ran d.next (.target d.value) p.prior.reply t)
    (ran : Ran (p.prior.next t) .random p.random r) (full : r.value = 16)
    (os : NameFrame l p d t (name m s)) :
    (∃ y, StagePack file l p.random.frame r.x (name m s) s.name y (p.packName.next r).x) ∧
      Live l (p.packName.next r) s.name (random l p.random.x) := by
  obtain ⟨frame,maps,_⟩ := os r ran full
  have before (i) (need : Needed (name m s) i) : ram l r.x i = ram l d.x i :=
    (ran.keeps (frame i need).2).trans (stat_keeps lookup (frame i need).1)
  have same := (before _ (.inr rfl)).trans first
  rw [installed]
  obtain ⟨u,stage⟩ := stageGap_run seed valid full same maps
  have kept : Keeps l d.x ((stageGap file l (name m s) p.random).next r).x 52000 53000 :=
    fun i lo hi => (stage.paths i (by omega) hi).trans (before i (.inl ⟨lo,hi⟩))
  have short := valid.legal.2.1
  have sibling := stage.sibling
  rw [random_reply ran maps.unpack.launch.bank] at sibling
  exact ⟨⟨u,stage⟩,⟨short,random_length _ _,target.keep kept (by decide) (by unfold addr; omega),
    sibling⟩,maps.unpack.launch.bank.apart (by decide)⟩

private theorem name_sites {prior} (seed : LinuxSeed.verify file = true)
    (valid : HostPath.Valid m (m 50001) (m 50000) s)
    (installed : p.packName = stageGap file l (name m s) p.random)
    (target : CString l d.x (addr 52000) s.name) (first : ram l d.x (name m s) = m (name m s))
    (lookup : Ran d.next (.target d.value) p.prior.reply t) (os : NameFrame l p d t (name m s))
    (run : LinuxMetadata.PrepareName p (p.prior.next t) d.value prior out) :
    NameSites file l p (p.prior.next t) d.value prior out (name m s) s.name ∧
      ∀ a, out = some a → Live l a.start s.name (random l p.random.x) := by
  obtain ⟨r,ran,rest⟩ := run
  split at rest
  · rename_i full
    obtain ⟨pack,live⟩ := stage_live seed valid installed target first lookup ran full os
    obtain ⟨sites,after⟩ := live.create (os r ran full).2.2 rest
    exact ⟨⟨r,random_call ran,by rw [ite_eq_left full]; exact ⟨pack,sites⟩⟩,after⟩
  · rename_i short
    exact ⟨⟨r,random_call ran,by rw [ite_eq_right short]; exact rest⟩,
      fun _ eq => by cases rest.2.symm.trans eq⟩

theorem WritePack.mode_number (h : WritePack file l f x s y z) :
    LinuxMetadata.number (HostPath.mode (ram l x)) = ram l x 50000 := by
  have low := h.write
  have high := (HostPath.request_exact.mp h.accepted).1.2.1
  unfold HostPath.mode
  split <;> (try split) <;> simp only [LinuxMetadata.number] <;> omega

/-- Include failures as well as openings reaching the write. For the
latter give both names on the very `Opened.start` of the existing trace. -/
theorem WritePack.opening (h : WritePack file l f x s y z) (seed : LinuxSeed.verify file = true)
    (gap : ToDirectory l z v (name (ram l x) s))
    (installed : p.packName = stageGap file l (name (ram l x) s) p.random)
    (os : OpeningFrame l v p mode (name (ram l x) s)) (run : Opening v p mode out) :
    OpeningSites file l v p mode out (name (ram l x) s) s ∧
      ∀ a, out = some a → Live l a.start s.name (random l p.random.x) := by
  have valid := (HostPath.request_exact.mp h.accepted).2
  have len := valid.packed_bounds.2.2.2.2.1
  have short := valid.legal.2.1
  have parent := h.parent.keep gap.slots (by decide) (by unfold addr; omega)
  obtain ⟨d,dir,rest⟩ := run
  have directory := path_call dir (base := 51000) rfl gap.apart (by decide) (by unfold addr; omega) parent
  split at rest
  · rename_i bad
    exact ⟨⟨d,directory,by rw [ite_eq_left bad]; exact rest⟩,fun _ eq => by cases rest.symm.trans eq⟩
  rename_i good
  obtain ⟨protect,more⟩ := os d dir (Nat.le_of_not_gt good)
  have frame : Keeps l z d.x 52000 53000 := fun i lo hi =>
    (dir.keeps (protect i (.inl ⟨lo,hi⟩))).trans (gap.slots i (by omega) hi)
  have first := (dir.keeps (protect _ (.inr rfl))).trans (gap.first.trans h.first)
  have target := h.basename.keep frame (by decide) (by unfold addr; omega)
  have apart : Apart l d.next.frame 52000 53000 := fun i lo hi => (protect i (.inl ⟨lo,hi⟩)).after
  obtain ⟨t,stat,tail⟩ := rest
  have lookup := path_call stat (base := 52000) rfl apart (by decide) (by unfold addr; omega) target
  split at tail
  · rename_i fail
    refine ⟨⟨d,directory,?_⟩,fun _ eq => by cases tail.2.symm.trans eq⟩
    rw [ite_eq_right good]; exact ⟨t,lookup,by rw [fail]; exact tail⟩
  · rename_i prior old
    obtain ⟨sites,after⟩ := name_sites seed valid installed target first stat (more t prior stat old) tail
    refine ⟨⟨d,directory,?_⟩,after⟩
    rw [ite_eq_right good]; exact ⟨t,lookup,by rw [old]; exact sites⟩

end FormLang.Stage2.LinuxPath
