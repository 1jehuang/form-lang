import FormLang.Stage2.LinuxPathPublication
import FormLang.Stage2.LinuxPathInput

/-! Negative controls for the physical path sites. Wrong, missing and
stale refer to *the observed bytes*. There is no claim that the kernel
resolves a well-formed pathname successfully. An invalid caller guard
prevents a site from being issued by the source algorithm, not arbitrary
execution of a raw launcher command. -/
namespace FormLang.Stage2.LinuxPath
open Artifact (Bytes)
open Backend.X64 (XSt cell)
open LinuxPack (Layout byte)
open LinuxPort (addr Steps)
open LinuxMetadata (Cursor Returned Ran Trace InputTrace)
open HostPath (Parts stageName)

variable {file bs old target noise : Bytes} {l : Layout} {f a b i j ptr : Nat}
  {x y z u : XSt} {s : Parts} {v : Cursor} {k : LinuxMetadata.Site}
  {r : LinuxFile.Reply} {t : Returned r}

theorem CString.exact (h : CString l x a bs) : CString l x a old ↔ old = bs :=
  ⟨fun other => other.unique h,fun eq => eq.symm ▸ h⟩

/-- If even one byte of the old string is wrong (including an early or
late terminator), the patch cannot have left its slot unchanged. -/
theorem CString.changed {lo hi} (h : CString l y a bs) (prior : CString l x a old)
    (wrong : old ≠ bs) (start : addr lo ≤ a) (last : a+bs.length < addr hi) :
    ¬ Keeps l x y lo hi := by
  intro frame
  exact wrong (prior.unique (h.keep (fun i low high => (frame i low high).symm) start last))

theorem ReadPack.changed (h : ReadPack file l f x s z) (prior : CString l x (addr 51000) old)
    (wrong : old ≠ s.raw) : ¬ Keeps l x z 51000 52000 := by
  have len := (HostPath.request_exact.mp h.accepted).2.window.2.1
  exact h.full.changed prior wrong (by decide) (by unfold addr; omega)

theorem WritePack.changed (h : WritePack file l f x s y z)
    (prior : CString l x (addr 52000) old) (wrong : old ≠ s.name) : ¬ Keeps l x z 52000 53000 := by
  have len := (HostPath.request_exact.mp h.accepted).2.legal.2.1
  exact h.basename.changed prior wrong (by decide) (by unfold addr; omega)

theorem StagePack.changed (h : StagePack file l f x ptr target y z)
    (prior : CString l x (addr 53000) (stageName target old)) (stale : old ≠ random l x) :
    ¬ Keeps l x z 53000 54000 := by
  have size := (HostPath.stageName_safe target (random_length l x)).1
  exact h.sibling.changed prior (fun eq => stale (HostPath.stageName_inj.mp eq)) (by decide)
    (by rw [size]; unfold addr; split <;> decide)

theorem Pair.no_swap (h : Pair l x target noise) :
    ¬ CString l x (addr 53000) target ∧ ¬ CString l x (addr 52000) (stageName target noise) := by
  rw [h.destination.exact,h.sibling.exact]
  exact ⟨Ne.symm (HostPath.stageName_ne _ _),HostPath.stageName_ne _ _⟩

theorem Pair.suffix (h : Pair l x target noise) (candidate : Bytes) :
    CString l x (addr 53000) (stageName target candidate) ↔ candidate = noise :=
  h.sibling.exact.trans HostPath.stageName_inj

/-- The whole 1000-word slots, not just the prefixes currently occupied,
are disjoint at the physical qword level, including across page breaks. -/
theorem slots_apart (ordered : a+1000 ≤ b) (left : i < 8000) (right : j < 8000) :
    l.phys (cell (addr a+i)) ≠ l.phys (cell (addr b+j)) := by
  intro eq
  have clash := l.distinct eq
  unfold cell addr at clash
  omega

theorem bank_alias (outside : i < 9980 ∨ 9999 < i) (inside : 9980 ≤ j ∧ j ≤ 9999)
    (alias : l.phys (addr i) = LinuxPort.slot f j) : ¬ Launch l f x :=
  fun launch => launch.bank.outside outside j inside.1 inside.2 alias

/-- Non-aliasing is consistent with the command page. Real commands may
use any admitted layout, not just this identity example. -/
theorem bank_example : ∃ l f, Bank l f := by
  let flat : Layout := ⟨id,fun a => by simp only [id_eq,cell]; omega,fun eq => eq⟩
  refine ⟨flat,addr 9980 - addr 9980 % 4096,?_⟩
  intro k lo hi
  change addr k = _
  unfold LinuxPort.slot addr
  omega

theorem AtSys.ran (h : AtSys v k r t u) : Ran v k r t := by
  have steps := h.before.trans h.after
  rw [h.registers] at steps
  exact ⟨steps,h.ret⟩

theorem PathCall.ran (h : PathCall l v k r t a bs) : Ran v k r t := by
  obtain ⟨_,sys,_⟩ := h
  exact sys.ran

/-- Recover *every* bit of the returned prefix from the sibling slot.
The reply is observed at the actual argument in RDI. The equivalence
does not require the OS to supply a proposed byte list, still less the
desired output name. Nothing beyond the returned count is inspected. -/
theorem RandomCall.prefix (h : RandomCall v r t) (full : t.value = 16)
    (stage : StagePack file l r.frame t.x ptr target y z) :
    ∃ u, AtSys v .random r t u ∧ u.r 7 = addr 55000 ∧ u.r 6 = 16 ∧ r.x.r 0 = u.r 6 ∧
      LinuxPack.ramWords l y 55100 16 = Artifact.codes (random l r.x) ∧
      ∀ candidate : Bytes, candidate.length = r.x.r 0 →
        (LinuxPack.Holds l r.x (u.r 7) candidate ↔
          CString l z (addr 53000) (stageName target candidate)) := by
  obtain ⟨u,sys,_,dest,count,_⟩ := h
  have returned := sys.ran.value.symm.trans full
  have same := random_reply sys.ran stage.expanded.command.start.bank
  refine ⟨u,sys,dest,count,returned.trans count.symm,?_,?_⟩
  · rw [stage.expanded.words,same]
  intro candidate len
  rw [dest,stage.sibling.exact,HostPath.stageName_inj,same]
  constructor
  · exact fun bytes => (random_exact bytes (len.trans returned)).symm
  · intro eq; rw [eq]; exact LinuxPack.holds_ramWords _ _ _ _

/-- Any execution of this prefix, not just the witness chosen during
construction. Missing NULs, truncation and all other path values are
excluded at the pointer in RSI, even on a syscall returning an error. -/
theorem PathCall.exact (h : PathCall l v k r t a bs)
    (pre : Steps 0x180 (LinuxMetadata.prepare v.frame v.x k) 0x2e9 u [] 14) :
    u.r 6 = addr a ∧ byte l u (u.r 6+bs.length) = 0 ∧
    (∀ i < bs.length, byte l u (u.r 6+i) ≠ 0) ∧
    ∀ other, CString l u (u.r 6) other ↔ other = bs := by
  obtain ⟨_,sys,eq,h⟩ := h
  rw [(pre.unique sys.before).2]
  exact ⟨eq,h.terminal,fun _ lt => h.nonzero lt,fun _ => h.exact⟩

theorem RenameCall.exact {parent mode} (h : RenameCall l v parent mode r t target noise)
    (pre : Steps 0x180 (LinuxMetadata.prepare v.frame v.x (.rename parent mode)) 0x2e9 u [] 14)
    (src dst : Bytes) : CString l u (u.r 6) src ∧ CString l u (u.r 10) dst ↔
      src = stageName target noise ∧ dst = target := by
  obtain ⟨_,sys,_,_,_,_,fromPath,toPath,_⟩ := h
  rw [(pre.unique sys.before).2,fromPath.exact,toPath.exact]

/-- In particular `HostPath.reject_unterminated`, `reject_wide`,
`reject_empty_name` and the publication dot check rule out both sites. -/
theorem no_path (bad : HostPath.pathname (ram l x) (ram l x 50001) (ram l x 50000) = none) :
    HostPath.request (ram l x) = none ∧ HostPath.prepare (ram l x) = none ∧
    (¬∃ s z, ReadPack file l f x s z) ∧ (¬∃ s y z, WritePack file l f x s y z) := by
  have fail : HostPath.request (ram l x) = none := by simp [HostPath.request,bad]
  refine ⟨fail,by rw [HostPath.prepare,fail]; rfl,?_,?_⟩
  · rintro ⟨_,_,h⟩; cases fail.symm.trans h.accepted
  · rintro ⟨_,_,_,h⟩; cases fail.symm.trans h.accepted

/-- Only a first lookup on the correct path returning ENOENT can set
[50008]. A failed later open of that path does not set it. -/
theorem ReadPack.missing {p missing reached out} (h : ReadPack file l f x s z)
    (os : InputFrame l h.cursor p (readRequest (ram l x)))
    (run : InputTrace h.cursor p (readRequest (ram l x)) missing reached out) :
    missing = true ↔ reached = none ∧ out = none ∧
      ∃ t, PathCall l h.cursor (.input (readRequest (ram l x)).follow) p.path.reply t 51000 s.raw ∧
        t.value = 18446744073709551614 := by
  constructor
  · intro miss
    obtain ⟨none,empty⟩ := run.missing_iff.2 miss
    obtain ⟨t,stat,event,_,_⟩ := h.calls os run.1
    exact ⟨none,empty,t,event,stat.value.trans (run.missing_iff.1.mp miss).2⟩
  · rintro ⟨_,_,t,event,absent⟩
    exact run.missing_iff.1.mpr ⟨h.valid,event.ran.value.symm.trans absent⟩

/-- The computed `random` snapshot always has length 16. A short kernel
return must therefore be excluded separately, before using those bytes. -/
theorem short_random {p mode size last reached success} (run : Trace v p mode size last reached success)
    (short : p.random.x.r 0 ≠ 16) : reached = none ∧ success = false := by
  cases reached with
  | none => exact ⟨rfl,run.2⟩
  | some pair =>
    have opened : LinuxMetadata.Opening v p mode (some pair.1) := run.1
    exact absurd opened.saved.2.2.2.2.1 short

end FormLang.Stage2.LinuxPath
