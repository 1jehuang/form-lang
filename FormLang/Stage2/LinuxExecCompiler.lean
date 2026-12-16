import FormLang.Stage2.LinuxExecSeed
import FormLang.Stage2.HostElf
import FormLang.Stage2.NativeRejectSafe

/-! Execute the verified slot 7 on staged Sys text. A Linux x86 guest
builds an RV64 image. The target is *data*, not a second executing CPU.
No execution outcome, trace, initial cursor or dynamic arithmetic bound is
assumed. `HostFile.candidate` is the existing scalar host selection model,
not an assertion that the caller, file service or kernel ran successfully. -/
namespace FormLang.Stage2.LinuxExec
open Artifact (Bytes)
open LinuxSeed NativeBootstrap SelfHost
open Backend.Rv64 (lowerA)
open Isa (MSt compile assemble)

variable {bs : Bytes} {w : Window} {x y : State} {p : Isa.Stmt} {cs : List Nat}

theorem verified_compiler (ok : verify bs = true) : ∃ start, Guest bs 7 start seedCode :=
  verified_guest ok (verified_programs ok).1 (by decide)

/-- Reach the real first backend instruction and read the complete ISA
records, exclusive cursor and cleared ELF cursor from translated RAM. No
assumption on whether the backend will accept the resulting ISA. -/
theorem verified_frontend (ok : verify bs = true) (entry : Entry w x)
    (input : Loaded cs (view w x)) (small : ∀ v ∈ cs, v < 2^32)
    (parsed : Front.parse cs = some p) (fit : Validated.WordsFit cs) :
    ∃ start n y t, address bs 7 = some (imageBase+start) ∧
      Steps bs w.env start x (place start entryPC) y n ∧ Rel w x t y ∧ Ready p (view w y) := by
  obtain ⟨start,g⟩ := verified_compiler ok
  obtain ⟨t,_,_,trace,⟨data,cursor,clear⟩,_⟩ := entry_safe input small parsed fit
  obtain ⟨n,⟨y,exec,post⟩,_⟩ := g.safe trace entry.rel
  have room : OUT + (assemble (compile p)).length ≤ guestWords := by
    have span := input.2.1
    have lim := (Resource.layout parsed span).publication
    unfold Resource.maxText at span
    unfold OUT guestWords; omega
  have obs : Observes w x t y := ⟨post.regs,post.ram,post.frame⟩
  exact ⟨start,n,y,t,g.address,exec,post,obs.at_mem data room,
    (post.ram LENW (by decide)).trans cursor,(post.ram (NativePass.elf-1) (by decide)).trans clear⟩

/-- Both cursor checks and *all* the checked 32-bit words transfer, not
just a byte list modulo 2^32. `Commit` quantifies over arbitrary staging
and rename outcomes. It does not provide either outcome as a premise. -/
theorem Observes.commit {t : MSt} {size file} (h : Observes w x t y)
    (pub : Commit t.mem size file) : Commit (view w y).mem size file := by
  have form : (view w y).mem LENW = t.mem LENW := h.ram _ (by decide)
  have stop : (view w y).mem (NativeElf.base-1) = t.mem (NativeElf.base-1) := h.ram _ (by decide)
  have same : NativePublication.words (view w y).mem = NativePublication.words t.mem := by
    unfold NativePublication.words NativePublication.count
    rw [stop]
    apply List.map_congr_left
    intro i hi
    rw [List.mem_range] at hi
    have top := pub.valid.2.1.2
    have bound : NativeElf.payload + NativeElf.maxWords < guestWords := by decide
    exact h.ram _ (by omega)
  intro prior stage r
  rw [← pub prior stage r]
  simp only [NativePublication.finish, NativePublication.formOK, NativePublication.elfOK,
    NativePublication.count, form, stop, same]

/-- A full call on any admitted source with a fitting ordinary lowering.
The observed data includes the Form image, its layout table, and the
complete host-selected ELF including the boot envelope and terminal ECALL. -/
theorem verified_compile {xs} (ok : verify bs = true) (entry : Entry w x)
    (input : Loaded cs (view w x)) (small : ∀ v ∈ cs, v < 2^32)
    (parsed : Front.parse cs = some p) (fit : Validated.WordsFit cs)
    (lower : lowerA (compile p) = .ok xs) (size : xs.length * 4 ≤ 0xec000) :
    ∃ start n y t, address bs 7 = some (imageBase+start) ∧
      Steps bs w.env start x returnIP y (n+1) ∧ Returned w x t y start ∧
      Recorded (compile p) (view w y).mem ∧
      Commit (view w y).mem cs.length (compilerImage xs).data.toList ∧
      HostFile.candidate (view w y).mem cs.length = some (compilerImage xs).data.toList := by
  obtain ⟨start,g⟩ := verified_compiler ok
  obtain ⟨t,_,src,_,form,pub⟩ := commit_recorded input parsed fit lower size
  obtain ⟨n,y,exec,post,_⟩ := g.complete src
    (admitted_safe NativeLiteral.emit_safe input small parsed fit lower size) entry.rel
  have physical := post.commit pub
  refine ⟨start,n,y,t,g.address,exec,post,form.transfer ?_,physical,
    HostFile.candidate_exact.mpr physical.valid⟩
  intro i _ hi
  exact post.ram i (Nat.lt_trans (Nat.lt_of_le_of_lt hi form.table_lt_elf) (by decide))

/-- Invalid syntax or out-of-range literals clear both publication cursors
and return to the caller. This is distinct from an out-of-arena memory
access, which transfers to the exit(125) syscall site instead. -/
theorem verified_reject (ok : verify bs = true) (entry : Entry w x)
    (input : Loaded cs (view w x)) (small : ∀ v ∈ cs, v < 2^32) (bad : ¬Admitted cs) :
    ∃ start n y t, address bs 7 = some (imageBase+start) ∧
      Steps bs w.env start x returnIP y (n+1) ∧ Returned w x t y start ∧
      (view w y).mem LENW = 0 ∧ (view w y).mem (NativeElf.base-1) = 0 ∧
      HostFile.candidate (view w y).mem cs.length = none := by
  obtain ⟨start,g⟩ := verified_compiler ok
  obtain ⟨t,_,src,zero,clear⟩ := reject_all input bad
  obtain ⟨n,y,exec,post,_⟩ := g.complete src (reject_safe input small bad (Nat.le_refl _)) entry.rel
  have h : (view w y).mem LENW = 0 := (post.ram _ (by decide)).trans zero
  refine ⟨start,n,y,t,g.address,exec,post,h,(post.ram (NativeElf.base-1) (by decide)).trans clear,?_⟩
  apply Option.eq_none_iff_forall_ne_some.mpr
  intro _ candidate
  have lo := (HostFile.candidate_exact.mp candidate).1.1
  rw [h] at lo
  exact absurd lo (by decide)

end FormLang.Stage2.LinuxExec
