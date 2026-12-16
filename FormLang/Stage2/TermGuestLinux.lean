import FormLang.Stage2.TermGuestSource
import FormLang.Stage2.TermGuestLoop

/-!
# Term checker paths on the verified no-port Linux slot

`ReachableSafe` asks only for non-wrapping additions and valid guest word
addresses on the *fetched* Form instructions reachable from this call.
The Linux simulation then rules out the residual scalar cases by reading
the reached register bank, with no bound on a hypothetical call result.
-/
namespace FormLang.Stage2.TermGuest
open LinuxSeed LinuxExec NamedControl

variable {bs : Artifact.Bytes} {w : Window} {x : State}

/-- In a verified seed, lookup by the full name denotes the row of the
actual continuation, not the source line number. This includes `halt`. -/
theorem Label.position (l : Label) (ok : verify bs = true) :
    target B.entry l.bytes = NamedControl.offset B.entry l.cursor := by
  have valid := (verified_guest ok).1
  have unique : (labels (B.entry.take l.index ++ .label l.bytes :: l.cursor)).Nodup := by
    rw [← l.anchor]; exact valid.distinct
  have here : B.entry = (B.entry.take l.index ++ [.label l.bytes]) ++ l.cursor := by
    rw [List.append_assoc]; exact l.anchor
  rw [offset_at here, size_append, show size [Cmd.label (n := 21) l.bytes] = 0 from rfl,
    Nat.add_zero]
  conv => lhs; arg 1; rw [l.anchor]
  exact target_eq _ _ _ unique

/-- Each identified symbolic jump, including the taken edge following a
conditional gate, occupies the certified bytes at its actual row. -/
theorem verified_jump (ok : verify bs = true) {pre post : Cursor} {cmd : Cmd 21} {l : Label}
    (atLine : B.entry = pre ++ cmd :: post) (edgeTo : cmd.uses = some l.bytes) :
    let k := size pre + cmd.fixed.length
    let i := edge k (NamedControl.offset B.entry l.cursor)
    Isa.fetch program.code k = some i ∧ ∃ start, address bs 11 = some (imageBase+start) ∧
      Block bs (place start k) (ops (place start k) i) := by
  have lower : NamedControl.lower B.entry = some program.code := (verified_code ok).1.lowered
  have fetch := (jump_at lower atLine edgeTo).2.2.1
  rw [l.position ok] at fetch
  obtain ⟨_,start,g⟩ := verified_guest ok
  exact ⟨fetch,start,g.address,(g.fetched fetch).2.2.2.2.2⟩

abbrev Safe (w : Window) (x : State) :=
  Backend.Rv64.ReachableSafe program.code guestWords 0 (view w x)

/-- A named prefix lifted from slot entry through the actual byte fetches. -/
theorem verified_prefix (ok : verify bs = true) (entry : Entry w x) (safe : Safe w x)
    {q : Cursor} {t : St} (path : Run B.entry (NamedScalar.view 21 (view w x)) q t) :
    ∃ start n y u, address bs 11 = some (imageBase+start) ∧
      Steps bs w.env start x (place start (NamedControl.offset B.entry q)) y n ∧
      Rel w x u y ∧ NamedScalar.view 21 u = t := by
  obtain ⟨valid,start,g⟩ := verified_guest ok
  obtain ⟨c,trace⟩ := path
  obtain ⟨_,u,run,state⟩ := trace.simulate valid ⟨[],rfl⟩ (s := view w x) rfl
  have records : Isa.Steps program.code 0 (view w x) (NamedControl.offset B.entry q) u c :=
    run.cast (by simp only [NamedControl.offset, Nat.sub_self, Int.natCast_zero]) rfl rfl
  obtain ⟨n,⟨y,exec,rel⟩,_⟩ := g.isa records safe entry.rel
  exact ⟨start,n,y,u,g.address,exec,rel,state⟩

/-- On the admitted count, entry reaches the real byte address of `read`
after the full memo sweep, from arbitrary contents of guest RAM. -/
theorem verified_read (ok : verify bs = true) (entry : Entry w x) (safe : Safe w x)
    (cap : (view w x).mem 524288 ≤ (TermHeap.profile (view w x).mem).limit) :
    ∃ start n y u, address bs 11 = some (imageBase+start) ∧
      Steps bs w.env start x (place start (target B.entry Label.read.bytes)) y n ∧
      Rel w x u y ∧ AtRead (NamedScalar.view 21 u) (TermHeap.boot (view w x).mem)
        (TermHeap.regs TermKernel.initial) 524289 (TermHeap.endPC (view w x).mem)
        (TermHeap.profile (view w x).mem).depth := by
  obtain ⟨_,path,read,_⟩ := boot_run (NamedScalar.view 21 (view w x)) cap
  obtain ⟨start,n,y,u,addr,steps,rel,eq⟩ := verified_prefix ok entry safe path
  rw [← eq] at read
  rw [Label.read.position ok]
  exact ⟨start,n,y,u,addr,steps,rel,read⟩

theorem no_overflow (ok : verify bs = true) (entry : Entry w x) (safe : Safe w x) :
    ¬ Overflow B.entry (NamedScalar.view 21 (view w x)) := by
  rintro ⟨q,t,i,run,large⟩
  obtain ⟨_,_,_,u,_,_,rel,rfl⟩ := verified_prefix ok entry safe run
  exact Nat.not_lt_of_ge large (rel.word (show i.val ≤ 26 by omega))

end FormLang.Stage2.TermGuest
