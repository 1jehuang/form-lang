import FormLang.Stage2.AffineParserGuestExecute
import FormLang.Stage2.AffineParserGuestSource

/-! Slot 14 of the source-verified Linux seed. The checked-in parser
publishes exactly the frame read from the staged text and ISA, or a zero
length iff `AffineSource.parse` rejects. `Entry` is the private call ABI.
`ReachableSafe` is the remaining dynamic hypothesis for transferring the
natural-number Form execution to the installed finite-word machine. No
source trace, successful parse, initialized scratch or output is assumed. -/
namespace FormLang.Stage2.AffineParserGuest
open LinuxSeed SelfHost SelfHost.Stage1
open LinuxExec (Entry view Steps returnIP Returned)

variable {bs : Artifact.Bytes} {w : LinuxExec.Window} {x y : LinuxExec.State}
  {start n : Nat} {text image : List Nat}

private theorem image_words (entry : Entry w x) (length : image.length ≤ 524288)
    (input : At (view w x).mem 524288 ((image.length :: image) ++ (text ++ [0]))) :
    ∀ i ∈ image, i < 2^64 := by
  have data := (At_cons.mp (At_append.mp input).1).2
  intro i hi
  obtain ⟨k,lt,eq⟩ := List.mem_iff_getElem.mp hi
  rw [← eq,← data k lt]
  exact entry.rel.mword (by unfold guestWords; omega)

private theorem transport {m m' : Mem} (post : Result m text image)
    (length : image.length ≤ 524288) (size : text.length ≤ 131072)
    (same : ∀ i, i < guestWords → m' i = m i) : Result m' text image := by
  unfold Result at post ⊢
  cases eq : AffineSource.parse text image with
  | none => rw [eq] at post; exact (same _ (by decide)).trans post
  | some f =>
    rw [eq] at post
    obtain ⟨_,_,_,bound⟩ := AffineSource.publication eq
    refine ⟨(same _ (by decide)).trans post.1,(same _ (by decide)).trans post.2.1,?_⟩
    exact At_frame post.2.2 fun i _ hi => same i (by unfold guestWords; omega)

/-- A complete forward run, including the near RET and the instruction
count bounds. The verified ELF fixes both the code and the entry address. -/
theorem verified_run (ok : verify bs = true) (entry : Entry w x)
    (safe : Backend.Rv64.ReachableSafe program.code guestWords 0 (view w x))
    (length : image.length ≤ 524288) (size : text.length ≤ 131072)
    (ascii : ∀ c ∈ text, 0 < c ∧ c < 128)
    (input : At (view w x).mem 524288 ((image.length :: image) ++ (text ++ [0]))) :
    ∃ start n y t c, address bs 14 = some (imageBase+start) ∧
      Isa.Steps program.code 0 (view w x) program.code.length t c ∧
      Steps bs w.env start x returnIP y (n+1) ∧ Returned w x t y start ∧
      2*c.get .instr ≤ n ∧ n ≤ 16*c.get .instr ∧ Result (view w y).mem text image := by
  obtain ⟨admitted,get⟩ := verified_code ok
  obtain ⟨start,g⟩ := LinuxExec.verified_guest ok get (by decide)
  have lower : NamedControl.lower B.entry = some program.code := admitted.lowered
  obtain ⟨t,c,run,post⟩ := form_run (initial := view w x) lower (image_words entry length input)
    size ascii input
  obtain ⟨n,reach,lo,hi⟩ := g.isa run safe entry.rel
  obtain ⟨y,exec,back⟩ := g.finish reach
  exact ⟨start,n,y,t,c,g.address,run,exec,back,lo,hi,transport post length size back.ram⟩

/-- All returns at the address selected by the verified slot table must
agree with this execution. In particular `Result.zero_iff` applies to the
actual reported length in the returned guest window. -/
theorem verified_result (ok : verify bs = true) (entry : Entry w x)
    (safe : Backend.Rv64.ReachableSafe program.code guestWords 0 (view w x))
    (length : image.length ≤ 524288) (size : text.length ≤ 131072)
    (ascii : ∀ c ∈ text, 0 < c ∧ c < 128)
    (input : At (view w x).mem 524288 ((image.length :: image) ++ (text ++ [0])))
    (addr : address bs 14 = some (imageBase+start)) (steps : Steps bs w.env start x returnIP y n) :
    Result (view w y).mem text image := by
  obtain ⟨a,_,z,_,_,found,_,exec,_,_,_,post⟩ := verified_run ok entry safe length size ascii input
  have same : a = start := Nat.add_left_cancel (Option.some.inj (found.symm.trans addr))
  subst a
  obtain ⟨_,_,file⟩ := verify_iff.mp ok
  obtain ⟨_,rfl,_⟩ := exec.boundary_unique file (.inl rfl) steps (.inl rfl)
  exact post

/-- The caller-facing form: zero length or an exact frame at the parser's
publication address. No information about the returned RAM is a premise. -/
theorem verified_return (ok : verify bs = true) (entry : Entry w x)
    (safe : Backend.Rv64.ReachableSafe program.code guestWords 0 (view w x))
    (length : image.length ≤ 524288) (size : text.length ≤ 131072)
    (ascii : ∀ c ∈ text, 0 < c ∧ c < 128)
    (input : At (view w x).mem 524288 ((image.length :: image) ++ (text ++ [0])))
    (addr : address bs 14 = some (imageBase+start)) (steps : Steps bs w.env start x returnIP y n) :
    let m := (view w y).mem
    m 524287 = 0 ∨ ∃ f, AffineSource.parse text image = some f ∧
      m 524287 = f.words.length ∧ m 524286 = 0 ∧ At m 2097152 f.words := by
  have post := verified_result ok entry safe length size ascii input addr steps
  by_cases zero : (view w y).mem 524287 = 0
  · exact .inl zero
  · exact .inr (post.success zero)

end FormLang.Stage2.AffineParserGuest
