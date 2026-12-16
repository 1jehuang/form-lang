import FormLang.Stage2.AffineParserGuestDeclaration
import FormLang.Stage2.AffineParserGuestImage

/-! Total source and Form executions of slot 14. The entry state may
have arbitrary registers, old status cells, token scratch, and old output.
Only staged words and the bounds enforced before invocation are used. -/
namespace FormLang.Stage2.AffineParserGuest
open AffineSource AffineCheck SelfHost

/-- Rejection leaves zero published words. We do not prescribe which
error diagnostic is chosen when multiple checks fail. -/
def Result (m : Mem) (text image : List Nat) : Prop :=
  match parse text image with
  | none => m 524287 = 0
  | some f => Published m f

variable {s : St} {m : Mem} {image text : List Nat}

theorem Result.zero_iff (h : Result m text image) : m 524287 = 0 ↔ parse text image = none := by
  unfold Result at h
  cases eq : parse text image with
  | none => rw [eq] at h; exact iff_of_true h rfl
  | some f =>
    rw [eq] at h
    rw [h.1]
    exact iff_of_false (by simp [Frame.words]) (by simp)

theorem Result.success (h : Result m text image) (positive : m 524287 ≠ 0) :
    ∃ f, parse text image = some f ∧ Published m f := by
  cases eq : parse text image with
  | none => exact (positive (h.zero_iff.mpr eq)).elim
  | some f => exact ⟨f,rfl,by unfold Result at h; rw [eq] at h; exact h⟩

private theorem refused (reject : Rejected B.entry s) (bad : ¬∃ f, Source text image f) :
    ∃ t, Run B.entry s B.halt t ∧ Result t.mem text image := by
  obtain ⟨t,run,zero⟩ := reject
  exact ⟨t,run,by rw [Result,(parse_none_iff ..).mpr bad]; exact zero⟩

/-- Every input reaches the actual halt. The text bound, NUL exclusion
and ASCII bound are driver responsibilities. The image size, alignment,
opcodes, operands, token edges and full grammar are tested by the guest. -/
theorem run (words : ∀ i ∈ image, i < 2^64) (size : text.length ≤ 131072)
    (ascii : ∀ c ∈ text, 0 < c ∧ c < 128)
    (input : At s.mem 524288 ((image.length :: image) ++ (text ++ [0]))) :
    ∃ t, Run B.entry s B.halt t ∧ Result t.mem text image := by
  rcases image_run (s := s) words size input with ⟨reject,bad⟩ |
    ⟨u,code,head,pos,cap,img,zero,copied,data,base,ptr,start,first,tok,out,count⟩
  · exact refused reject fun ⟨f,src⟩ => bad ⟨f.code,src.nonempty,src.limit,src.image_eq⟩
  have ready : Payload u code := ⟨zero,by rw [← img]; exact copied,count,by rw [← img,out]⟩
  have width : image.length = 4*code.length := by rw [img,Isa.assemble_length,List.length_map]
  rw [← base] at data
  rcases text_run ready size ascii ptr start first tok (by omega) (by omega) data with
    ⟨reject,bad⟩ | ⟨r,ts,t,grammar,path,published⟩
  · exact refused (head.reject reject) fun ⟨f,src⟩ => bad ⟨f.out,f.terms,src.equation⟩
  · have src : Source text image ⟨code,r,ts⟩ := ⟨grammar,pos,cap,img⟩
    exact ⟨t,head.trans path,by rw [Result,(parse_iff ..).mpr src]; exact published⟩

/-- The source path simulates on the actual scalar-control lowering. No
successful parse, source-path witness or Form termination premise. -/
theorem form_run {code : List Isa.Instr} {initial : Isa.MSt}
    (lower : NamedControl.lower B.entry = some code)
    (words : ∀ i ∈ image, i < 2^64) (size : text.length ≤ 131072)
    (ascii : ∀ c ∈ text, 0 < c ∧ c < 128)
    (input : At initial.mem 524288 ((image.length :: image) ++ (text ++ [0]))) :
    ∃ t c, Isa.Steps code 0 initial code.length t c ∧ Result t.mem text image := by
  obtain ⟨_,⟨c,path⟩,post⟩ := run (s := NamedScalar.view 16 initial) words size ascii input
  obtain ⟨t,exec,eq⟩ := NamedControl.lower_correct lower path
  rw [← eq] at post
  exact ⟨t,c,exec,post⟩

end FormLang.Stage2.AffineParserGuest
