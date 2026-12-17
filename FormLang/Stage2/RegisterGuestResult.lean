import FormLang.Stage2.RegisterGuestDecision

/-!
# Native status and packet equivalence for arbitrary input

The guest sees the prefix before the first NUL. It can therefore accept
a valid prefix followed by an invisible invalid suffix. Scanning RAM past
the permitted source span is not required. Only entry, seed identity and
actual instruction safety are needed for the forward result. A competing
terminal execution at any instruction count has the very same result.
-/
namespace FormLang.Stage2.RegisterGuest
open LinuxExec (State Window Entry stage view Steps returnIP)
open LinuxSeed (verify address imageBase)
open NamedScalar (sysA)
open NamedParse (Bytes)
open SelfHost (At)
open Simd.Relocation (Row)

variable {bs : Artifact.Bytes} {w : Window} {x y : State} {xs ws text : Bytes}
  {p : NamedControl.Program} {q : NamedVector.Program} {code : List Isa.Instr} {n a : Nat}
variable {s t u : St}

def visible (xs : Bytes) := xs.takeWhile (· != 0)

theorem visibility (xs : Bytes) : (∀ c ∈ visible xs, c ≠ 0) ∧
    ∃ rest, xs ++ [0] = (visible xs ++ [0]) ++ rest := by
  induction xs with
  | nil => exact ⟨by simp [visible],[],rfl⟩
  | cons x xs ih =>
    obtain ⟨clean,rest,eq⟩ := ih
    by_cases h : x = 0
    · subst x; exact ⟨by simp [visible],xs ++ [0],rfl⟩
    have take : visible (x :: xs) = x :: visible xs := by simp [visible,h]
    rw [take]
    exact ⟨List.forall_mem_cons.mpr ⟨h,clean⟩,rest,congrArg (x :: ·) eq⟩

theorem visible_input {m} (frame : At m 524288 (xs ++ [0])) :
    At m 524288 (visible xs ++ [0]) := by
  obtain ⟨_,_,eq⟩ := visibility xs
  rw [eq] at frame
  exact (SelfHost.Stage1.At_append.mp frame).1

theorem Run.terminal {a : Isa.MSt} (ok : verify bs = true)
    (h : Run B.entry (NamedScalar.view 23 a) B.halt t)
    (g : Run B.entry (NamedScalar.view 23 a) B.halt u) : t = u := by
  obtain ⟨_,_,left,l⟩ := h.complete ok
  obtain ⟨_,_,right,r⟩ := g.complete ok
  obtain ⟨rfl,_⟩ := Isa.Steps.det (Isa.fetch_end _) left right
  exact l.symm.trans r

theorem Invocation.report (call : Invocation bs w x y t) (ok : verify bs = true)
    (clean : ∀ c ∈ xs, c ≠ 0) (input : At (view w x).mem 524288 (xs ++ [0])) :
    Report xs (view w y).mem := by
  have run : Run B.entry (named w x) B.halt t := by
    obtain ⟨_,_,_,_,_,path,_⟩ := call.execution
    exact ⟨_,path⟩
  cases eq : translation xs with
  | none =>
    obtain ⟨u,path,h,k⟩ := reject (s := named w x) clean input eq
    cases Run.terminal ok run path
    exact Report.rejected eq ((call.ram _ (by decide)).trans h) ((call.ram _ (by decide)).trans k)
  | some pair =>
    obtain ⟨_,_⟩ := pair
    obtain ⟨_,made,_⟩ := translation_iff.mp eq
    obtain ⟨u,path,out⟩ := made.assemble (s := named w x) input
    cases Run.terminal ok run path
    exact made.report (call.finished out)

/-- No assumption that either language parses, the assembler returns a
nonzero total, or the supplied data is free of embedded NUL words. -/
theorem verified_decision (ok : verify bs = true) (entry : Entry w x) (safe : Safe w x)
    (input : At (view w x).mem 524288 (xs ++ [0])) :
    ∃ y t, Invocation bs w x y t ∧ Report (visible xs) (view w y).mem := by
  have frame := visible_input input
  have clean := (visibility xs).1
  obtain ⟨t,run,_⟩ := decision (s := named w x) clean frame
  obtain ⟨y,call⟩ := verified_run ok entry safe run
  exact ⟨y,t,call,call.report ok clean frame⟩


theorem observed_decision {ip : Nat} (ok : verify bs = true) (entry : Entry w x) (safe : Safe w x)
    (input : At (view w x).mem 524288 (xs ++ [0])) (slot : address bs 8 = some (imageBase+a))
    (steps : Steps bs w.env a x ip y n) (stop : LinuxExec.Boundary ip) :
    ip = returnIP ∧ Report (visible xs) (view w y).mem := by
  obtain ⟨z,_,call,res⟩ := verified_decision ok entry safe input
  obtain ⟨rfl,rfl⟩ := call.endpoint ok slot steps stop
  exact ⟨rfl,res⟩

theorem replay_decision (ok : verify bs = true) (entry : Entry w x)
    (input : At (view w x).mem 524288 (xs ++ [0])) (slot : address bs 8 = some (imageBase+a))
    (checked : TermGuest.replay bs w.env n a x = some y) :
    Steps bs w.env a x returnIP y n ∧ Report (visible xs) (view w y).mem := by
  obtain ⟨steps,clean⟩ := (TermGuest.replay_iff ok).mp checked
  exact ⟨steps,(observed_decision ok entry (safe_of_return ok entry slot steps clean) input
    slot steps (.inl rfl)).2⟩

end FormLang.Stage2.RegisterGuest
