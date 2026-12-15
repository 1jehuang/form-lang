import FormLang.Stage2.Validated
import FormLang.Stage2.ValidatedArithmetic

/-! Dynamic safety of the whole validator. The number of pending statements
can grow by at most one per consumed character, even before a parse failure.
A failed check stops without advancing the input pointer. -/
namespace FormLang.Stage2.Validated
open Isa Front SelfHost SelfHost.Stage1 Program SafeLink Backend.Rv64

private def scanBody := Stmt.seq character.stmt advance.stmt
private def scanning := Stmt.whilenz 3 scanBody

private theorem finish_free : LoopFree finish.stmt = true := by
  simp [finish,Program.seq,branch,nop,fail,Program.li,Stmt.skip,LoopFree,free_flush]

private theorem scan_safe
    (cs : List Nat) (hz : ∀ c ∈ cs, c ≠ 0) (small : ∀ c ∈ cs, c < 2^32)
    (s : MSt) (q : Q) (a : Option Nat) (d : Data s q a) (good : q ≠ .bad)
    (input : At s.mem (s.regs 1) (cs ++ [0])) (loaded : s.regs 3 = s.mem (s.regs 1))
    (cap : s.regs 1 + cs.length < IN) (lo : 0x1200 ≤ s.regs 1)
    (slots : s.regs 6 + cs.length ≤ Resource.maxText+1) :
    ∃ u, Run scanning s u ∧ OK finish.stmt u := by
  induction cs generalizing s q a with
  | nil => exact ⟨s,.w_z (loaded.trans (At_cons.mp input).1),finish_ok d good⟩
  | cons c cs ih =>
    obtain ⟨head,tail⟩ := At_cons.mp input
    have read := loaded.trans head
    have nz : s.regs 3 ≠ 0 := read ▸ hz c (by simp)
    rw [List.length_cons] at cap slots
    obtain ⟨safe,grow⟩ := character_ok d good (by rw [read]; exact small c (by simp))
      (by unfold Resource.maxText at slots; omega)
    have run := Run.lf free_character safe
    have post := character_spec s q a cs d good
    unfold CharPost at post
    generalize lrun character.stmt s = u at run grow post
    obtain ⟨mem,ptr,r,b,du,_⟩ := post
    by_cases bad : r = .bad
    · have fail : u.regs 23 ≠ 0 := fun z => du.rep.status.mp z bad
      let v := execB (.li 3 0) u
      have stop : v.regs 23 ≠ 0 := fail
      have body : Run scanBody s v := .seq run (.ifz_nz fail (.basic trivial))
      refine ⟨v,.w_nz nz body (.w_z rfl),?_⟩
      simp only [finish,branch,OK,ite_eq_right stop,nop,Stmt.skip]
    · have pass := du.rep.status.mpr bad
      let v := execB (.ld 3 1) (execB (.add 1 1 8) u)
      have addr : u.regs 1 + u.regs 8 = s.regs 1 + 1 := by rw [ptr,du.one]
      have inc : v.regs 1 = s.regs 1 + 1 := addr
      have h : u.regs 1 + u.regs 8 < IN := by omega
      have addOK : Safe Resource.memoryEnd (.basic (.add 1 1 8)) u :=
        Nat.lt_trans h (by decide : IN < 2^64)
      have readOK : SafeAt Resource.memoryEnd (.basic (.ld 3 1)) (execB (.add 1 1 8) u) :=
        ⟨by change _ ≤ u.regs 1 + u.regs 8; omega, Nat.lt_trans h (by decide : IN < Resource.memoryEnd)⟩
      have body : Run scanBody s v := .seq run (.ifz_z pass (.seq (.basic addOK) (.basic readOK)))
      have dv : Data v r b := ⟨du.rep.frame rfl rfl rfl rfl rfl rfl rfl,du.zero,du.one,
        du.value,du.flag,du.small⟩
      have hv : v.mem = s.mem := mem
      obtain ⟨out,loop,done⟩ := ih (fun x hx => hz x (by simp [hx])) (fun x hx => small x (by simp [hx]))
        v r b dv bad (by rw [hv,inc]; exact tail) rfl (by omega) (by omega)
        (by change u.regs 6 + cs.length ≤ _; omega)
      exact ⟨out,.w_nz nz body loop,done⟩

/-- Safety and parser agreement on any framed source, with arbitrary initial RAM. -/
theorem safe_check
    (cs : List Nat) (hz : ∀ c ∈ cs, c ≠ 0) (small : ∀ c ∈ cs, c < 2^32)
    (len : cs.length ≤ Resource.maxText) (s : MSt) (input : At s.mem TXT (cs ++ [0])) :
    ∃ t, Run (Sys.gen check) s t ∧ t.mem = s.mem ∧
      (t.regs 23 = 0 ↔ (parse cs).isSome = true ∧ WordsFit cs) := by
  have cap : TXT + cs.length < IN := by unfold TXT IN; unfold Resource.maxText at len; omega
  have initial : OK init.stmt s := by
    simp only [init,Program.seq,Program.li,load,OK,SafeAt,lrun,execB,upd_apply,Nat.reduceEqDiff,
      ↓reduceIte,true_and]
    decide
  let v := lrun init.stmt s
  have d : Data v (.args 1 0) none := ⟨⟨rfl,rfl,rfl,by decide⟩,rfl,rfl,rfl,rfl,by decide⟩
  obtain ⟨u,loop,done⟩ := scan_safe cs hz small v _ _ d (by simp) input rfl cap (by decide : 0x1200 ≤ TXT)
    (by change 1 + cs.length ≤ _; omega)
  have e : Run (Sys.gen check) s (lrun finish.stmt u) := by
    rw [check_gen]
    exact .seq (.lf rfl initial) (.seq loop (.lf finish_free done))
  obtain ⟨_,ev⟩ := e.eval
  obtain ⟨out,_,ref,post⟩ := check_spec cs hz s input cap
  exact ⟨_,e,(ev.det ref).1.symm ▸ post⟩

end FormLang.Stage2.Validated
