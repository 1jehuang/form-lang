import FormLang.Stage2.FrontArithmetic

/-! Streaming serialization after source admission. The residual lexer carries
its own word bound. The final serialization bounds every intermediate write
cursor, including a speculative zero padding cell in `numEmit`. -/
namespace FormLang.Stage2.FrontSafe
open Isa Front SelfHost SelfHost.Stage1 SafeLink Backend.Rv64

private def loop := Stmt.whilenz 3 (body ⨾ addI 1 1 8 ⨾ ldI 3 1)

private theorem next_words {c : Nat} {cs : List Nat} {a : Option Nat} {x : X}
    (fit : ∀ n, Tok.num n ∈ lexGo (c :: cs) a → n < 2^64) :
    ∀ n, Tok.num n ∈ lexGo cs (charStep c (a,x)).1 → n < 2^64 := by
  intro n hn
  apply fit n
  simp only [charStep] at hn
  simp only [lexGo]
  split <;> rename_i hd
  · simpa only [ite_eq_left hd] using hn
  · simp only [ite_eq_right hd] at hn
    exact List.mem_append_right _ (List.mem_append_right _ hn)

private theorem scan
    {text : List Nat} {p : Stmt} (hp : parse text = some p) (len : text.length ≤ Resource.maxText)
    (cs : List Nat) (hz : ∀ c ∈ cs, c ≠ 0) (small : ∀ c ∈ cs, c < 2^32)
    (s : MSt) (a : Option Nat) (x : X) (rep : Rep a x s)
    (input : At s.mem (s.regs 1) (cs ++ [0])) (loaded : s.regs 3 = s.mem (s.regs 1))
    (lo : 0x1200 ≤ s.regs 1) (cap : s.regs 1 + cs.length < IN)
    (fit : ∀ n, Tok.num n ∈ lexGo cs a → n < 2^64)
    (tail : fin cs (a,x) = fin text (none,⟨0,0,[]⟩)) :
    ∃ t, Run (loop ⨾ body) s t ∧ At t.mem IN (ser p) ∧ t.regs 2 = IN + (ser p).length := by
  have capacity (s : MSt) (a : Option Nat) (x : X) (cs : List Nat)
      (rep : Rep a x s) (hz : ∀ c ∈ cs, c ≠ 0) (input : At s.mem (s.regs 1) (cs ++ [0]))
      (cap : s.regs 1 + cs.length < IN) (tail : fin cs (a,x) = fin text (none,⟨0,0,[]⟩))
      (loaded : s.regs 3 = s.mem (s.regs 1)) : s.regs 2 + 8 < Resource.memoryEnd := by
    have head : s.regs 3 = (cs ++ [0]).headD 0 := by
      cases cs <;> exact loaded.trans (At_cons.mp input).1
    have inv : LoopInv text s.mem cs.length s := ⟨cs,a,x,rfl,hz,input,cap,head,rep,tail,fun _ _ => rfl⟩
    have bound := (Resource.frontend_cursors hp len inv).2.2.2
    unfold OUT at bound; unfold Resource.memoryEnd; omega
  induction cs generalizing s a x with
  | nil =>
    have room := capacity _ _ _ _ rep hz input cap tail loaded
    have zero : s.regs 3 = 0 := loaded.trans (At_cons.mp input).1
    have safe := FrontArithmetic.body_ok rep (by rw [zero]; decide) room (by rw [zero]; intro h; contradiction)
    have last := (body_spec 0 a x s rep zero).1
    have done : (charStep 0 (a,x)).2 = ⟨0,0,ser p⟩ := tail.trans (fin_lex_parse hp)
    rw [done] at last
    exact ⟨_,.seq (.w_z zero) (.lf LF_body safe),last.out,last.q⟩
  | cons c cs ih =>
    have room := capacity _ _ _ _ rep hz input cap tail loaded
    have read : s.regs 3 = c := loaded.trans (At_cons.mp input).1
    have nz : s.regs 3 ≠ 0 := fun h => hz c (by simp) (read.symm.trans h)
    have digit : isDigit c = true → a.getD 0 * 10 + (c - 48) < 2^64 := by
      intro hd
      simp only [lexGo,ite_eq_left hd] at fit
      exact Resource.lex_acc_bound _ _ fit
    have safe := FrontArithmetic.body_ok rep (by rw [read]; exact small c (by simp)) room (by rw [read]; exact digit)
    obtain ⟨rep',ptr,_,frame⟩ := body_spec c a x s rep read
    let u := lrun body s
    let v := execB (.ld 3 1) (execB (.add 1 1 8) u)
    have inc : u.regs 1 + u.regs 8 = s.regs 1 + 1 := by rw [show u.regs 1 = _ from ptr,rep'.one]
    rw [List.length_cons] at cap
    have lt : u.regs 1 + u.regs 8 < IN := by omega
    have step : Run (body ⨾ addI 1 1 8 ⨾ ldI 3 1) s v :=
      .seq (.lf LF_body safe) (.seq (.basic (Nat.lt_trans lt (by decide : IN < 2^64)))
        (.basic ⟨by change _ ≤ u.regs 1 + u.regs 8; omega, Nat.lt_trans lt (by decide : IN < Resource.memoryEnd)⟩))
    have vrep : Rep (charStep c (a,x)).1 (charStep c (a,x)).2 v := by
      apply rep_regs (st' := v) rep' rfl; intro r h1 h3; simp [v,u,execB,h1,h3]
    have vp : v.regs 1 = s.regs 1 + 1 := inc
    have rest : At v.mem (v.regs 1) (cs ++ [0]) := by
      rw [vp]; exact At_frame_lt (At_cons.mp input).2 frame (by simp; omega)
    obtain ⟨out,run,result⟩ := ih (fun d h => hz d (by simp [h]))
      (fun d h => small d (by simp [h])) v _ _ vrep rest rfl (by omega) (by omega) (next_words fit) tail
    cases run with
    | seq more finish => exact ⟨out,.seq (.w_nz nz step more) finish,result⟩

/-- The admitted source is serialized safely for arbitrary initial RAM and
registers, including zero padding and the final numeral at EOF. -/
theorem front_safe {cs : List Nat} {p : Stmt} (hp : parse cs = some p)
    (fit : Validated.WordsFit cs) (hz : ∀ c ∈ cs, c ≠ 0) (small : ∀ c ∈ cs, c < 2^32)
    (len : cs.length ≤ Resource.maxText) (s : MSt) (input : At s.mem TXT (cs ++ [0])) :
    ∃ t, Run front s t ∧ At t.mem IN (ser p) ∧ t.regs 2 = IN + (ser p).length := by
  let init := li 1 TXT ⨾ li 2 IN ⨾ li 8 1 ⨾ li 4 0 ⨾ li 5 0 ⨾ li 6 0 ⨾ li 7 0 ⨾ ldI 3 1
  let v := lrun init s
  have rep : Rep none ⟨0,0,[]⟩ v := ⟨rfl,rfl,rfl,rfl,by decide,rfl,rfl,At_nil _ _⟩
  obtain ⟨out,run,post⟩ := scan hp len cs hz small v _ _ rep input rfl (by decide : 0x1200 ≤ TXT) (Resource.layout hp len).text fit rfl
  refine ⟨out,?_,post⟩
  unfold front
  iterate 7 (refine Run.seq (.basic trivial) ?_)
  exact .seq (.basic (by decide : 0x1200 ≤ TXT ∧ TXT < Resource.memoryEnd)) run

end FormLang.Stage2.FrontSafe
