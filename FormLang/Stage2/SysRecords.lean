import FormLang.Stage2.SysCanonical

/-! Bounded raw assembly record traversal. r16 is a word cursor, r21 the
number of remaining words (not records). r23 is zero on acceptance, one on
failure. The complete-record path reads exactly four words before checking
them. A short tail is rejected before issuing another load. -/
namespace FormLang.Stage2.SysRecords
open Isa SelfHost SelfHost.Stage1 SysCodegen
local infixr:30 " >>> " => thenBlock

private def imm (d v : Nat) := Sys.setImm (Sys.arg d) v
private def sub (d a b : Nat) := Sys.setSub (Sys.arg d) (Sys.arg a) (Sys.arg b)
private def takeWord (d : Nat) := setLoad (Sys.arg d) (Sys.arg 16) >>>
  Sys.setAdd (Sys.arg 16) (Sys.arg 16) (Sys.arg 24)
private def readFour := takeWord 17 >>> takeWord 18 >>> takeWord 19 >>> takeWord 20
private def fail := imm 23 1 >>> imm 21 0
private def update := Sys.ifZero (Sys.arg 23) (sub 21 21 25) (imm 21 0)
private def body := sub 22 25 21 >>> Sys.ifZero (Sys.arg 22)
  (readFour >>> SysCanonical.check >>> update) fail
private def setup := imm 23 0 >>> imm 24 1 >>> imm 25 4

def scan := setup >>> Sys.whileNz (Sys.arg 21) body

private def bodyStmt := Stmt.seq (.basic (.sub 22 25 21)) (.ifz 22
  (.seq (Sys.gen readFour) (.seq (Sys.gen SysCanonical.check) (Sys.gen update))) (Sys.gen fail))

private theorem code : Sys.gen scan = .seq (Sys.gen setup) (.whilenz 21 bodyStmt) := by
  have small (p : Sys.Sys Unit) (h : ∀ g, p g = ((), {g with code := append g.code (Sys.gen p)})) :
      Emits p (Sys.gen p) := by unfold Emits; exact h
  have updCode : Emits update (Sys.gen update) := branch_ok (Sys.arg 23) (emit_ok _) (emit_ok _)
  have bodyCode : Emits body bodyStmt := seq_ok (emit_ok _) (branch_ok (Sys.arg 22)
    (seq_ok (small readFour (by intro; rfl)) (seq_ok SysCanonical.check_emits updCode))
    (small fail (by intro; rfl)))
  exact emits_gen (seq_ok (small setup (by intro; rfl)) (loop_ok (Sys.arg 21) bodyCode)) 16

private def Inv (s : MSt) (ws : List Nat) := At s.mem (s.regs 16) ws ∧ s.regs 21 = ws.length ∧
    s.regs 23 = 0 ∧ s.regs 24 = 1 ∧ s.regs 25 = 4

private theorem read {s : MSt} {op a b c : Nat} {ws : List Nat}
    (atInput : At s.mem (s.regs 16) (op::a::b::c::ws)) (one : s.regs 24 = 1) :
    let v := lrun (Sys.gen readFour) s
    v.mem = s.mem ∧ v.regs 16 = s.regs 16+4 ∧ v.regs 17 = op ∧ v.regs 18 = a ∧
    v.regs 19 = b ∧ v.regs 20 = c ∧ v.regs 21 = s.regs 21 ∧ v.regs 24 = 1 ∧
    v.regs 25 = s.regs 25 ∧ At v.mem (v.regs 16) ws := by
  simp only [At_cons] at atInput
  obtain ⟨x,y,z,w,tail⟩ := atInput
  simp only [show Sys.gen readFour = .seq (.seq (.basic (.ld 17 16)) (.basic (.add 16 16 24)))
    (.seq (.seq (.basic (.ld 18 16)) (.basic (.add 16 16 24)))
      (.seq (.seq (.basic (.ld 19 16)) (.basic (.add 16 16 24)))
        (.seq (.basic (.ld 20 16)) (.basic (.add 16 16 24))))) from rfl]
  simp [lrun,execB,upd,one,x,y,z,w,tail]

private def Post (s : MSt) (ws : List Nat) (out : MSt) :=
  out.mem = s.mem ∧ out.regs 21 = 0 ∧
  out.regs 23 = (if PrefixCheck.records ws then 0 else 1) ∧
  s.regs 16 ≤ out.regs 16 ∧ out.regs 16 ≤ s.regs 16 + ws.length ∧
  (PrefixCheck.records ws → out.regs 16 = s.regs 16 + ws.length)

private theorem full {s : MSt} {op a b c : Nat} {ws : List Nat}
    (h : Inv s (op::a::b::c::ws)) :
    Runs bodyStmt s fun t => t.mem = s.mem ∧ t.regs 16 = s.regs 16+4 ∧
      if PrefixCheck.canonical op a b c then Inv t ws else t.regs 21 = 0 ∧ t.regs 23 = 1 := by
  obtain ⟨input,len,_,one,four⟩ := h
  simp only [List.length_cons] at len
  let pre := execB (.sub 22 25 21) s
  have zero : pre.regs 22 = 0 := by simp [pre,execB,upd,four,len]
  obtain ⟨_,load⟩ := lrun_runs (Sys.gen readFour) rfl pre
  have data := read (s := pre) (op := op) (a := a) (b := b) (c := c) (ws := ws) input one
  obtain ⟨v,_,test,mem,regs⟩ := SysCanonical.check_spec (lrun (Sys.gen readFour) pre)
  obtain ⟨_,done⟩ := lrun_runs (Sys.gen update) rfl v
  refine ⟨_,_,.seq .basic (.ifz_z zero (.seq load (.seq test done))),?_⟩
  generalize lrun (Sys.gen readFour) pre = u at data mem regs
  obtain ⟨ma,ptr,tag,x,y,z,count,one',four',tail⟩ := data
  have eq : pre.regs 21 = s.regs 21 := rfl
  have ec : pre.regs 16 = s.regs 16 := rfl
  have ef : pre.regs 25 = s.regs 25 := rfl
  rw [tag,x,y,z] at regs
  rw [eq,len] at count
  rw [ef,four] at four'
  change u.mem = s.mem at ma
  rw [ec] at ptr
  have emitted : Sys.gen update = .ifz 23 (.basic (.sub 21 21 25)) (.basic (.li 21 0)) := rfl
  cases valid : PrefixCheck.canonical op a b c <;>
    simp [emitted,lrun,execB,Inv,regs,valid,upd,mem,count,four',one',ma,ptr] at tail ⊢
  exact tail

private theorem short {s : MSt} {ws : List Nat} (h : Inv s ws) (lt : ws.length < 4) :
    Runs bodyStmt s fun t => t.mem = s.mem ∧ t.regs 16 = s.regs 16 ∧
      t.regs 21 = 0 ∧ t.regs 23 = 1 := by
  let pre := execB (.sub 22 25 21) s
  have nz : pre.regs 22 ≠ 0 := by
    simp only [pre,execB,upd,ite_true,h.2.1,h.2.2.2.2]; omega
  exact ⟨_,_,.seq .basic (.ifz_nz nz (.seq .basic .basic)),rfl,rfl,rfl,rfl⟩

private theorem loop : ∀ (ws : List Nat) (s : MSt), Inv s ws →
    Runs (.whilenz 21 bodyStmt) s (Post s ws)
  | [], s, h => ⟨s,_,.w_z h.2.1,rfl,h.2.1,h.2.2.1,by simp⟩
  | op::a::b::c::ws,s,h => by
    have nz : s.regs 21 ≠ 0 := by simp [h.2.1]
    obtain ⟨v,_,step,mem,ptr,check⟩ := full h
    cases valid : PrefixCheck.canonical op a b c with
    | false =>
      simp [valid] at check
      refine ⟨v,_,.w_nz nz step (.w_z check.1),?_⟩
      simp [Post,PrefixCheck.records,valid,mem,ptr,check]
    | true =>
      simp [valid] at check
      obtain ⟨u,_,run,hm,count,status,lo,hi,endp⟩ := loop ws v check
      refine ⟨u,_,.w_nz nz step run,hm.trans mem,count,?_,by omega,?_,?_⟩
      · simpa [PrefixCheck.records,valid] using status
      · simp only [List.length_cons]; omega
      · simp only [PrefixCheck.records,valid,Bool.true_and,List.length_cons]
        intro ok; have := endp ok; omega
  | [_],s,h | [_,_],s,h | [_,_,_],s,h => by
    obtain ⟨v,_,step,mem,ptr,count,status⟩ := short h (by simp)
    exact ⟨v,_,.w_nz (by simp [h.2.1]) step (.w_z count),mem,count,status,by simp [ptr,PrefixCheck.records]⟩

/-- A malformed record never causes publication of a successful status.
This is a word-machine contract; native callers must separately establish
finite-word cursor arithmetic and accessibility of the input span. -/
theorem scan_spec (ws : List Nat) (s : MSt) (input : At s.mem (s.regs 16) ws)
    (count : s.regs 21 = ws.length) :
    Runs (Sys.gen scan) s fun out => out.mem = s.mem ∧ out.regs 21 = 0 ∧
      out.regs 23 = (if PrefixCheck.records ws then 0 else 1) ∧
      s.regs 16 ≤ out.regs 16 ∧ out.regs 16 ≤ s.regs 16 + ws.length ∧
      (PrefixCheck.records ws → out.regs 16 = s.regs 16 + ws.length) := by
  rw [code]
  obtain ⟨_,init⟩ := lrun_runs (Sys.gen setup) rfl s
  obtain ⟨out,c,run,post⟩ := loop ws (lrun (Sys.gen setup) s) ⟨input,count,rfl,rfl,rfl⟩
  exact ⟨out,_,.seq init run,post⟩

theorem compiled (ws : List Nat) (s : MSt) (input : At s.mem (s.regs 16) ws)
    (count : s.regs 21 = ws.length) :
    let image := compile (Sys.gen scan)
    ∃ out cost, Steps image 0 s image.length out cost ∧ out.mem = s.mem ∧
      s.regs 16 ≤ out.regs 16 ∧ out.regs 16 ≤ s.regs 16 + ws.length ∧
      (out.regs 23 = 0 ↔ ∃ code, decodeAll ws = some code ∧ assemble code = ws) := by
  obtain ⟨out,_,ev,mem,_,status,lo,hi,_⟩ := scan_spec ws s input count
  refine ⟨_,_,Sys.sys_correct scan ev,mem,lo,hi,?_⟩
  rw [status,← PrefixCheck.records_iff]; simp

end FormLang.Stage2.SysRecords
