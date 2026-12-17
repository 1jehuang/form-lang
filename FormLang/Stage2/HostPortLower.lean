import FormLang.Stage2.HostPortBranch

/-!
# From named host paths to the real lowered instruction list

The address and value of the *last* row of a store are proved from the two
actual operand expansions. The memory observed by the dispatcher includes
that row even when it overwrote 9999 with its previous value. Control edges
resolve against the full program, not independently compiled fragments.
-/
namespace FormLang.Stage2.HostPort
open Isa (Instr MSt CodeAt)
open NamedScalar (State Line Expr view)
open NamedControl (Cmd Here Valid render size offset target)

variable {n : Nat} {p q r pre rest : List (Cmd n)} {s : MSt} {checked : Bool}
  {a b : State n} {es : List Event} {l : Cmd n} {x : NamedParse.Bytes}
  {code : List Instr} {k : Nat}

private theorem offset_next (eq : p = pre ++ l :: rest) : offset p rest = size pre + l.width := by
  rw [eq,offset,NamedControl.size_append,size]; omega

private theorem here_next (eq : p = pre ++ l :: rest) : Here p rest :=
  ⟨pre ++ [l], by rw [eq,List.append_assoc]; rfl⟩

private theorem lands (ok : Valid p) (defn : p = pre ++ .label x :: rest) :
    target p x = offset p rest := by
  rw [offset_next defn, show (Cmd.label (n := n) x).width = 0 by rfl, Nat.add_zero, defn]
  exact NamedControl.target_eq _ _ _ (defn ▸ ok.distinct)

private theorem store_head {addr e : Expr n true}
    (placed : CodeAt code k ((Line.store addr e).expand.code.map Instr.basic))
    (safe : checked = true → SafeExpr addr (view n s) ∧ SafeExpr e (view n s)) :
    ∃ mid pc i j, Trace checked code k s pc mid [] ∧
      Isa.fetch code pc = some (.basic (.st i j)) ∧
      pc + 1 = (↑(k + (Cmd.scalar (.store addr e)).width) : Int) ∧
      mid.regs i = addr.eval (view n s) ∧ mid.regs j = e.eval (view n s) ∧
      view n mid = view n s := by
  let pair : NamedControl.Test n := ⟨addr,.eq,e⟩
  have op := straight_operands pair safe
  have same : (Line.store addr e).expand.code =
      pair.operands ++ [.st pair.left.src pair.right.src] := rfl
  rw [same,List.map_append] at placed
  refine ⟨_,_,_,_,op.trace placed.left,placed.right.one,?_,pair.operands_correct s⟩
  simp [Cmd.width,Cmd.fixed,Cmd.uses,same,Int.add_assoc]

/-- The only conditional assumptions when `checked` is true are source
word bounds and safety of this *one* evaluated command. -/
theorem Step.simulate (one : Step p q a r b es) (ok : Valid p) (here : Here p q)
    (rep : view n s = a) (fits : checked = true → Fits a) (safe : checked = true → SafeHead q a) :
    Here p r ∧ ∃ t, Trace checked (render p) (offset p q) s (offset p r) t es ∧ view n t = b := by
  obtain ⟨before,eq⟩ := here
  subst a
  rw [NamedControl.offset_at eq]
  cases one with
  | @assign rest _ i e =>
    rw [offset_next eq]
    have path := (straight_assign i e safe fits).trace (NamedControl.code_at eq)
    exact ⟨here_next eq,_,path.cast rfl (Int.natCast_add ..).symm,((Line.assign i e).correct s).1⟩
  | @store rest _ addr e off =>
    rw [offset_next eq]
    obtain ⟨mid,pc,i,j,path,f,next,ra,rv,frame⟩ := store_head (addr := addr) (e := e)
      (s := s) (checked := checked) (NamedControl.code_at eq)
      (fun h => ⟨(safe h).1,(safe h).2.1⟩)
    have okSt : Ordinary checked (.basic (.st i j)) mid :=
      ⟨by change mid.regs i ≠ 9999; rw [ra]; exact off,
       fun h => by change mid.regs i < 33554432; rw [ra]; exact (safe h).2.2⟩
    have last : Trace checked (render p) pc mid (pc+1) (Isa.execB (.st i j) mid) [] :=
      .step f okSt .refl
    refine ⟨here_next eq,_,(path.trans last).cast rfl next,?_⟩
    rw [Isa.execB,ra,rv]
    exact congrArg (fun st => HostPort.store st (addr.eval (view n s)) (e.eval (view n s))) frame
  | @port rest _ addr e hit after =>
    rw [offset_next eq]
    obtain ⟨mid,pc,i,j,path,f,next,ra,rv,frame⟩ := store_head (addr := addr) (e := e)
      (s := s) (checked := checked) (NamedControl.code_at eq)
      (fun h => ⟨(safe h).1,(safe h).2.1⟩)
    have last := Trace.port (checked := checked) f (ra.trans hit) after .refl
    have memory : mid.mem = s.mem := congrArg State.mem frame
    rw [rv,memory] at last
    exact ⟨here_next eq,_,(path.trans last).cast rfl next,congrArg (serve · after) frame⟩
  | label =>
    rw [offset_next eq]
    exact ⟨here_next eq,_,.refl,rfl⟩
  | jump defn =>
    rw [← lands ok defn]
    exact ⟨here_next defn,_,edge_run (NamedControl.code_at eq),rfl⟩
  | @yes _ x _ _ _ test defn hit =>
    obtain ⟨t,path,frame⟩ := test_run test (k := size before) (dest := target p x)
      (NamedControl.code_at eq) safe fits
    rw [hit,ite_eq_left rfl,lands ok defn] at path
    exact ⟨here_next defn,t,path,frame⟩
  | @no x _ _ test miss =>
    obtain ⟨t,path,frame⟩ := test_run test (k := size before) (dest := target p x)
      (NamedControl.code_at eq) safe fits
    rw [miss,ite_eq_right (by decide),Nat.add_assoc] at path
    rw [offset_next eq]
    exact ⟨here_next eq,t,path,frame⟩

theorem Path.simulate (path : Path p q a r b es) (ok : Valid p) (here : Here p q) (rep : view n s = a) :
    Here p r ∧ ∃ t, Trace false (render p) (offset p q) s (offset p r) t es ∧ view n t = b := by
  induction path generalizing s with
  | refl => exact ⟨here,s,.refl,rep⟩
  | step one _ ih =>
    obtain ⟨next,mid,first,eq⟩ := one.simulate (checked := false) ok here rep (by simp) (by simp)
    obtain ⟨last,t,tail,result⟩ := ih next eq
    exact ⟨last,t,first.trans tail,result⟩

theorem SafePath.simulate (path : SafePath p q a r b es) (ok : Valid p) (here : Here p q)
    (rep : view n s = a) (fits : Fits a) (replies : Replies es) :
    Here p r ∧ ∃ t, Trace true (render p) (offset p q) s (offset p r) t es ∧ view n t = b := by
  induction path generalizing s with
  | refl => exact ⟨here,s,.refl,rep⟩
  | step one safe _ ih =>
    obtain ⟨next,mid,first,eq⟩ := one.simulate (checked := true) ok here rep (fun _ => fits) (fun _ => safe)
    have bounded := one.fits safe fits (fun _ h => replies _ (List.mem_append_left _ h))
    obtain ⟨last,t,tail,result⟩ := ih next eq bounded (fun _ h => replies _ (List.mem_append_right _ h))
    exact ⟨last,t,first.trans tail,result⟩

theorem Path.lower (path : Path p p (view n s) [] b es) (ok : NamedControl.lower p = some code) :
    ∃ t, Trace false code 0 s code.length t es ∧ view n t = b := by
  obtain ⟨valid,rfl⟩ := NamedControl.lower_iff.mp ok
  obtain ⟨_,t,run,result⟩ := path.simulate valid ⟨[],rfl⟩ (s := s) rfl
  exact ⟨t,run.cast (by simp [offset]) (by simp [offset,size,NamedControl.length_render]),result⟩

theorem SafePath.lower (path : SafePath p p (view n s) [] b es) (ok : NamedControl.lower p = some code)
    (fits : Fits (view n s)) (replies : Replies es) :
    ∃ t, Trace true code 0 s code.length t es ∧ view n t = b := by
  obtain ⟨valid,rfl⟩ := NamedControl.lower_iff.mp ok
  obtain ⟨_,t,run,result⟩ := path.simulate valid ⟨[],rfl⟩ (s := s) rfl fits replies
  exact ⟨t,run.cast (by simp [offset]) (by simp [offset,size,NamedControl.length_render]),result⟩

end FormLang.Stage2.HostPort
