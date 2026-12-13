import FormLang.Stage2.NativeLiteralRuntime

/-! Register refinement of the bit scan and rounded division by 4096. -/
namespace FormLang.Stage2.NativeLiteral.Runtime
open Isa SelfHost.Stage1 NativeEncoding NativeRuntime

local infixr:30 " >>> " => Stmt.seq
def imm (r n : Nat) := Stmt.basic (.li r n)
def add (r a b : Nat) := Stmt.basic (.add r a b)
def sub (r a b : Nat) := Stmt.basic (.sub r a b)
def copy (r a : Nat) := imm r 0 >>> add r r a

def scanStep :=
  add 13 13 13 >>> sub 8 16 14 >>>
  Stmt.ifz 8 (sub 14 14 16 >>> add 13 13 9) .skip >>>
  add 14 14 14 >>> sub 15 15 9

def finish :=
  copy 8 13 >>> doubleStmt 12 >>> sub 6 5 8 >>>
  imm 8 2048 >>> sub 8 8 6 >>> Stmt.ifz 8 (add 13 13 9) .skip

def divide :=
  imm 13 0 >>> copy 14 5 >>> imm 15 51 >>> imm 16 (2^62) >>> imm 9 1 >>>
  Stmt.whilenz 15 scanStep >>> finish

/-- The live registers crossing a division. -/
structure Live (s t : MSt) : Prop where
  mem : t.mem = s.mem
  ptr : t.regs 2 = s.regs 2
  sign : t.regs 3 = s.regs 3
  rd : t.regs 4 = s.regs 4
  input : t.regs 5 = s.regs 5
  a : t.regs 18 = s.regs 18
  b : t.regs 19 = s.regs 19
  c : t.regs 20 = s.regs 20

private structure Inv (s : MSt) (k : Nat) (t : MSt) : Prop extends Live s t where
  one : t.regs 9 = 1
  bit : t.regs 16 = 2^62
  count : t.regs 15 + k = 51
  q : t.regs 13 = (scan (s.regs 5) k).1
  r : t.regs 14 = (scan (s.regs 5) k).2

private theorem step (s t : MSt) (k : Nat) (inv : Inv s k t) (nz : t.regs 15 ≠ 0) :
    Inv s (k+1) (lrun scanStep t) := by
  rcases inv with ⟨⟨m,p,g,d,x,a,b,c⟩,one,bit,count,q,r⟩
  by_cases h : 2^62 ≤ (scan (s.regs 5) k).2
  · have e : 2^62 - (scan (s.regs 5) k).2 = 0 := by omega
    constructor
    · constructor <;> simp [scanStep,add,sub,lrun,execB,bit,r,e,m,p,g,d,x,a,b,c]
    all_goals simp [scanStep,add,sub,lrun,execB,bit,r,e,one,q,scan,h] <;> omega
  · have e : 2^62 - (scan (s.regs 5) k).2 ≠ 0 := by omega
    constructor
    · constructor <;> simp [scanStep,add,sub,lrun,execB,bit,r,e,m,p,g,d,x,a,b,c]
    all_goals simp [scanStep,add,sub,lrun,execB,bit,r,e,one,q,scan,h] <;> omega

private theorem scan_run (s t : MSt) (k n : Nat) (inv : Inv s k t) (count : t.regs 15 = n) :
    Runs (.whilenz 15 scanStep) t (Inv s 51) := by
  induction n generalizing t k with
  | zero =>
    have h := inv.count
    have hk : k = 51 := by omega
    exact ⟨_,_,.w_z count, hk ▸ inv⟩
  | succ n ih =>
    have nz : t.regs 15 ≠ 0 := by omega
    have i := step s t k inv nz
    obtain ⟨u,c,e,hu⟩ := ih _ _ i (by have := i.count; have := inv.count; omega)
    obtain ⟨_,body⟩ := lrun_runs scanStep (by decide) t
    exact ⟨_,_,.w_nz nz body e,hu⟩


private theorem double_lrun (n : Nat) (s : MSt) :
    lrun (doubleStmt n) s = {s with regs := upd s.regs 8 (s.regs 8 * 2^n)} := by
  rw [← double_run]
  induction n with
  | zero => rfl
  | succ n ih => simp only [doubleStmt,lrun,srun,ih]

structure Result (s t : MSt) : Prop extends Live s t where
  hi : t.regs 13 = rounded (s.regs 5)
  lo : t.regs 6 = s.regs 5 % 4096

private theorem finish_run (s t : MSt) (inv : Inv s 51 t) (hx : s.regs 5 < 2^63) :
    Runs finish t (Result s) := by
  apply Runs.lf (by decide)
  rcases inv with ⟨⟨m,p,g,d,x,a,b,c⟩,one,bit,count,q,r⟩
  rw [scan_div _ hx] at q
  have rmod : s.regs 5 - s.regs 5/4096 * 2^12 = s.regs 5 % 4096 := by omega
  by_cases h : 2048 - s.regs 5 % 4096 = 0 <;> constructor
  all_goals first | (apply Live.mk <;> simp [finish,copy,imm,add,sub,lrun,execB,double_lrun,h,q,rmod,m,p,g,d,x,a,b,c]) | skip
  all_goals simp [finish,copy,imm,add,sub,lrun,execB,double_lrun,h,q,rmod,x,one,rounded_eq _ hx] <;> omega

theorem divide_run (s : MSt) (hx : s.regs 5 < 2^63) : Runs divide s (Result s) := by
  unfold divide
  iterate 5 (apply Runs.seq; apply Runs.lf (by decide))
  apply Runs.seq
  let init := lrun (imm 9 1) (lrun (imm 16 (2^62)) (lrun (imm 15 51)
    (lrun (copy 14 5) (lrun (imm 13 0) s))))
  have inv : Inv s 0 init := by
    constructor
    · constructor <;> rfl
    all_goals simp [init,imm,copy,add,lrun,execB,scan]
  exact (scan_run s init 0 51 inv rfl).mono (fun t i => finish_run s t i hx)

end FormLang.Stage2.NativeLiteral.Runtime
