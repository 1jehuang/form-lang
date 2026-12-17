import FormLang.Stage2.HostedCompileAssembleCopy

/-!
# Slot 23 decision on an arbitrary command-8 reply

Only the total and split are consulted before the copies. A zero total
leaves 35, even if the service wrote a nonzero split. All later rejections
leave 99. The state at each exit records exactly which stores occurred.
-/
namespace FormLang.Stage2.HostedCompile.Assemble
open SelfHost ProofDriver
open HostedProof (Guest Reset Dispatch)

variable {s : St} {m g : RAM} {xs : List Nat}

def withTotal (s : St) (g : RAM) : St := setReg (store s 75 35) R.n (g 524287)

def withSplit (s : St) (g : RAM) : St := setReg (store (withTotal s g) 75 99) R.left (g 524285)

def withSize (s : St) (g : RAM) : St := setReg (withSplit s g) R.n (g 524287 - g 524285)

def planMem (s : St) (g : RAM) : RAM := Isa.upd (withSize s g).mem 8500000 (g 524285)

def words (g : RAM) := read g 1048576 (g 524285)

def text (g : RAM) := read g (1048576 + g 524285) (g 524287 - g 524285)

/-- `ys` is only the prefix actually copied, while `n` describes the full request. -/
def placed (s : St) (g : RAM) (ws ys : List Nat) : St :=
  let m := write (planMem s g) 8500003 ws
  let u := counter (withSize s g) m ws.length
  counter (setReg u R.q (17825792 + g 524285)) (write m 3500000 ys) ys.length

/-- The case order distinguishes rejection before and after `n = n - left`. -/
def result (s : St) (g : RAM) : Code × St :=
  if g 524287 = 0 then (B.halt,withTotal s g)
  else if g 524285 > 65536 ∨ g 524287 ≤ g 524285 then (B.halt,withSplit s g)
  else if g 524287 - g 524285 > 131072 then (B.halt,withSize s g)
  else (textExit (text g),placed s g (words g) (copied (text g)))

private theorem guestRead (h : Guest m g) (a n : Nat) (bound : a + n ≤ 16777216) :
    At m (16777216 + a) (read g a n) := by
  intro i hi
  have lt : i < n := by simpa only [read_length] using hi
  rw [Nat.add_assoc,h _ (by omega)]
  exact read_at i hi

private theorem assignValue {s t : St} {p q : Code} {e : NamedScalar.Expr 23 true}
    {r : Fin 23} {v : Nat} (safe : HostPort.SafeExpr e s) (value : e.eval s = v)
    (tail : Run p (setReg s r v) q t []) : Run (.scalar (.assign r e) :: p) s q t [] :=
  Run.assign safe (value.symm ▸ tail)

private theorem copies (serial : s.regs R.serial = 17825792) (guest : Guest s.mem g)
    (plan : g 524285 ≤ 65536) (split : g 524285 < g 524287)
    (bound : g 524287 - g 524285 ≤ 131072) :
    Run B.save_plan (counter (withSize s g) (planMem s g) 0) (textExit (text g))
      (placed s g (words g) (copied (text g))) [] := by
  have intact : Guest (planMem s g) g :=
    ((guest.low (by decide) 35).low (by decide) 99).low (by decide) _
  have wl : (words g).length = g 524285 := read_length
  have cl : (text g).length = g 524287 - g 524285 := read_length
  have data : At (planMem s g) 17825792 (words g) := guestRead intact 1048576 _ (by omega)
  let m := write (planMem s g) 8500003 (words g)
  let u := counter (withSize s g) m (words g).length
  let v := setReg u R.q (17825792 + g 524285)
  have first : Run B.save_plan (counter (withSize s g) (planMem s g) 0) B.sys_text u [] :=
    savePlan _ serial data wl.symm (by omega)
  have add : u.regs R.serial + u.regs R.left = 17825792 + g 524285 :=
    congrArg (· + g 524285) serial
  have small : u.regs R.serial + u.regs R.left < 2^64 := by omega
  have setup : Run B.sys_text u B.assemble_output (counter v m 0) [] :=
    assignValue ⟨trivial,trivial,small⟩ add (Run.assign trivial (Run.label Run.refl))
  have addr : v.regs R.q = 17825792 + g 524285 := rfl
  have bytes : At m (v.regs R.q) (text g) := by
    rw [addr,show (17825792 : Nat) = 16777216 + 1048576 by decide,Nat.add_assoc]
    exact write_preserves (guestRead intact _ _ (by omega)) (.inr (by omega))
  exact Run.silentThen first (Run.silentThen setup
    (copyOutput v (by omega) (by omega) bytes cl.symm (by omega) (by omega)))

/-- Real header loads at `base - 1` and `base - 3`, in order. In particular
no bound on the guest's total or split is a precondition of the path. -/
theorem resume (base : s.regs R.base = 17301504) (serial : s.regs R.serial = 17825792)
    (guest : Guest s.mem g) : Run B.after_309 s (result s g).1 (result s g).2 [] := by
  have one : s.regs R.base - 1 < 33554432 := by omega
  have three : s.regs R.base - 3 < 33554432 := by omega
  have total : (store s 75 35).mem (s.regs R.base - 1) = g 524287 := by
    rw [base]
    exact guest.low (k := 75) (by decide) 35 524287 (by decide)
  have cut : (store (withTotal s g) 75 99).mem (s.regs R.base - 3) = g 524285 := by
    rw [base]
    exact (guest.low (k := 75) (by decide) 35).low (k := 75) (by decide) 99 524285 (by decide)
  refine Run.slot (assignValue ⟨⟨trivial,trivial⟩,one⟩ total ?_)
  unfold result
  by_cases zero : g 524287 = 0
  · rw [ite_eq_left zero]
    exact Run.yes (l := .halt) (decide_eq_true zero) trivial trivial Run.refl
  rw [ite_eq_right zero]
  refine Run.no (decide_eq_false zero) trivial trivial
    (Run.slot (assignValue ⟨⟨trivial,trivial⟩,three⟩ cut ?_))
  by_cases large : g 524285 > 65536
  · rw [ite_eq_left (show g 524285 > 65536 ∨ g 524287 ≤ g 524285 from .inl large)]
    exact Run.yes (l := .halt) (decide_eq_true large) trivial trivial Run.refl
  refine Run.no (decide_eq_false large) trivial trivial ?_
  by_cases short : g 524287 ≤ g 524285
  · rw [ite_eq_left (show g 524285 > 65536 ∨ g 524287 ≤ g 524285 from .inr short)]
    exact Run.yes (l := .halt) (decide_eq_true short) trivial trivial Run.refl
  rw [ite_eq_right (not_or_intro large short)]
  refine Run.no (decide_eq_false short) trivial trivial (Run.assign ⟨trivial,trivial⟩ ?_)
  by_cases long : g 524287 - g 524285 > 131072
  · rw [ite_eq_left long]
    exact Run.yes (l := .halt) (decide_eq_true long) trivial trivial Run.refl
  rw [ite_eq_right long]
  exact Run.no (decide_eq_false long) trivial trivial (Run.slot (Run.assign trivial
    (Run.label (copies serial guest (by omega) (by omega) (by omega)))))

/-- End-to-end control for every reply `g`. `result` computes both the
actual continuation and the complete state, even on a partial Sys copy. -/
theorem run (pre : Input s xs) (g : RAM) :
    ∃ r d, Run B.language s (result (returned s xs g) g).1 (result (returned s xs g) g).2 [r,d] ∧
      Reset r ∧ Dispatch 8 (write (fun _ => 0) 524288 xs) g d := by
  obtain ⟨r,d,path,reset,call⟩ := invoke pre g
  exact ⟨r,d,Run.thenSilent path (resume pre.base pre.serial (returned_guest s xs g)),reset,call⟩

end FormLang.Stage2.HostedCompile.Assemble
