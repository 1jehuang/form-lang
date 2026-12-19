import FormLang.Machine.TraceObservation
import FormLang.Machine.CheckStmt
import FormLang.Machine.CheckPort

/-! Check only the source, not the result of running the target. Stop *before*
    the first unprotected operation. Huge store footprints (including a REP
    count covering the whole word space) use modular interval arithmetic. -/
namespace FormLang.Machine.Preflight
open Proc Spine Supervisor Session EndToEnd

variable {i : Inputs} {f : File} {k : Kernel.Image} {w : World}

def apart (f : File) (ws : Bytes) : Bool := ws.all fun w =>
  decide (¬((0x122000 ≤ w.1.toNat ∧ w.1.toNat < 0x122040) ∨
            (0x123000 ≤ w.1.toNat ∧ w.1.toNat < 0x123280)) ∧
          (w.1.toNat < 0x100000 ∨ (text f).limit ≤ w.1.toNat))

theorem apart_iff {ws} : apart f ws = true ↔ Apart f ws := by
  simp only [apart,List.all_eq_true,decide_eq_true_eq,Apart,Guard.desc]

def here (f : File) (k : Kernel.Image) (top : Nat) (x : Out) : Bool :=
  match locate k x.pc with
  | some (.site s) => CheckStmt.check f top x s
  | some (.port o) => CheckPort.check f top x o
  | _ => true

theorem here_iff (elf : BootElf.accept f = true) {top x} :
    here f k top x = true ↔ Supervisor.Defined f k top x ∧ Guard.Here k x := by
  unfold here Supervisor.Defined Guard.Here
  cases locate k x.pc with
  | none => simp
  | some r => cases r <;> simp only [CheckStmt.exact_check,CheckPort.exact_check elf] <;>
      simp [Guard.Protect]

def check (f : File) (k : Kernel.Image) (s : State Out) (e : Session.Input) : Bool :=
  match s.out.next with
  | .inside x => here f k s.top x
  | .outside (.user u) m =>
    match e.user u m s.out.bank with
    | some r => apart f r.writes
    | none => true
  | .outside _ _ => true

theorem check_iff (elf : BootElf.accept f = true) {s e} :
    check f k s e = true ↔ Session.Allowed f k s e := by
  unfold check Session.Allowed
  cases s.out.next with
  | inside x => exact here_iff elf
  | outside dst m =>
    cases dst with
    | user u => cases hu : e.user u m s.out.bank <;> simp [hu,apart_iff]
    | _ => simp

structure Stop where
  index : Nat
  state : State Out

def scan (f : File) (k : Kernel.Image) (env : Nat → Session.Input)
    (s : State Out) (pos : Nat) : Nat → Stop
  | 0 => ⟨pos,s⟩
  | n+1 =>
    let e := env pos
    if check f k s e then scan f k env (advance k e s) (pos+1) n else ⟨pos,s⟩

def first (f : File) (k : Kernel.Image) (w : World) (n : Nat) :=
  scan f k w.input (spec f k w 0) 0 n

structure Interval (f : File) (k : Kernel.Image) (w : World) (lo hi : Nat) (z : Stop) : Prop where
  low : lo ≤ z.index
  high : z.index ≤ hi
  atStop : z.state = spec f k w z.index
  all : ∀ j, lo ≤ j → j < z.index → Session.Allowed f k (spec f k w j) (w.input j)
  bad : z.index < hi → ¬Session.Allowed f k z.state (w.input z.index)

theorem exact_scan (elf : BootElf.accept f = true) (pos n : Nat) :
    Interval f k w pos (pos+n) (scan f k w.input (spec f k w pos) pos n) := by
  induction n generalizing pos with
  | zero => simp only [scan,Nat.add_zero]; exact ⟨Nat.le_refl _, Nat.le_refl _,rfl,by simp; omega,by simp⟩
  | succ n ih =>
    simp only [scan]
    split
    · rename_i h
      have good := (check_iff elf).mp h
      have r := ih (pos+1)
      rw [Nat.add_right_comm, Nat.add_assoc] at r
      refine ⟨by exact Nat.le_trans (Nat.le_succ pos) r.low, r.high, r.atStop, ?_, r.bad⟩
      intro j l u
      by_cases eq : pos = j
      · subst j; exact good
      exact r.all j (by omega) u
    · rename_i h
      exact ⟨Nat.le_refl _, Nat.le_add_right _ _,rfl,by simp; omega,fun _ => mt (check_iff elf).mpr h⟩

/-- With *no* source safety hypothesis, find the maximal validated prefix
    up to n and prove target progress, exact observable agreement, text
    integrity and descriptor integrity all the way to its endpoint. -/
theorem frontier (file : Kernel.admit i f = .ok k) (w : World) (n : Nat) :
    let z := first f k w n
    Interval f k w 0 n z ∧
    ∀ j ≤ z.index, (machine f k w j).map readCPU = some (readSpec (spec f k w j)) ∧
      EndToEnd.Normal (readSpec (spec f k w j)) ∧
      PhysicalFetch.intact f (readSpec (spec f k w j)).ram ∧
      Guard.Keep (BootRAM.pushed f w.ram) (readSpec (spec f k w j)).ram := by
  have interval := exact_scan (k := k) (w := w) (Kernel.admitted file).elf 0 n
  rw [Nat.zero_add] at interval
  exact ⟨interval,fun j h => execute file fun r small => interval.all r (Nat.zero_le r)
    (Nat.lt_of_lt_of_le small h)⟩

theorem complete (file : Kernel.admit i f = .ok k) (w : World) (n : Nat) :
    (first f k w n).index = n ↔ EndToEnd.Defined f k w n := by
  have r := (frontier file w n).1
  refine ⟨fun e j h => r.all j (Nat.zero_le j) (e.symm ▸ h), fun h => ?_⟩
  refine Nat.le_antisymm r.high (Nat.le_of_not_lt ?_)
  intro lt
  apply r.bad lt
  rw [r.atStop]
  exact h _ lt

end FormLang.Machine.Preflight
