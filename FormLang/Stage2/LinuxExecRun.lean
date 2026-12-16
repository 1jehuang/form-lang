import FormLang.Stage2.LinuxExecRecord

/-! Arbitrary prefixes and complete no-port calls. The functional evaluator
below runs the recovered *Form* records, not the x86 instructions. Its fuel
counts records: an end reached on the last record includes RET. There is no
termination, successful-access or no-overflow hypothesis. -/
namespace FormLang.Stage2.LinuxExec
open Artifact (Bytes)
open LinuxSeed Hardware
open Isa (Instr MSt)

structure Observes (w : Window) (initial : State) (s : MSt) (x : State) : Prop where
  regs : ∀ r, r ≤ 26 → w.word x.mem (bank w.sp r) = s.regs r
  ram : ∀ a, a < guestWords → w.word x.mem (arena a) = s.mem a
  frame : ∀ p, w.Outside p → x.mem p = initial.mem p

/-- Includes the pop of the CALL word and the callee-saved frame. Unlike
an external C call, this private call needs no SysV alignment hypothesis. -/
structure Returned (w : Window) (initial : State) (s : MSt) (x : State) (start : Nat) : Prop
    extends Observes w initial s x where
  back : SysVLeaf.returned (initial.sys start) (x.sys returnIP) (UInt64.ofNat (imageBase + returnIP))
  keep : ∀ r, r ≠ .rax → r ≠ .rdx → r ≠ .rsp → x.reg r = initial.reg r

structure Exited (bs : Bytes) (w : Window) (initial : State) (s : MSt) (x : State) : Prop
    extends Observes w initial s x where
  exit : Exit125 bs x
  keep : ∀ r, r ≠ .rax → r ≠ .rdx → r ≠ .rdi → x.reg r = initial.reg r

variable {bs : Bytes} {id start ip n : Nat} {code : List Instr} {pc : Int}
  {w : Window} {initial x : State} {s : MSt}

theorem Rel.returned (h : Rel w initial s x) (start : Nat) :
    Returned w initial s (x.set .rsp (x.reg .rsp + 8)) start := by
  have keep : ∀ r, r ≠ .rax → r ≠ .rdx → r ≠ .rsp →
      (x.set .rsp (x.reg .rsp + 8)).reg r = initial.reg r := by
    intro r a d p
    exact (ite_eq_right p).trans (h.keep r a d)
  refine ⟨⟨h.regs,h.ram,h.frame⟩,⟨?_,?_,rfl,h.df⟩,keep⟩
  · intro r saved
    apply keep r <;> intro eq <;> subst r <;> simp [SysVLeaf.saved] at saved
  · exact congrArg (· + 8) (h.keep .rsp (by decide) (by decide))

theorem Guest.finish (g : Guest bs id start code)
    (h : Reaches bs w initial ip x (place start code.length) s n) :
    ∃ y, Steps bs w.env ip x returnIP y (n+1) ∧ Returned w initial s y start := by
  obtain ⟨u,run,rel⟩ := h
  exact ⟨_,run.trans (g.ret.ret rel.toEntry),rel.returned start⟩

theorem Guest.failure (g : Guest bs id start code) (h : Reject bs w initial ip x s n) :
    ∃ y, Steps bs w.env ip x 0x177 y (n+2) ∧ Exited bs w initial s y ∧ y.mem = x.mem := by
  obtain ⟨b,_,file,_⟩ := g.embedded
  obtain ⟨u,run,rel,same⟩ := h
  obtain ⟨y,last,stop,mem,keep⟩ := exit125 file w.env u
  refine ⟨_,run.trans last,⟨⟨?_,?_,?_⟩,stop,?_⟩,mem.trans same⟩
  · rw [mem]; exact rel.regs
  · rw [mem]; exact rel.ram
  · rw [mem]; exact rel.frame
  · exact fun r a d i => (keep r a i).trans (rel.keep r a d)

/-- The two observable ends of a guest call. The caller resumes with an
ADD RSP,imm32 outside the guest projection. An exit request stops before
the OS takes control. Neither end has a further *guest* instruction. -/
def Boundary (ip : Nat) : Prop := ip = returnIP ∨ ip = 0x177

private theorem boundary_stuck {b op e j y} (file : decode bs = some b) (atEnd : Boundary ip)
    (read : fetch bs ip = some op) (step : tick e ip x op = some (j,y)) : False := by
  rcases atEnd with rfl | rfl
  · have done : fetch bs returnIP = none := by
      change decodeOp ((slice bs (0x100+0x23c) 10).map UInt8.toNat) = none
      rw [← slice_slice bs 0x100 624 0x23c 10 (by decide), (sections file).launcher]
      decide +kernel
    rw [done] at read; contradiction
  · cases Option.some.inj (read.symm.trans (exit_block file).tail.tail.head)
    contradiction

/-- No different run to either endpoint, even with a different count.
In particular a completed checker verdict cannot depend on the fuel. -/
theorem Steps.boundary_unique {b e j y k z m} (file : decode bs = some b)
    (h : Steps bs e ip x j y n) (stop : Boundary j)
    (other : Steps bs e ip x k z m) (last : Boundary k) : j = k ∧ y = z ∧ n = m := by
  induction h generalizing k z m with
  | refl =>
    cases other with
    | refl => exact ⟨rfl,rfl,rfl⟩
    | step f t _ => exact (boundary_stuck file stop f t).elim
  | step f t _ ih =>
    cases other with
    | refl => exact (boundary_stuck file last f t).elim
    | step f' t' rest =>
      cases Option.some.inj (f.symm.trans f')
      cases Option.some.inj (t.symm.trans t')
      obtain ⟨rfl,rfl,rfl⟩ := ih stop rest last
      exact ⟨rfl,rfl,rfl⟩

inductive Stop where
  | paused (pc : Int)
  | returned
  | exit125
  deriving DecidableEq, Repr

structure Result where
  stop : Stop
  state : MSt
  count : Nat

def Result.dst (r : Result) (start : Nat) := match r.stop with
  | .paused pc => place start pc
  | .returned => returnIP
  | .exit125 => 0x177

def Result.post (r : Result) (bs : Bytes) (w : Window) (initial : State) (start : Nat)
    (y : State) : Prop := match r.stop with
  | .paused _ => Rel w initial r.state y
  | .returned => Returned w initial r.state y start
  | .exit125 => Exited bs w initial r.state y

def Result.Realized (r : Result) (bs : Bytes) (w : Window) (initial : State) (start ip : Nat)
    (x : State) : Prop :=
  ∃ y, Steps bs w.env ip x (r.dst start) y r.count ∧ r.post bs w initial start y

/-- The exact count, destination and observation hold for every such
primitive run, not a choice of one nondeterministic favorable execution. -/
theorem Result.exact {r : Result} (h : r.Realized bs w initial start ip x) {j y}
    (run : Steps bs w.env ip x j y r.count) : j = r.dst start ∧ r.post bs w initial start y := by
  obtain ⟨_,steps,post⟩ := h
  obtain ⟨rfl,rfl⟩ := run.unique steps
  exact ⟨rfl,post⟩

/-- Pure record semantics. Only called at validated PCs by the theorem.
Counts are predictions for the machine run, not used to drive it. -/
def run (code : List Instr) : Nat → Int → MSt → Result
  | 0, pc, s => if pc = code.length then ⟨.returned,s,1⟩ else ⟨.paused pc,s,0⟩
  | k+1, pc, s =>
    match Isa.fetch code pc with
    | none => ⟨.returned,s,1⟩
    | some i =>
      if allowed s i then
        let tail := run code k (next pc s i) (effect s i)
        { tail with count := ticks s i + tail.count }
      else ⟨.exit125,s,ticks s i+2⟩

private theorem no_fetch (lo : 0 ≤ pc) (hi : pc ≤ code.length)
    (h : Isa.fetch code pc = none) : pc = code.length := by
  simp only [Isa.fetch, ite_eq_left lo, List.getElem?_eq_none_iff] at h
  omega

/-- All dynamically visited records, including loops, arithmetic overflow,
branching to one-past-end, and the first bad memory access. -/
theorem Guest.run (g : Guest bs id start code) (fuel : Nat) (lo : 0 ≤ pc)
    (hi : pc ≤ code.length) (rel : Rel w initial s x) :
    (LinuxExec.run code fuel pc s).Realized bs w initial start (place start pc) x := by
  induction fuel generalizing pc s x with
  | zero =>
    rw [LinuxExec.run]
    split
    · subst pc; exact ⟨_,g.ret.ret rel.toEntry,rel.returned start⟩
    · exact ⟨_,.refl,rel⟩
  | succ fuel ih =>
    rw [LinuxExec.run]
    cases f : Isa.fetch code pc with
    | none =>
      have := no_fetch lo hi f
      subst pc; exact ⟨_,g.ret.ret rel.toEntry,rel.returned start⟩
    | some i =>
      have first := g.record f rel
      by_cases ok : allowed s i = true
      · rw [ite_eq_left ok] at first
        obtain ⟨u,steps,h⟩ := first
        obtain ⟨a,b⟩ := g.range f s
        obtain ⟨y,tail,post⟩ := ih a b h
        simp only [ok, ite_true]
        exact ⟨y,steps.trans tail,post⟩
      · rw [ite_eq_right ok] at first
        obtain ⟨y,steps,post,_⟩ := g.failure first
        simp only [ok]
        exact ⟨y,steps,post⟩

/-- Entry-to-endpoint theorem directly on the accepted bytes. No premise
about the control path, addition bounds, legal access or register values. -/
theorem execute {b} (file : decode bs = some b) (get : extract bs id = some code)
    (noPort : id < 20) (entry : Entry w x) (fuel : Nat) :
    ∃ start, address bs id = some (imageBase+start) ∧
      (run code fuel 0 (view w x)).Realized bs w x start start x := by
  obtain ⟨start,g⟩ := guest file get noPort
  exact ⟨start,g.address,g.run fuel (by decide : (0:Int) ≤ 0) (by omega) entry.rel⟩

end FormLang.Stage2.LinuxExec
