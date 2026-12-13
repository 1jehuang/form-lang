import FormLang.Architecture.BootExecution
import FormLang.Backend.X64DispatchWrapper
import FormLang.Backend.X64Guest

/-! Supplied low-VA wrapper runs up to RET. Only the two live slots must
survive the interval between calls. In particular the saved stack words,
scratch, result word and unrelated memory can change between invocations. -/
namespace FormLang.Architecture.BootWrapped
open Isa Sys Concurrent BootDispatch BootPair
open Backend.X64 Backend.X64.Dispatch

structure Calls (length : Nat) where
  before : Nat → XSt
  after : Nat → XSt
  retired : Nat → Nat
  rip : Nat → UInt64
  caller : Nat → Bool
  keep : Nat → Bool
  initial : Init system (Low.view (before 0))
  first : caller 0 = false
  args : ∀ n, n < length → abi (Low.view (before n)) (caller n) (keep n)
  entry : ∀ n, n < length → Low.WrappedEntry (before n)
  sysv : ∀ n, n < length → Hardware.SysVLeaf.entry (proj (before n) (rip n))
  run : ∀ n, n < length → XSteps program 0 (before n) 24 (after n) (retired n)
  rely : ∀ n, n+1 < length → ∀ i,
    (Low.view (before (n+1))).mem (slot i) = (Low.view (after n)).mem (slot i)
  dispatch : ∀ n, n+1 < length →
    caller (n+1) = BootExecution.decode ((Low.view (after n)).mem result)
  active : ∀ n, n+1 < length → (Low.view (after n)).mem result ≠ 0

namespace Calls
variable {length : Nat} (h : Calls length)

def source (n : Nat) := Low.view (h.before n)
def target (n : Nat) := (BootExecution.evaluate (h.source n)).1
def event (n : Nat) := (h.caller n,h.keep n)
def cost (n : Nat) := (BootExecution.evaluate (h.source n)).2

/-- The same supplied run returns through the actual saved address, writes
both abstract outputs off the private stack and incurs 13 wrapper instructions
plus four extra body instructions. Neither cost includes the final RET. -/
theorem refines (n : Nat) (hn : n < length) :
    let s := h.before n
    let z := h.after n
    let ra := UInt64.ofNat (s.m.mem (s.r RSP))
    Hardware.SysVLeaf.returned (proj s (h.rip n)) (proj (exec1 .ret z) ra) ra ∧
    z.m.mem (z.r RSP) = s.m.mem (s.r RSP) ∧
    h.retired n = (h.cost n).get .instr + 17 ∧
    ∀ j, Low.Outside s (8*j) → (Low.view z).mem j = (h.target n).mem j := by
  intro s z ra
  have entry := h.entry n hn
  obtain ⟨v,steps,stop,_,_,ret,abi,mem,_⟩ := Low.wrapped entry (h.rip n) (h.sysv n hn)
  obtain ⟨eq,count⟩ := ret_det stop (h.run n hn) steps
  subst v
  have sep : separated (h.source n) := entry.sep
  obtain ⟨u,run,foot⟩ := dispatch_exact (h.source n) sep
  obtain ⟨rfl,priceEq⟩ := BootExecution.compiled_agrees run
  refine ⟨abi,ret,?_,?_⟩
  · change h.retired n = (BootExecution.evaluate (h.source n)).2.get .instr + 17
    rw [← priceEq,count]
    change 7 + ticks ((h.source n).mem ((h.source n).regs 1)) + 6 = _
    unfold ticks
    split <;> rename_i b <;> simp only [b,decide_true,decide_false] <;> rfl
  · intro j out
    unfold footprint at foot
    change (h.after n).m.mem (8*j) = (BootExecution.evaluate (h.source n)).1.mem j
    rw [mem _ out,foot]
    have scale (x y : Nat) : 8*x = 8*y ↔ x = y := by omega
    change Low.writes (h.before n) (8*j) = Isa.upd (Isa.upd (Low.view (h.before n)).mem
      ((h.before n).r 7) ((h.before n).r 2)) ((h.before n).r 1)
        (pick ((h.before n).r 2) ((h.before n).m.mem (8*(h.before n).r 6))) j
    simp [Low.writes,Low.view,X86.upd,Isa.upd,scale]

theorem result_eq (n : Nat) (hn : n < length) :
    (Low.view (h.after n)).mem result = (h.target n).mem result := by
  apply (h.refines n hn).2.2.2
  have eq : (h.before n).r 1 = result := (h.args n hn).2.2.2
  rw [← eq]; exact (h.entry n hn).destOut

theorem slot_eq (n : Nat) (hn : n < length) (i : Bool) :
    (Low.view (h.after n)).mem (slot i) = (h.target n).mem (slot i) := by
  apply (h.refines n hn).2.2.2
  have cur : (h.before n).r 7 = slot (h.caller n) := (h.args n hn).1
  have peer : (h.before n).r 6 = slot (!(h.caller n)) := (h.args n hn).2.1
  by_cases eq : i = h.caller n
  · rw [eq,← cur]; exact (h.entry n hn).curOut
  · have other : i = !(h.caller n) := by
      revert eq; generalize h.caller n = c; cases i <;> cases c <;> decide
    rw [other,← peer]; exact (h.entry n hn).peerOut

private theorem transfer (n : Nat) (hn : n+1 < length) (i : Bool) :
    (h.source (n+1)).mem (slot i) = (h.target n).mem (slot i) :=
  (h.rely n hn i).trans (h.slot_eq n (by omega) i)

private theorem chosen {n : Nat} (hn : n+1 < length) (safe : Safe system (h.source n))
    (en : Enabled system (h.source n) (h.event n)) :
    Live (h.target n) (h.caller (n+1)) ∧ (h.target n).mem result = token (h.caller (n+1)) := by
  have run : Step system (h.source n) (h.event n) (h.target n) (h.cost n) :=
    BootExecution.evaluate_compiled _
  have nz := h.active n hn
  rw [h.result_eq n (by omega)] at nz
  obtain ⟨i,live,eq⟩ := (decision safe en run).2 nz
  rw [h.dispatch n hn,h.result_eq n (by omega),eq,BootExecution.decode_token]
  exact ⟨live,rfl⟩

private theorem checked (n : Nat) (hn : n < length) :
    Safe system (h.source n) ∧ Enabled system (h.source n) (h.event n) := by
  induction n with
  | zero => exact ⟨fun i => .inl (h.initial i), h.initial _, h.args 0 hn⟩
  | succ n ih =>
    obtain ⟨safe,en⟩ := ih (by omega)
    have run : Step system (h.source n) (h.event n) (h.target n) (h.cost n) :=
      BootExecution.evaluate_compiled _
    have post := (linked.checked.refines safe en run).2
    refine ⟨?_,?_,h.args _ hn⟩
    · intro i
      change Live (h.source (n+1)) i ∨ (h.source (n+1)).mem (slot i) = 0
      unfold Live
      rw [h.transfer n hn]
      exact post i
    · change (h.source (n+1)).mem (slot (h.caller (n+1))) = _
      rw [h.transfer n hn]
      exact (h.chosen hn safe en).1

def execution : BootProgress.Execution length where
  input := h.source
  output := h.target
  event := h.event
  cost := h.cost
  initial := h.initial
  enabled n hn := (h.checked n hn).2
  call _ _ := BootExecution.evaluate_compiled _
  setup := h.transfer
  dispatch n hn := (h.chosen hn (h.checked n (by omega)).1 (h.checked n (by omega)).2).2

theorem terminal (n : Nat) (hn : n < length) :
    (Low.view (h.after n)).mem result = 0 ↔
      ∀ i, (Low.view (h.after n)).mem (slot i) = 0 := by
  simp only [h.result_eq n hn,h.slot_eq n hn]
  exact h.execution.terminal n hn

theorem bounded_wait (n : Nat) (hn : n+1 < length) (i : Bool)
    (live : Live (Low.view (h.before n)) i) :
    h.caller n = i ∨ h.caller (n+1) = i := h.execution.bounded_wait n hn i live

theorem retired_stays_retired (i : Bool) {n k : Nat} (le : n ≤ k) (hk : k < length)
    (dead : (Low.view (h.before n)).mem (slot i) = 0) :
    (Low.view (h.before k)).mem (slot i) = 0 := by
  apply no_resurrection i h.source h.event le dead
  intro j _ lt
  exact ⟨h.target j,h.cost j,(h.checked j (by omega)).2,
    BootExecution.evaluate_compiled _,h.transfer j (by omega) i⟩

end Calls
end FormLang.Architecture.BootWrapped
