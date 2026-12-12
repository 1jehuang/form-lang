import FormLang.Sys.KCarveX64

/-! Low user-VA execution of the allocator body used by `formboot/fixture.inc`.
This is sequential data execution, not instruction fetch or the SysV wrapper. -/
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace FormLang.Backend.X64.Carve.Low
open Isa

/-- Literal lowered body, excluding the wrapper and RET. -/
def body : List XInstr := [
  .leaS 14 15 6, .ld 0 14,
  .movR 14 2, .zero 13, .subR 14 0, .cmovb 14 13, .movR 10 14,
  .test 10, .jz 5,
  .movI 10 0, .leaS 14 15 8, .st 14 10, .jmp 18,
  .leaS 14 15 7, .ld 11 14, .leaS 14 15 1, .st 14 11,
  .lea 11 11 2, .leaS 14 15 7, .st 14 11,
  .movR 14 0, .zero 13, .subR 14 2, .cmovb 14 13, .movR 0 14,
  .leaS 14 15 6, .st 14 0, .movI 10 1, .leaS 14 15 8, .st 14 10]

/-- The literal is tied to the actual compiler, not a hand-written replacement. -/
theorem lowers : lowerA Sys.KCarve.carveCode = .ok (body ++ [.ret]) := rfl

theorem native_program : Sys.KCarve.program = pro 0 ++ body ++ epi ++ [.ret] := rfl

/-- A bounded executable witness for the existing relational x64 semantics. -/
def run : Nat → List XInstr → Int → XSt → Option (Int × XSt)
  | 0, _, pc, t => some (pc, t)
  | n+1, p, pc, t => do
    let i ← fetchX p pc
    let pc' ← next i pc t
    run n p pc' (exec1 i t)

theorem run_sound {n p pc t pc' t'} (h : run n p pc t = some (pc', t')) :
    XSteps p pc t pc' t' n := by
  induction n generalizing pc t with
  | zero => cases h; exact .refl
  | succ n ih =>
    simp only [run] at h
    cases hf : fetchX p pc with
    | none => simp [hf] at h
    | some i =>
      cases hn : next i pc t with
      | none => simp [hf, hn] at h
      | some q =>
        simp [hf, hn] at h
        exact .step hf hn (ih h)

/-- Linker placements of the paired baseline image. A and B have separate CR3s
and different physical data pages, although both execute the same user code. -/
def va (b : Bool) : Nat := if b then 0x202000 else 0x201000
def pa (b : Bool) : Nat := if b then 0x111000 else 0x107000
def root (b : Bool) : Nat := if b then 0x10d000 else 0x103000
def cap (b : Bool) : Nat := if b then 96 else 64
def fit (b : Bool) : Nat := if b then 16 else 24

/-- Four words passed by `invoke`: cursor, remaining, result, success. `stage`
selects the initial call (0), rejection after the first fit (1), or exact fit
following rejection (2). Other memory is preserved symbolically. -/
def input (b : Bool) (stage : Nat) (memory : Nat → Nat) : XSt :=
  let v := va b
  let p := pa b
  let used := if stage = 0 then 0 else fit b
  { m := {
      reg := fun r => match r with
        | 7 => v / 8 | 6 => v / 8 + 1 | 1 => v / 8 + 2 | 8 => v / 8 + 3
        | 2 => if stage = 0 then fit b else if stage = 1 then cap b - fit b + 1
            else cap b - fit b
        | _ => 0
      mem := X86.upd (X86.upd (X86.upd (X86.upd memory p (v+128+used))
        (p+8) (cap b-used)) (p+16) (if stage = 0 then 2^64-1 else v+128))
        (p+24) (if stage = 1 then 1 else 0)
      cr3 := root b
      tlb := fun q page => if q = 0 ∧ page = v / 4096 then some (2^63+p+0x46) else none
      btb := fun _ => none
      specCtrl := 0
      cpl := 3 } }

/-- A fitting call retires 26 body instructions. Rejection retires 13. -/
def ticks (stage : Nat) := if stage = 1 then 13 else 26

def result (b : Bool) (stage : Nat) (memory : Nat → Nat) : Int × XSt :=
  (run (ticks stage) body 0 (input b stage memory)).getD (0, input b stage memory)

private theorem checked (b : Bool) (stage : Nat) (memory : Nat → Nat)
    (hs : stage = 0 ∨ stage = 1 ∨ stage = 2) :
    run (ticks stage) body 0 (input b stage memory) =
      some (30, (result b stage memory).2) := by
  have pc : (run (ticks stage) body 0 (input b stage memory)).map Prod.fst = some 30 := by
    rcases hs with rfl | rfl | rfl <;> cases b <;> cbv
  unfold result
  cases h : run (ticks stage) body 0 (input b stage memory) with
  | none => simp [h] at pc
  | some pair =>
    obtain ⟨q, t⟩ := pair
    simp [h] at pc
    subst q
    rfl

/-- Both native branch paths execute at the actual user addresses, CPL3 and with
nonidentity cached translations. No external `SRun` premise is required. -/
theorem execute (b : Bool) (stage : Nat) (memory : Nat → Nat)
    (hs : stage = 0 ∨ stage = 1 ∨ stage = 2) :
    XSteps body 0 (input b stage memory) 30 (result b stage memory).2 (ticks stage) :=
  run_sound (checked b stage memory hs)

/-- Exact ordered physical writes. Rejection changes only the success word. -/
def writes (b : Bool) (stage : Nat) (memory : Nat → Nat) : Nat → Nat :=
  let t := input b stage memory
  let p := pa b
  if stage = 1 then X86.upd t.m.mem (p+24) 0 else
    X86.upd (X86.upd (X86.upd (X86.upd t.m.mem (p+16) (t.m.mem p))
      p (t.m.mem p + t.r 2)) (p+8) (t.m.mem (p+8) - t.r 2)) (p+24) 1

theorem memory_effect (b : Bool) (stage : Nat) (memory : Nat → Nat)
    (hs : stage = 0 ∨ stage = 1 ∨ stage = 2) :
    (result b stage memory).2.m.mem = writes b stage memory := by
  funext a
  rcases hs with rfl | rfl | rfl <;> cases b <;> cbv

/-- Physical frame, including paging structures: cached D means there are no
A/D writes during this body execution. Caches themselves are not framed. -/
theorem frame (b : Bool) (stage : Nat) (memory : Nat → Nat)
    (hs : stage = 0 ∨ stage = 1 ∨ stage = 2) (a : Nat)
    (h0 : a ≠ pa b) (h1 : a ≠ pa b+8) (h2 : a ≠ pa b+16) (h3 : a ≠ pa b+24) :
    (result b stage memory).2.m.mem a = (input b stage memory).m.mem a := by
  rw [memory_effect b stage memory hs]
  unfold writes
  split <;> simp [X86.upd, h0, h1, h2, h3]

/-- The Sys contract is invariant under reindexing the four consecutive
metadata slots to indices 0..3. Values (byte cursor and byte counts) are unchanged. -/
def view (b : Bool) (t : XSt) : MSt :=
  ⟨fun r => match r with
    | 0 => 0 | 1 => 1 | 3 => 2 | 4 => 3
    | _ => t.r ((homeO r).getD 0),
    fun j => t.m.mem (pa b + 8*j)⟩

theorem sys_memory (b : Bool) (stage : Nat) (memory : Nat → Nat)
    (hs : stage = 0 ∨ stage = 1 ∨ stage = 2) :
    let s := view b (input b stage memory)
    let t := view b (result b stage memory).2
    if stage = 1 then Sys.KCarve.Failure s t else Sys.KCarve.Success s t := by
  intro s t
  have mem := memory_effect b stage memory hs
  rcases hs with rfl | rfl | rfl
  all_goals cases b
  all_goals simp only [s, t, view, Sys.KCarve.Failure, Sys.KCarve.Success,
    Sys.KCarve.start, Sys.KCarve.remaining]
  all_goals simp only [mem]
  all_goals simp [writes, input, va, pa, cap, fit, XSt.r, X86.upd, homeO]
  all_goals first
    | (intro j h0 h1 h2 h3
       simp (disch := omega) only [ite_eq_right])
    | (funext j; unfold upd
       by_cases h : j = 3 <;> simp_all <;>
         simp (disch := omega) only [ite_eq_right])

/-- Empty-cache, model-indexed representation of the boot four-level root.
`X86.walkL` reads table cells at `base + idx`, whereas assembly places each
quadword at `base + 8*idx`. This explicit representation change is confined to
paging cells, not native data addresses or root/frame addresses. The user store
below sets the leaf's A/D bits and fills exactly the cached translation used
above. This is a reachability witness, not a claim that firmware supplied D. -/
def cold (b : Bool) : XSt :=
  let t := input b 0 (fun _ => 0)
  let r := root b
  let leaf := r+0x3000+(if b then 2 else 1)
  { t with m := { t.m with
      reg := X86.upd (X86.upd t.m.reg 14 (va b)) 0 (va b+128)
      tlb := fun _ _ => none
      mem := fun a => if a = r then r+0x1000+7
        else if a = r+0x1000 then r+0x2000+7
        else if a = r+0x2000 then 0x83
        else if a = r+0x2001 then r+0x3000+7
        else if a = leaf then 2^63+pa b+7
        else t.m.mem a } }

def warmed (b : Bool) := exec1 (.st 14 0) (cold b)

/-- The low user mapping really can be obtained from the boot root by an
ordinary X86 machine store, starting with empty TLB and PSC. -/
theorem warm_reachable (b : Bool) :
    (cold b).m.tlb = (fun _ _ => none) ∧
    X86.look (warmed b).m.tlb (X86.pcid (warmed b).m) (X86.vpn (va b)) =
      some (2^63+pa b+0x46) ∧
    (warmed b).m.cpl = 3 ∧ (warmed b).m.mem (pa b) = va b+128 := by
  refine ⟨rfl, ?_⟩
  cases b <;> decide +kernel

/-- All four actual data operands are low, permitted user reads and writes.
Their translations are nonidentity and do not mutate paging memory. -/
theorem translates (b : Bool) (stage : Nat) (memory : Nat → Nat) (k : Nat)
    (hk : k < 4) (w : Bool) :
    va b+8*k < X86.KBASE ∧
    X86.xlate (input b stage memory).m (va b+8*k) w =
      (some (pa b+8*k), (input b stage memory).m.tlb, 0,
        (input b stage memory).m.mem) := by
  have ks : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  constructor
  · cases b <;> simp [va, X86.KBASE] <;> omega
  · rcases ks with rfl | rfl | rfl | rfl <;> cases b <;> cases w <;> cbv

/-- Requests are representable and each fitting cursor increment stays within
64 bits. The only rejecting fixture request is stage 1. -/
theorem bounds (b : Bool) (stage : Nat) (memory : Nat → Nat)
    (hs : stage = 0 ∨ stage = 1 ∨ stage = 2) :
    let s := view b (input b stage memory)
    Sys.KCarve.Fits64 s ∧
      (s.regs 2 ≤ Sys.KCarve.remaining s ↔ stage ≠ 1) := by
  rcases hs with rfl | rfl | rfl <;> cases b <;>
    simp [view, input, Sys.KCarve.Fits64, Sys.KCarve.start, Sys.KCarve.remaining,
      va, pa, cap, fit, XSt.r, X86.upd, homeO]

/-- One witness combines the native run with the same fit/reject memory
contract as `Sys.KCarve`, now selected by the actual request and remaining. -/
theorem execute_contract (b : Bool) (stage : Nat) (memory : Nat → Nat)
    (hs : stage = 0 ∨ stage = 1 ∨ stage = 2) :
    let s := view b (input b stage memory)
    ∃ v, XSteps body 0 (input b stage memory) 30 v (ticks stage) ∧
      v.m.mem = writes b stage memory ∧
      if s.regs 2 ≤ Sys.KCarve.remaining s then
        Sys.KCarve.Success s (view b v) else Sys.KCarve.Failure s (view b v) := by
  intro s
  refine ⟨(result b stage memory).2, execute b stage memory hs,
    memory_effect b stage memory hs, ?_⟩
  have h := sys_memory b stage memory hs
  have br := (bounds b stage memory hs).2
  by_cases reject : stage = 1
  · rw [ite_eq_left reject] at h
    rw [ite_eq_right (by simpa [s, br] using reject)]
    exact h
  · rw [ite_eq_right reject] at h
    rw [ite_eq_left (br.mpr reject)]
    exact h

/-- The six cases are successive fixture metadata states, not six unrelated
hand-picked examples. The failed middle call leaves the exact-fit input intact. -/
theorem successive_memory (b : Bool) (memory : Nat → Nat) :
    (result b 0 memory).2.m.mem = (input b 1 memory).m.mem ∧
    (result b 1 memory).2.m.mem = (input b 2 memory).m.mem := by
  rw [memory_effect b 0 memory (Or.inl rfl),
    memory_effect b 1 memory (Or.inr (Or.inl rfl))]
  constructor <;> funext a
  all_goals by_cases h0 : a = pa b
  all_goals by_cases h1 : a = pa b+8
  all_goals by_cases h2 : a = pa b+16
  all_goals by_cases h3 : a = pa b+24
  all_goals cases b <;> simp_all [writes, input, pa, va, cap, fit, X86.upd, XSt.r]

end FormLang.Backend.X64.Carve.Low
