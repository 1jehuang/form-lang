import FormLang.Architecture.BootCarve
import FormLang.Backend.X64Invoke

namespace FormLang.Sys.KCarve
open Isa Backend.X64

def carveCode := compile (gen Architecture.BootCarve.allocator)
theorem selected_code : carveCode = compile (gen carve) := rfl
def program := (fnCode carveCode 0).toOption.getD []

theorem lower_ok : fnCode carveCode 0 = .ok program := rfl

structure Accessible (E : Env) (s : MSt) : Prop where
  cursor : Win E (s.regs 0)
  left : Win E (s.regs 1)
  out : Win E (s.regs 3)
  flag : Win E (s.regs 4)

def pathCost (s : MSt) := if s.regs 2 ≤ remaining s then hitCost else missCost
def bodyCount (s : MSt) := if s.regs 2 ≤ remaining s then 26 else 13

/-- Check both concrete control paths. Only the hitting path adds to the cursor. -/
private theorem paths {E : Env} {s : MSt} (w : Accessible E s) (bounds : Fits64 s) :
    ∃ t c n, SRun carveCode E 0 s carveCode.length t c n ∧ n = bodyCount s := by
  unfold bodyCount
  let checked := execB (.sub 17 2 16) (execB (.ld 16 1) s)
  by_cases fit : s.regs 2 ≤ remaining s
  · rw [ite_eq_left fit]
    have hz : s.regs 2 - remaining s = 0 := Nat.sub_eq_zero_of_le fit
    refine ⟨_, _, _, .step rfl rfl w.left (.step rfl rfl True.intro
      (.step (pc' := 6) (s' := checked) (c := brC) rfl ?_ True.intro
      (.step rfl rfl w.cursor (.step rfl rfl w.out (.step rfl rfl (no_overflow bounds fit).1
      (.step rfl rfl w.cursor (.step rfl rfl True.intro (.step rfl rfl w.left
      (.step rfl rfl True.intro (.step rfl rfl w.flag .refl)))))))))), rfl⟩
    change (if s.regs 2 - remaining s = 0 then (6 : Int) else 3, _, _) = _
    rw [ite_eq_left hz]
    rfl
  · rw [ite_eq_right fit]
    have hn : s.regs 2 - remaining s ≠ 0 := Nat.ne_of_gt (Nat.sub_pos_of_lt (by omega))
    refine ⟨_, _, _, .step rfl rfl w.left (.step rfl rfl True.intro
      (.step (pc' := 3) (s' := checked) (c := brC) rfl ?_ True.intro
      (.step rfl rfl True.intro (.step rfl rfl w.flag (.step rfl rfl True.intro .refl))))), rfl⟩
    change (if s.regs 2 - remaining s = 0 then (6 : Int) else 3, _, _) = _
    rw [ite_eq_right hn]
    rfl

def Post (s t : MSt) : Prop := Preserved s t ∧
  (if s.regs 2 ≤ remaining s then Success s t else Failure s t)

theorem carve_srun {E : Env} {s : MSt} (d : Separate s) (w : Accessible E s) (b : Fits64 s) :
    ∃ t, SRun carveCode E 0 s carveCode.length t (pathCost s) (bodyCount s) ∧ Post s t := by
  obtain ⟨u, c, n, run, rfl⟩ := paths w b
  obtain ⟨t, steps, hp, h⟩ := carve_isa s d
  obtain ⟨rfl, rfl⟩ := Steps.det (by rfl) run.toSteps steps
  exact ⟨_, run, hp, h⟩

theorem arguments {x : XSt} {s : MSt} (rip : UInt64)
    (regs : ∀ r q, homeO r = some q → x.r q = s.regs r) :
    (proj x rip).reg .rdi = UInt64.ofNat (s.regs 0) ∧
    (proj x rip).reg .rsi = UInt64.ofNat (s.regs 1) ∧
    (proj x rip).reg .rdx = UInt64.ofNat (s.regs 2) ∧
    (proj x rip).reg .rcx = UInt64.ofNat (s.regs 3) ∧
    (proj x rip).reg .r8 = UInt64.ofNat (s.regs 4) := by
  simp [proj, gnum, regs 0 7 rfl, regs 1 6 rfl, regs 2 2 rfl, regs 3 1 rfl, regs 4 8 rfl]

/-- Base zero as in formrace/emit. The address window and stack are model
placements, not the low virtual addresses in the QEMU fixture. Premise `cpl`: supervisor
mode, as the direct map is supervisor-only. -/
theorem carve_sysv {s : MSt} {x : XSt} (d : Separate s) (b : Fits64 s)
    (w : Accessible (wEnv 0 x) s) (sp : X86.KBASE + 48 ≤ x.r RSP) (cpl : x.m.cpl ≠ 3)
    (regs : ∀ r q, homeO r = some q → x.r q = s.regs r)
    (words : ∀ r q, homeO r = some q → s.regs r < W)
    (mem : ∀ a, Win (wEnv 0 x) a → x.m.mem (8 * a - X86.KBASE) = s.mem a)
    (mw : ∀ a, Win (wEnv 0 x) a → s.mem a < W)
    (rip : UInt64) (entry : Hardware.SysVLeaf.entry (proj x rip)) :
    let ra := UInt64.ofNat (x.m.mem (x.r RSP - X86.KBASE))
    ∃ t y, Steps carveCode 0 s carveCode.length t (pathCost s) ∧ Post s t ∧
      XSteps program 0 x 43 y (7 + bodyCount s + 6) ∧ fetchX program 43 = some .ret ∧
      UInt64.ofNat (y.m.mem (y.r RSP - X86.KBASE)) = ra ∧
      Hardware.SysVLeaf.returned (proj x rip) (proj (exec1 .ret y) ra) ra ∧
      ∀ a, Win (wEnv 0 x) a → (exec1 .ret y).m.mem (8 * a - X86.KBASE) = t.mem a := by
  obtain ⟨t, run, post⟩ := carve_srun d w b
  obtain ⟨y, steps, ret, slot, returned, out⟩ := wrapper_sysv lower_ok sp cpl run regs words
    (by simpa using mem) mw rip entry
  exact ⟨t, y, run.toSteps, post, steps, ret, slot, returned, by simpa using out⟩

-- Literal reference, independent of the runtime emitter and supplied object.
def expected : List UInt8 := [
  0x53, 0x55, 0x41, 0x54, 0x41, 0x55, 0x41, 0x56, 0x41, 0x57, 0x49, 0xbf,
  0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x4d, 0x8d, 0x34, 0xf7,
  0x49, 0x8b, 0x06, 0x49, 0x89, 0xd6, 0x45, 0x31, 0xed, 0x49, 0x29, 0xc6,
  0x4d, 0x0f, 0x42, 0xf5, 0x4d, 0x89, 0xf2, 0x4d, 0x85, 0xd2, 0x0f, 0x84,
  0x16, 0x00, 0x00, 0x00, 0x49, 0xba, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
  0x00, 0x00, 0x4f, 0x8d, 0x34, 0xc7, 0x4d, 0x89, 0x16, 0xe9, 0x41, 0x00,
  0x00, 0x00, 0x4d, 0x8d, 0x34, 0xff, 0x4d, 0x8b, 0x1e, 0x4d, 0x8d, 0x34,
  0xcf, 0x4d, 0x89, 0x1e, 0x4d, 0x8d, 0x1c, 0x13, 0x4d, 0x8d, 0x34, 0xff,
  0x4d, 0x89, 0x1e, 0x49, 0x89, 0xc6, 0x45, 0x31, 0xed, 0x49, 0x29, 0xd6,
  0x4d, 0x0f, 0x42, 0xf5, 0x4c, 0x89, 0xf0, 0x4d, 0x8d, 0x34, 0xf7, 0x49,
  0x89, 0x06, 0x49, 0xba, 0x01, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
  0x4f, 0x8d, 0x34, 0xc7, 0x4d, 0x89, 0x16, 0x41, 0x5f, 0x41, 0x5e, 0x41,
  0x5d, 0x41, 0x5c, 0x5d, 0x5b, 0xc3]

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

theorem encoded : encFrom program 0 program = .ok expected := rfl

theorem decoded : Invoke.Decodes program expected := by
  obtain ⟨len, instr⟩ := object_decodes lower_ok encoded
  exact ⟨len, fun k hk => ⟨(instr k hk).1, fun _ h => relAt_target h (instr k hk).2⟩⟩

theorem exactObject : object "form_carve" carveCode =
    .ok (elfObj "form_carve" ⟨expected.toArray⟩) := rfl

end FormLang.Sys.KCarve
