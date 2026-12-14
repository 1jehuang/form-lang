import FormLang.Backend.X64Abi
import FormLang.Backend.X64Enc
import FormLang.Sys.KGuest

/-!
`sysv` and `decoded` use the same `program`. The former uses X64Proof's
instruction semantics and assumes a safe ISA body run, not a guest specification.
The latter uses X64Enc's decoder, not a hardware execution oracle. Run
`scripts/kinvoke/check.sh` to import the real producer and check the linked
symbol against `expected`. ELF loading and user-to-model address translation
are outside the Lean proof.
-/
namespace FormLang.Backend.X64.Invoke
open Isa Sys

def results : List XInstr := [.movR 0 8, .movR 2 9]
def suffix := results ++ epi
def code := compile (gen KGuest.guest)
def lowered := lowerA code (suffix ++ [XInstr.ret])

def object : Except String ByteArray := do
  let body ← lowered
  return elfObj "form_invoke" (← encodeAll (pro 0 ++ body))

/-- Instruction boundaries and byte-relative branch destinations, including the
back edge and the branch into the two-register return sequence. -/
def Decodes (P : List XInstr) (B : List UInt8) : Prop :=
  B.length = bpos P P.length ∧ ∀ k (hk : k < P.length),
    dec ((B.map UInt8.toNat).drop (bpos P k)) = some (withRel (relAt P k P[k]) P[k], blen P[k]) ∧
    ∀ o, P[k] = .jz o ∨ P[k] = .jmp o →
      0 ≤ (k : Int) + o ∧ (k : Int) + o ≤ P.length ∧
      (bpos P (k+1) : Int) + relAt P k P[k] = bpos P ((k : Int) + o).toNat

theorem decodes {C : List Instr} {body : List XInstr} {B : List UInt8}
    (hl : lowerA C (suffix ++ [XInstr.ret]) = .ok body)
    (hb : encFrom (pro 0 ++ body) 0 (pro 0 ++ body) = .ok B) : Decodes (pro 0 ++ body) B := by
  have valid : ∀ i ∈ pro 0 ++ body, XOk i := by
    intro i hi
    rcases List.mem_append.mp hi with h | h
    · exact (show ∀ x ∈ pro 0, XOk x by simp [pro, saved, XOk, GP, W64]) i h
    · exact lowerFrom_xok C (suffix ++ [XInstr.ret])
        (by simp [suffix, results, epi, saved, XOk]) C 0 body hl i h
  obtain ⟨len, instr⟩ := encodeAll_dec hb valid
  exact ⟨len, fun k hk => ⟨(instr k hk).1, fun _ h => relAt_target h (instr k hk).2⟩⟩

/-- Conditional on a safe body run in the backend direct-map model. The
stack hypothesis is a model placement, not the numerical user-mode RSP. Premise
`hcpl : t0.m.cpl ≠ 3`: the direct map is supervisor-only. -/
theorem wrapper {C : List Instr} {P : List XInstr}
    (hP : lowerA C (suffix ++ [XInstr.ret]) = .ok P) {t0 : XSt} (hsp : X86.KBASE + 48 ≤ t0.r RSP)
    (hcpl : t0.m.cpl ≠ 3)
    {s s' : MSt} {c : Cost Res} {n : Nat} (h : SRun C (wEnv 0 t0) 0 s C.length s' c n)
    (hreg : ∀ r q, homeO r = some q → t0.r q = s.regs r)
    (hword : ∀ r q, homeO r = some q → s.regs r < W)
    (hmem : ∀ a, Win (wEnv 0 t0) a → t0.m.mem (0 + 8 * a - X86.KBASE) = s.mem a)
    (hmword : ∀ a, Win (wEnv 0 t0) a → s.mem a < W) :
    Steps C 0 s C.length s' c ∧
    ∃ t1, XSteps (pro 0 ++ P) 0 t0 (7 + start C C.length + 8) t1 (7 + n + 8) ∧
      fetchX (pro 0 ++ P) (7 + start C C.length + 8) = some .ret ∧
      t1.r 0 = s'.regs 4 ∧ t1.r 2 = s'.regs 5 ∧
      (∀ q ∈ saved, t1.r q = t0.r q) ∧ t1.r RSP = t0.r RSP ∧
      t1.m.mem (t0.r RSP - X86.KBASE) = t0.m.mem (t0.r RSP - X86.KBASE) ∧ t1.df = t0.df ∧
      (∀ a, Win (wEnv 0 t0) a → t1.m.mem (0 + 8 * a - X86.KBASE) = s'.mem a) := by
  generalize hsp' : t0.r RSP = sp at hsp
  -- prologue
  have hsv : ∀ r ∈ saved, r ≠ RSP := by decide
  obtain ⟨u1, u2, u3⟩ := pushes saved t0 hsv (by simp [saved]; omega) hcpl
  have hl6 : saved.length = 6 := rfl
  simp only [hl6, hsp'] at u1 u2 u3
  have hsp4 : t0.r 4 = sp := hsp'
  have htp : execL (pro 0) t0 = (execL (saved.map .push) t0).set GP 0 := by
    simp only [pro, execL_append]; rfl
  have hR0 : Rel (wEnv 0 t0) s (execL (pro 0) t0) := by
    rw [htp]
    refine ⟨?_, ?_, ?_, hword, ?_, hmword, fun _ _ => by simp only [wEnv]; rw [htp], ?_⟩
    · simp [wEnv]
    · simp [wEnv, GP, RSP, u1, hsp4]
    · intro r q hr
      obtain ⟨_, q4, _, _, q15⟩ := homeO_ne hr
      simp [q15, u1, q4, hreg r q hr]
    · intro a ha
      obtain ⟨k1, k2, k3⟩ := ha
      simp only [wEnv, frame, hsp'] at k1 k2 k3 ⊢
      simp only [set_mem]
      rw [u3 _ (by omega), hmem a ⟨k1, k2, by simp [wEnv, frame, hsp']; omega⟩]
    · simpa [XSt.set] using hcpl
  have hpl : (pro 0).length = 7 := rfl
  have r0 : XSteps (pro 0 ++ P) 0 t0 7 (execL (pro 0) t0) 7 := by
    have := run_seq (pro 0 ++ P) P (pro 0) [] t0 (by simp)
      (by intro i hi; simp [pro, saved] at hi; rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl)
    simpa [hpl] using this
  -- body
  obtain ⟨t1, r1, R1, -⟩ := sim hP h (execL (pro 0) t0) (by omega) (by omega) hR0
  have r1' := r1.shift (pro 0)
  simp only [hpl, Int.toNat_zero, start, List.take_zero, List.map_nil, List.sum_nil] at r1'
  -- epilogue
  obtain ⟨pre, hPe, hpre⟩ := sim_end hP
  have hlay : pro 0 ++ P = (pro 0 ++ pre) ++ suffix ++ [.ret] := by simp [hPe]
  have r2 := run_seq (pro 0 ++ P) [.ret] suffix (pro 0 ++ pre) t1 hlay (by decide)
  have e2 : ((pro 0 ++ pre).length : Int) = 7 + (start C C.length : Nat) := by
    simp [hpl, hpre]
  rw [e2] at r2
  have hepi : suffix.length = 8 := rfl
  have r1rsp : t1.r RSP = sp - 48 := by rw [R1.rsp]; simp only [wEnv]; rw [hsp']
  let u := execL results t1
  have usp : u.r RSP = sp - 48 := r1rsp
  obtain ⟨p1, p2, p3, p4⟩ := pops saved.reverse u (by decide) (by decide)
    (by rw [usp]; omega) (by simpa [u] using R1.sup)
  change (execL epi u).m.mem = t1.m.mem at p4
  have hfr : ∀ p, frame sp p → t1.m.mem p = (execL (saved.map .push) t0).m.mem p := by
    intro p hp; have := R1.frame p (by simp only [wEnv]; rw [hsp']; exact hp)
    rw [this]; show (execL (pro 0) t0).m.mem p = _; rw [htp]; rfl
  refine ⟨h.toSteps, execL suffix t1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := r0.trans (r1'.trans r2)
    rw [hepi] at this
    simpa [Int.add_assoc, Nat.add_assoc] using this
  · rw [hlay]; unfold fetchX
    rw [ite_eq_left (by omega), show (7 + (start C C.length : Int) + 8).toNat =
      (pro 0 ++ pre ++ suffix).length by simp [hpl, hpre, hepi]; omega]
    simp
  · rw [suffix, execL_append, epi]
    change (execL (saved.reverse.map .pop) u).r 0 = _
    rw [p3 0 (by decide) (by decide)]
    exact R1.reg 4 8 rfl
  · rw [suffix, execL_append, epi]
    change (execL (saved.reverse.map .pop) u).r 2 = _
    rw [p3 2 (by decide) (by decide)]
    exact R1.reg 5 9 rfl
  · intro q hq
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem (List.mem_reverse.mpr hq)
    rw [suffix, execL_append, epi]
    change (execL (saved.reverse.map .pop) u).r _ = _
    rw [p2 k hk, List.getElem_reverse, usp]
    simp only [List.length_reverse, hl6] at hk
    change t1.m.mem _ = _
    rw [hfr _ (by simp [frame]; omega), ← u2 _ (by omega)]
    exact congrArg (execL (saved.map .push) t0).m.mem (by omega)
  · rw [suffix, execL_append, epi]
    change (execL (saved.reverse.map .pop) u).r RSP = _
    rw [p1, usp, List.length_reverse, hl6]; omega
  · rw [suffix, execL_append]
    rw [p4, hfr _ (by simp [frame]; omega), u3 _ (by omega)]
  · rw [execL_df, r1.df, execL_df]
  · intro a ha
    rw [suffix, execL_append]
    rw [p4]; exact R1.mem a ha

def body := match lowered with
  | .ok p => p
  | .error _ => []

def program := pro 0 ++ body

theorem lower_ok : lowerA code (suffix ++ [XInstr.ret]) = .ok body := by rfl

/-- The four input homes are already the SysV integer argument registers.
The cursor is a word index, not a byte pointer. -/
theorem arguments {t : XSt} {s : MSt} (rip : UInt64)
    (hreg : ∀ r q, homeO r = some q → t.r q = s.regs r) :
    (proj t rip).reg .rdi = UInt64.ofNat (s.regs 0) ∧
    (proj t rip).reg .rsi = UInt64.ofNat (s.regs 1) ∧
    (proj t rip).reg .rdx = UInt64.ofNat (s.regs 2) ∧
    (proj t rip).reg .rcx = UInt64.ofNat (s.regs 3) := by
  simp [proj, gnum, hreg 0 7 rfl, hreg 1 6 rfl, hreg 2 2 rfl, hreg 3 1 rfl]

/-- SysV integer projection after RET, for the actual guest. As in X64Abi,
entry assumes a readable return slot and a valid return address, in supervisor mode
(`hcpl`; the direct map is supervisor-only). -/
theorem sysv
    {t0 : XSt} (hsp : X86.KBASE + 48 ≤ t0.r RSP) (hcpl : t0.m.cpl ≠ 3)
    {s s' : MSt} {c : Cost Res} {n : Nat} (h : SRun code (wEnv 0 t0) 0 s code.length s' c n)
    (hreg : ∀ r q, homeO r = some q → t0.r q = s.regs r)
    (hword : ∀ r q, homeO r = some q → s.regs r < W)
    (hmem : ∀ a, Win (wEnv 0 t0) a → t0.m.mem (0 + 8 * a - X86.KBASE) = s.mem a)
    (hmword : ∀ a, Win (wEnv 0 t0) a → s.mem a < W)
    (rip0 : UInt64) (he : Hardware.SysVLeaf.entry (proj t0 rip0)) :
    let ra := UInt64.ofNat (t0.m.mem (t0.r RSP - X86.KBASE))
    ∃ t1, XSteps program 0 t0 (7 + start code code.length + 8) t1 (7 + n + 8) ∧
      fetchX program (7 + start code code.length + 8) = some .ret ∧
      UInt64.ofNat (t1.m.mem (t1.r RSP - X86.KBASE)) = ra ∧
      Hardware.SysVLeaf.returned (proj t0 rip0) (proj (exec1 .ret t1) ra) ra ∧
      (proj (exec1 .ret t1) ra).reg .rax = UInt64.ofNat (s'.regs 4) ∧
      (proj (exec1 .ret t1) ra).reg .rdx = UInt64.ofNat (s'.regs 5) ∧
      (∀ a, Win (wEnv 0 t0) a → (exec1 .ret t1).m.mem (0 + 8 * a - X86.KBASE) = s'.mem a) := by
  intro ra
  obtain ⟨-, t1, r, hf, hx, hy, hsv, hrsp, hra, hdf, hm⟩ := wrapper lower_ok hsp hcpl h hreg hword hmem hmword
  refine ⟨t1, r, hf, by rw [hrsp, hra], ⟨?_, ?_, rfl, ?_⟩, ?_, ?_, ?_⟩
  · intro g hg
    simp only [Hardware.SysVLeaf.saved, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [proj, gnum, exec1, RSP, hsv 3 (by decide), hsv 5 (by decide), hsv 12 (by decide),
        hsv 13 (by decide), hsv 14 (by decide), hsv 15 (by decide)]
  · have h4 : t1.r 4 = t0.r 4 := hrsp
    simp [proj, gnum, exec1, RSP, h4]
  · simp [proj, exec1, hdf]; exact he.2
  · simp [proj, gnum, exec1, RSP, hx]
  · simp [proj, gnum, exec1, RSP, hy]
  · exact hm

-- Pinned independently of the running emitter. Changing even a displacement
-- requires rechecking this equality in the kernel.
def expected : List UInt8 := [
  0x53, 0x55, 0x41, 0x54, 0x41, 0x55, 0x41, 0x56, 0x41, 0x57, 0x49, 0xbf,
  0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x01, 0x00,
  0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x49, 0xba, 0xff, 0x00, 0x00, 0x00,
  0x00, 0x00, 0x00, 0x00, 0x49, 0xb8, 0x01, 0x00, 0x00, 0x00, 0x00, 0x00,
  0x00, 0x00, 0x49, 0xb9, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
  0x4e, 0x8d, 0x0c, 0x0f, 0x48, 0x85, 0xd2, 0x0f, 0x84, 0x18, 0x01, 0x00,
  0x00, 0x48, 0x85, 0xc9, 0x0f, 0x84, 0xec, 0x00, 0x00, 0x00, 0x4d, 0x8d,
  0x34, 0xf7, 0x4d, 0x8b, 0x1e, 0x48, 0x8d, 0x34, 0x06, 0x49, 0x89, 0xd6,
  0x45, 0x31, 0xed, 0x49, 0x29, 0xc6, 0x4d, 0x0f, 0x42, 0xf5, 0x4c, 0x89,
  0xf2, 0x49, 0x89, 0xce, 0x45, 0x31, 0xed, 0x49, 0x29, 0xc6, 0x4d, 0x0f,
  0x42, 0xf5, 0x4c, 0x89, 0xf1, 0x4d, 0x85, 0xdb, 0x0f, 0x84, 0xb3, 0x00,
  0x00, 0x00, 0x4d, 0x89, 0xde, 0x45, 0x31, 0xed, 0x49, 0x29, 0xc6, 0x4d,
  0x0f, 0x42, 0xf5, 0x4d, 0x89, 0xf3, 0x4d, 0x85, 0xdb, 0x0f, 0x84, 0x69,
  0x00, 0x00, 0x00, 0x4d, 0x89, 0xde, 0x45, 0x31, 0xed, 0x49, 0x29, 0xc6,
  0x4d, 0x0f, 0x42, 0xf5, 0x4d, 0x89, 0xf3, 0x4d, 0x85, 0xdb, 0x0f, 0x84,
  0x23, 0x00, 0x00, 0x00, 0x48, 0xba, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
  0x00, 0x00, 0x49, 0xb8, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
  0x49, 0xb9, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0xe9, 0x28,
  0x00, 0x00, 0x00, 0x4d, 0x85, 0xc9, 0x0f, 0x84, 0x15, 0x00, 0x00, 0x00,
  0x4d, 0x89, 0xce, 0x45, 0x31, 0xed, 0x49, 0x29, 0xc6, 0x4d, 0x0f, 0x42,
  0xf5, 0x4d, 0x89, 0xf1, 0xe9, 0x0a, 0x00, 0x00, 0x00, 0x49, 0xb9, 0xff,
  0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0xe9, 0x2c, 0x00, 0x00, 0x00,
  0x4d, 0x89, 0xd6, 0x45, 0x31, 0xed, 0x4d, 0x29, 0xce, 0x4d, 0x0f, 0x42,
  0xf5, 0x4c, 0x89, 0xf3, 0x48, 0x85, 0xdb, 0x0f, 0x84, 0x09, 0x00, 0x00,
  0x00, 0x4d, 0x8d, 0x0c, 0x01, 0xe9, 0x0a, 0x00, 0x00, 0x00, 0x49, 0xb9,
  0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0xe9, 0x00, 0x00, 0x00,
  0x00, 0xe9, 0x1e, 0x00, 0x00, 0x00, 0x48, 0xba, 0x00, 0x00, 0x00, 0x00,
  0x00, 0x00, 0x00, 0x00, 0x49, 0xb8, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
  0x00, 0x00, 0x49, 0xb9, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
  0xe9, 0xdf, 0xfe, 0xff, 0xff, 0x4c, 0x89, 0xc0, 0x4c, 0x89, 0xca, 0x41,
  0x5f, 0x41, 0x5e, 0x41, 0x5d, 0x41, 0x5c, 0x5d, 0x5b, 0xc3]

section
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

theorem encoded : encFrom program 0 program = .ok expected := by rfl

theorem decoded : Decodes program expected := decodes lower_ok encoded

theorem exactObject : object = .ok (elfObj "form_invoke" ⟨expected.toArray⟩) := by rfl

end
end FormLang.Backend.X64.Invoke
