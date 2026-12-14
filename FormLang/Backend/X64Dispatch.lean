import FormLang.Architecture.BootDispatch
import FormLang.Backend.X64Abi
import FormLang.Backend.X64Enc

namespace FormLang.Backend.X64.Dispatch
open Isa Sys Architecture.BootDispatch

abbrev code := compile (gen dispatch)

def body : List XInstr := [
  .leaS 14 15 7, .st 14 2, .leaS 14 15 6, .ld 0 14, .test 0, .jz 4,
  .leaS 14 15 1, .st 14 0, .jmp 3, .leaS 14 15 1, .st 14 2]

abbrev image := body ++ [.ret]
abbrev program := pro 0 ++ body ++ epi ++ [.ret]

theorem lowers : lowerA code = .ok image := rfl
theorem native_lowers : fnCode code 0 = .ok program := rfl

/-- Only the peer and current slots must differ. If the result aliases either,
the final store wins, as specified by `footprint`. -/
structure Slots (E : Env) (s : MSt) : Prop where
  sep : separated s
  current : Win E (s.regs 0)
  peer : Win E (s.regs 1)
  result : Win E (s.regs 3)

/-- Core instruction count, excluding RET. The nonempty path jumps over the fallback. -/
def ticks (peer : Nat) := if peer = 0 then 8 else 9

theorem safe_run {E s} (a : Slots E s) :
    ∃ u, SRun code E 0 s code.length u (price selected (decide (s.mem (s.regs 1) = 0)))
      (ticks (s.mem (s.regs 1))) ∧ footprint s u := by
  have st := SRun.one (E := E) (s := s) (show fetch code 0 = some (.basic (.st 0 2)) from rfl) a.current
  let t := execB (.st 0 2) s
  have ld := SRun.one (E := E) (s := t) (show fetch code 1 = some (.basic (.ld 16 1)) from rfl) a.peer
  let v := execB (.ld 16 1) t
  have bz := SRun.one (E := E) (s := v) (show fetch code 2 = some (.bz 16 3) from rfl) trivial
  have sep : s.regs 1 ≠ s.regs 0 := a.sep
  have read : v.regs 16 = s.mem (s.regs 1) := by simp [v,t,execB,upd,sep]
  suffices ∃ u c, SRun code E 0 s code.length u c (ticks (s.mem (s.regs 1))) by
    obtain ⟨u,c,r⟩ := this
    obtain ⟨_,e,m⟩ := dispatch_exact s a.sep
    obtain ⟨rfl,eq⟩ := Steps.det (show fetch code code.length = none from rfl) r.toSteps e
    exact ⟨u,r.cast rfl rfl eq,m⟩
  unfold ticks
  split <;> rename_i h <;> simp only [stepI, read, h, ite_true, ite_false] at bz
  · have out := SRun.one (E := E) (s := v) (show fetch code 5 = some (.basic (.st 3 2)) from rfl) a.result
    exact ⟨_,_,((st.trans ld).trans bz).trans out⟩
  · have out := SRun.one (E := E) (s := v) (show fetch code 3 = some (.basic (.st 3 16)) from rfl) a.result
    have j := SRun.one (E := E) (s := execB (.st 3 16) v) (show fetch code 4 = some (.jmp 2) from rfl) trivial
    exact ⟨_,_,(((st.trans ld).trans bz).trans out).trans j⟩

theorem execute {E s t} (h : Rel E s t) (a : Slots E s) :
    ∃ u v, XSteps image 0 t 11 v (ticks (s.mem (s.regs 1))) ∧ Rel E u v ∧
      footprint s u ∧ fetchX image 11 = some .ret := by
  obtain ⟨u,r,m⟩ := safe_run a
  obtain ⟨_,v,x,y,z⟩ := compile_correct lowers r h
  exact ⟨u,v,x,y,m,z⟩

/-- GP=0 direct-map model. RDI, RSI and RCX hold word indices, RDX the token.
`Win` excludes the wrapper frame and return slot. -/
structure Entry (t : XSt) : Prop where
  stack : X86.KBASE + 48 ≤ t.r RSP
  words : ∀ r q, homeO r = some q → t.r q < W
  memory : ∀ j, Win (wEnv 0 t) j → t.m.mem (8*j - X86.KBASE) < W
  sep : t.r 6 ≠ t.r 7
  current : Win (wEnv 0 t) (t.r 7)
  peer : Win (wEnv 0 t) (t.r 6)
  result : Win (wEnv 0 t) (t.r 1)
  /-- Supervisor mode: the arena and stack are in the supervisor-only direct map. -/
  supervisor : t.m.cpl ≠ 3

def word (t : XSt) (j : Nat) := t.m.mem (8*j - X86.KBASE)

/-- The same execution witnesses both the SysV return and the two ordered
stores. Counts include the wrapper but stop immediately before RET. -/
theorem sysv {t : XSt} (e : Entry t) (rip : UInt64) (he : Hardware.SysVLeaf.entry (proj t rip)) :
    let ra := UInt64.ofNat (t.m.mem (t.r RSP - X86.KBASE))
    let peer := word t (t.r 6)
    ∃ v, XSteps program 0 t 24 v (7 + ticks peer + 6) ∧ fetchX program 24 = some .ret ∧
      UInt64.ofNat (v.m.mem (v.r RSP - X86.KBASE)) = ra ∧
      Hardware.SysVLeaf.returned (proj t rip) (proj (exec1 .ret v) ra) ra ∧
      ∀ j, Win (wEnv 0 t) j → word (exec1 .ret v) j =
        upd (upd (word t) (t.r 7) (t.r 2)) (t.r 1) (pick (t.r 2) peer) j := by
  intro ra peer
  let s : MSt := ⟨fun r => t.r ((homeO r).getD 0), word t⟩
  have reg : ∀ r q, homeO r = some q → t.r q = s.regs r := by
    intro r q h; simp [s,h]
  obtain ⟨u,r,m⟩ := safe_run (s := s) (E := wEnv 0 t) ⟨e.sep,e.current,e.peer,e.result⟩
  obtain ⟨v,x,f,hra,ret,mem⟩ := wrapper_sysv native_lowers e.stack e.supervisor r reg
    (fun i q h => by rw [← reg i q h]; exact e.words i q h)
    (fun j _ => by simp [s,word]) e.memory rip he
  refine ⟨v,x,f,hra,ret,?_⟩
  intro j hj
  have eq := mem j hj
  unfold footprint at m
  rw [Nat.zero_add,m] at eq
  exact eq

/-- Pinned `.text` bytes, independent of the encoder at export time. -/
def expected : List UInt8 := [
  0x53, 0x55, 0x41, 0x54, 0x41, 0x55, 0x41, 0x56, 0x41, 0x57, 0x49, 0xbf,
  0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x4d, 0x8d, 0x34, 0xff,
  0x49, 0x89, 0x16, 0x4d, 0x8d, 0x34, 0xf7, 0x49, 0x8b, 0x06, 0x48, 0x85,
  0xc0, 0x0f, 0x84, 0x0c, 0x00, 0x00, 0x00, 0x4d, 0x8d, 0x34, 0xcf, 0x49,
  0x89, 0x06, 0xe9, 0x07, 0x00, 0x00, 0x00, 0x4d, 0x8d, 0x34, 0xcf, 0x49,
  0x89, 0x16, 0x41, 0x5f, 0x41, 0x5e, 0x41, 0x5d, 0x41, 0x5c, 0x5d, 0x5b,
  0xc3]

theorem encoded : encFrom program 0 program = .ok expected := by rfl

theorem decoded :
    expected.length = bpos program program.length ∧ ∀ k (hk : k < program.length),
      dec ((expected.map UInt8.toNat).drop (bpos program k)) =
        some (withRel (relAt program k program[k]) program[k], blen program[k]) ∧
      ∀ o, program[k] = .jz o ∨ program[k] = .jmp o →
        0 ≤ (k : Int) + o ∧ (k : Int) + o ≤ program.length ∧
        (bpos program (k+1) : Int) + relAt program k program[k] =
          bpos program ((k : Int) + o).toNat := by
  obtain ⟨len,instr⟩ := object_decodes native_lowers encoded
  exact ⟨len, fun k hk => ⟨(instr k hk).1, fun _ h => relAt_target h (instr k hk).2⟩⟩

theorem exactObject : object "form_dispatch" code =
    .ok (elfObj "form_dispatch" ⟨expected.toArray⟩) := by rfl

end FormLang.Backend.X64.Dispatch
