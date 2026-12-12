import FormLang.Stage1.Proof
import FormLang.Sys.Core

/-!
# Stage 1 constructed in Sys

The code generator is written directly with the Sys arithmetic, memory and
control combinators. Explicit block sequencing preserves the verified Stage1
syntax tree, including its grouping. No existing Stmt is embedded as a program.
The fixed registers are the Stage1 ABI, not dynamically allocated temporaries.
-/

set_option linter.deprecated false

namespace FormLang.Stage2.SysCodegen
open Isa SelfHost

/-- In-place load into an existing ABI register. -/
def setLoad (dst ptr : Sys.Exp) : Sys.Sys Unit :=
  Sys.emit (.basic (.ld dst.reg ptr.reg))

/-- Sequence nested blocks without changing the source grouping. -/
def thenBlock (first second : Sys.Sys Unit) : Sys.Sys Unit := do
  let (_, a) ← Sys.block first
  let (_, b) ← Sys.block second
  Sys.emit (.seq a b)

local infixr:30 " >>> " => thenBlock

private def li (r n : Nat) := Sys.setImm (Sys.arg r) n
private def add (d a b : Nat) := Sys.setAdd (Sys.arg d) (Sys.arg a) (Sys.arg b)
private def sub (d a b : Nat) := Sys.setSub (Sys.arg d) (Sys.arg a) (Sys.arg b)
private def load (d a : Nat) := setLoad (Sys.arg d) (Sys.arg a)
private def store (a v : Nat) := Sys.store (Sys.arg a) (Sys.arg v)
private def branch (r : Nat) := Sys.ifZero (Sys.arg r)
private def loop (r : Nat) := Sys.whileNz (Sys.arg r)

def append (c s : Stmt) := match c with | .asm [] => s | c => .seq c s
def Emits (m : Sys.Sys Unit) (s : Stmt) : Prop :=
  ∀ (g : Sys.Gen), m g = ((), {g with code := append g.code s})
theorem emit_ok (s : Stmt) : Emits (Sys.emit s) s := by
  intro g
  rfl
theorem block_ok {a : Sys.Sys Unit} {sa : Stmt} (ha : Emits a sa) (g : Sys.Gen) :
    Sys.block a g = (((), sa), g) := by
  change (let p := a {g with code := .asm []}; ((p.1, p.2.code), {p.2 with code := g.code})) = _
  rw [ha]
  rfl
theorem seq_ok {a b : Sys.Sys Unit} {sa sb : Stmt}
    (ha : Emits a sa) (hb : Emits b sb) : Emits (thenBlock a b) (.seq sa sb) := by
  intro g
  change (let pa := Sys.block a g; let pb := Sys.block b pa.2;
    Sys.emit (.seq pa.1.2 pb.1.2) pb.2) = _
  rw [block_ok ha]
  dsimp only
  rw [block_ok hb]
  rfl
theorem branch_ok (r : Sys.Exp) {a b : Sys.Sys Unit} {sa sb : Stmt}
    (ha : Emits a sa) (hb : Emits b sb) : Emits (Sys.ifZero r a b) (.ifz r.reg sa sb) := by
  intro g
  change (let pa := Sys.block a g; let pb := Sys.block b pa.2;
    Sys.emit (.ifz r.reg pa.1.2 pb.1.2) pb.2) = _
  rw [block_ok ha]
  dsimp only
  rw [block_ok hb]
  rfl
theorem loop_ok (r : Sys.Exp) {a : Sys.Sys Unit} {sa : Stmt}
    (ha : Emits a sa) : Emits (Sys.whileNz r a) (.whilenz r.reg sa) := by
  intro g
  change (let pa := Sys.block a g; Sys.emit (.whilenz r.reg pa.1.2) pa.2) = _
  rw [block_ok ha]
  rfl

theorem emits_gen {m : Sys.Sys Unit} {s : Stmt} (h : Emits m s) (base : Nat) :
    Sys.gen m base = s :=
  congrArg (fun p => p.2.code) (h ⟨base, .asm []⟩)

attribute [irreducible] Emits

/-- One decoding step (registers `P=1 N=2 C=3 T=4 X=5 U=6`). -/
def scanBody : Sys.Sys Unit :=
  load 4 1 >>>
  branch 4 (li 5 5 >>> add 1 1 5 >>> li 5 1 >>> add 2 2 5 >>> sub 3 3 5)          -- basic
   (li 5 1 >>> sub 4 4 5 >>>
    branch 4 (add 1 1 5 >>> add 3 3 5)                                       -- seq
    (sub 4 4 5 >>>
     branch 4 (li 5 2 >>> add 1 1 5 >>> add 2 2 5 >>> li 5 1 >>> add 3 3 5)       -- ifz
     (sub 4 4 5 >>>
      branch 4 (li 5 2 >>> add 1 1 5 >>> add 2 2 5)                            -- while
      (add 4 1 5 >>> load 4 4 >>> add 2 2 4 >>> add 6 4 4 >>> add 6 6 6 >>>        -- asm
       add 1 1 6 >>> li 5 2 >>> add 1 1 5 >>> li 5 1 >>> sub 3 3 5))))

def scan : Sys.Sys Unit := li 3 1 >>> li 2 0 >>> loop 3 scanBody

def copyBody : Sys.Sys Unit := load 4 1 >>> store 9 4 >>> li 5 1 >>> add 1 1 5 >>> add 9 9 5 >>> sub 3 3 5
def copy : Sys.Sys Unit := loop 3 copyBody

/-- Emit the word in register `r` at `OP` (`OP=9`, clobbers `5`). -/
def emitW (r : Nat) : Sys.Sys Unit := store 9 r >>> li 5 1 >>> add 9 9 5

/-- Push item `[k, ra, rb]` at `SP=8` (clobbers `5, 6`). -/
def push (k ra rb : Nat) : Sys.Sys Unit :=
  li 6 k >>> store 8 6 >>> li 5 1 >>> add 8 8 5 >>> store 8 ra >>> add 8 8 5 >>> store 8 rb >>> add 8 8 5

/-- Pop the top item into `K=12, A=11, B=13`. -/
def pop : Sys.Sys Unit :=
  li 5 3 >>> sub 8 8 5 >>> load 12 8 >>> li 5 1 >>> add 17 8 5 >>> load 11 17 >>> add 17 17 5 >>> load 13 17

def cBasic : Sys.Sys Unit := (li 5 1 >>> add 1 11 5 >>> li 3 4) >>> copy

def cSeq : Sys.Sys Unit :=
  (li 5 1 >>> add 1 11 5) >>> scan >>> (push 0 1 1 >>> li 5 1 >>> add 14 11 5 >>> push 0 14 14)

def cIfz : Sys.Sys Unit :=
  (li 5 1 >>> add 17 11 5 >>> load 13 17 >>> li 5 2 >>> add 14 11 5 >>> li 4 0 >>> add 1 14 4) >>> scan >>>
  (li 4 0 >>> add 15 2 4 >>> add 16 1 4) >>> scan >>>
  (li 4 6 >>> emitW 4 >>> emitW 13 >>> li 4 0 >>> emitW 4 >>> li 5 2 >>> add 4 2 5 >>> emitW 4 >>>
   push 0 14 14 >>> li 5 1 >>> add 15 15 5 >>> li 4 0 >>> push 1 4 15 >>> push 0 16 16)

def cWhile : Sys.Sys Unit :=
  (li 5 1 >>> add 17 11 5 >>> load 13 17 >>> li 5 2 >>> add 14 11 5 >>> li 4 0 >>> add 1 14 4) >>> scan >>>
  (li 4 6 >>> emitW 4 >>> emitW 13 >>> li 4 0 >>> emitW 4 >>> li 5 2 >>> add 4 2 5 >>> emitW 4 >>>
   li 5 1 >>> add 15 2 5 >>> li 4 1 >>> push 1 4 15 >>> push 0 14 14)

def cAsm : Sys.Sys Unit :=
  (li 5 1 >>> add 17 11 5 >>> load 3 17 >>> add 3 3 3 >>> add 3 3 3 >>> li 5 2 >>> add 1 11 5) >>> copy

/-- Dispatch on the tag at `A`. -/
def cComp : Sys.Sys Unit :=
  load 4 11 >>>
  branch 4 cBasic (li 5 1 >>> sub 4 4 5 >>>
   branch 4 cSeq (sub 4 4 5 >>>
    branch 4 cIfz (sub 4 4 5 >>>
     branch 4 cWhile cAsm)))

def cJmp : Sys.Sys Unit := li 4 7 >>> emitW 4 >>> emitW 11 >>> emitW 13 >>> li 4 0 >>> emitW 4

def mainBody : Sys.Sys Unit := pop >>> branch 12 cComp cJmp >>> sub 19 8 10

/-- **The stage-1 compiler.** -/
def stage1 : Sys.Sys Unit :=
  li 1 IN >>> scan >>>
  (li 5 OUT >>> add 20 1 5 >>> add 6 2 2 >>> add 6 6 6 >>> add 20 20 6 >>>
   li 5 IN >>> sub 3 1 5 >>> li 1 IN >>> li 4 0 >>> add 9 20 4) >>> copy >>>
  (li 4 0 >>> add 10 9 4 >>> add 8 9 4 >>> push 0 20 20 >>> li 9 OUT >>> sub 19 8 10) >>>
  loop 19 mainBody

/-- Public name of the high-level compiler generator. -/
abbrev codegen := stage1

local infixr:30 " >>>ₚ " => seq_ok

private theorem li_code (r n : Nat) : Emits (li r n) (SelfHost.Stage1.li r n) := emit_ok _
private theorem add_code (d a b : Nat) : Emits (add d a b) (SelfHost.Stage1.addI d a b) := emit_ok _
private theorem sub_code (d a b : Nat) : Emits (sub d a b) (SelfHost.Stage1.subI d a b) := emit_ok _
private theorem load_code (d a : Nat) : Emits (load d a) (SelfHost.Stage1.ldI d a) := emit_ok _
private theorem store_code (a v : Nat) : Emits (store a v) (SelfHost.Stage1.stI a v) := emit_ok _

private theorem scanBody_code  :
    Emits (scanBody) (SelfHost.Stage1.scanBody) :=
  load_code 4 1 >>>ₚ
    branch_ok (Sys.arg 4) (li_code 5 5 >>>ₚ add_code 1 1 5 >>>ₚ li_code 5 1 >>>ₚ add_code 2 2 5 >>>ₚ sub_code 3 3 5)          
     (li_code 5 1 >>>ₚ sub_code 4 4 5 >>>ₚ
      branch_ok (Sys.arg 4) (add_code 1 1 5 >>>ₚ add_code 3 3 5)                                       
      (sub_code 4 4 5 >>>ₚ
       branch_ok (Sys.arg 4) (li_code 5 2 >>>ₚ add_code 1 1 5 >>>ₚ add_code 2 2 5 >>>ₚ li_code 5 1 >>>ₚ add_code 3 3 5)       
       (sub_code 4 4 5 >>>ₚ
        branch_ok (Sys.arg 4) (li_code 5 2 >>>ₚ add_code 1 1 5 >>>ₚ add_code 2 2 5)                            
        (add_code 4 1 5 >>>ₚ load_code 4 4 >>>ₚ add_code 2 2 4 >>>ₚ add_code 6 4 4 >>>ₚ add_code 6 6 6 >>>ₚ        
         add_code 1 1 6 >>>ₚ li_code 5 2 >>>ₚ add_code 1 1 5 >>>ₚ li_code 5 1 >>>ₚ sub_code 3 3 5))))

private theorem scan_code  :
    Emits (scan) (SelfHost.Stage1.scan) :=
  li_code 3 1 >>>ₚ li_code 2 0 >>>ₚ loop_ok (Sys.arg 3) scanBody_code

private theorem copyBody_code  :
    Emits (copyBody) (SelfHost.Stage1.copyBody) :=
  load_code 4 1 >>>ₚ store_code 9 4 >>>ₚ li_code 5 1 >>>ₚ add_code 1 1 5 >>>ₚ add_code 9 9 5 >>>ₚ sub_code 3 3 5

private theorem copy_code  :
    Emits (copy) (SelfHost.Stage1.copy) :=
  loop_ok (Sys.arg 3) copyBody_code

private theorem emitW_code (r : Nat) :
    Emits (emitW r) (SelfHost.Stage1.emitW r) :=
  store_code 9 r >>>ₚ li_code 5 1 >>>ₚ add_code 9 9 5

private theorem push_code (k ra rb : Nat) :
    Emits (push k ra rb) (SelfHost.Stage1.push k ra rb) :=
  li_code 6 k >>>ₚ store_code 8 6 >>>ₚ li_code 5 1 >>>ₚ add_code 8 8 5 >>>ₚ store_code 8 ra >>>ₚ add_code 8 8 5 >>>ₚ store_code 8 rb >>>ₚ add_code 8 8 5

private theorem pop_code  :
    Emits (pop) (SelfHost.Stage1.pop) :=
  li_code 5 3 >>>ₚ sub_code 8 8 5 >>>ₚ load_code 12 8 >>>ₚ li_code 5 1 >>>ₚ add_code 17 8 5 >>>ₚ load_code 11 17 >>>ₚ add_code 17 17 5 >>>ₚ load_code 13 17

private theorem cBasic_code  :
    Emits (cBasic) (SelfHost.Stage1.cBasic) :=
  (li_code 5 1 >>>ₚ add_code 1 11 5 >>>ₚ li_code 3 4) >>>ₚ copy_code

private theorem cSeq_code  :
    Emits (cSeq) (SelfHost.Stage1.cSeq) :=
  (li_code 5 1 >>>ₚ add_code 1 11 5) >>>ₚ scan_code >>>ₚ (push_code 0 1 1 >>>ₚ li_code 5 1 >>>ₚ add_code 14 11 5 >>>ₚ push_code 0 14 14)

private theorem cIfz_code  :
    Emits (cIfz) (SelfHost.Stage1.cIfz) :=
  (li_code 5 1 >>>ₚ add_code 17 11 5 >>>ₚ load_code 13 17 >>>ₚ li_code 5 2 >>>ₚ add_code 14 11 5 >>>ₚ li_code 4 0 >>>ₚ add_code 1 14 4) >>>ₚ scan_code >>>ₚ
    (li_code 4 0 >>>ₚ add_code 15 2 4 >>>ₚ add_code 16 1 4) >>>ₚ scan_code >>>ₚ
    (li_code 4 6 >>>ₚ emitW_code 4 >>>ₚ emitW_code 13 >>>ₚ li_code 4 0 >>>ₚ emitW_code 4 >>>ₚ li_code 5 2 >>>ₚ add_code 4 2 5 >>>ₚ emitW_code 4 >>>ₚ
     push_code 0 14 14 >>>ₚ li_code 5 1 >>>ₚ add_code 15 15 5 >>>ₚ li_code 4 0 >>>ₚ push_code 1 4 15 >>>ₚ push_code 0 16 16)

private theorem cWhile_code  :
    Emits (cWhile) (SelfHost.Stage1.cWhile) :=
  (li_code 5 1 >>>ₚ add_code 17 11 5 >>>ₚ load_code 13 17 >>>ₚ li_code 5 2 >>>ₚ add_code 14 11 5 >>>ₚ li_code 4 0 >>>ₚ add_code 1 14 4) >>>ₚ scan_code >>>ₚ
    (li_code 4 6 >>>ₚ emitW_code 4 >>>ₚ emitW_code 13 >>>ₚ li_code 4 0 >>>ₚ emitW_code 4 >>>ₚ li_code 5 2 >>>ₚ add_code 4 2 5 >>>ₚ emitW_code 4 >>>ₚ
     li_code 5 1 >>>ₚ add_code 15 2 5 >>>ₚ li_code 4 1 >>>ₚ push_code 1 4 15 >>>ₚ push_code 0 14 14)

private theorem cAsm_code  :
    Emits (cAsm) (SelfHost.Stage1.cAsm) :=
  (li_code 5 1 >>>ₚ add_code 17 11 5 >>>ₚ load_code 3 17 >>>ₚ add_code 3 3 3 >>>ₚ add_code 3 3 3 >>>ₚ li_code 5 2 >>>ₚ add_code 1 11 5) >>>ₚ copy_code

private theorem cComp_code  :
    Emits (cComp) (SelfHost.Stage1.cComp) :=
  load_code 4 11 >>>ₚ
    branch_ok (Sys.arg 4) cBasic_code (li_code 5 1 >>>ₚ sub_code 4 4 5 >>>ₚ
     branch_ok (Sys.arg 4) cSeq_code (sub_code 4 4 5 >>>ₚ
      branch_ok (Sys.arg 4) cIfz_code (sub_code 4 4 5 >>>ₚ
       branch_ok (Sys.arg 4) cWhile_code cAsm_code)))

private theorem cJmp_code  :
    Emits (cJmp) (SelfHost.Stage1.cJmp) :=
  li_code 4 7 >>>ₚ emitW_code 4 >>>ₚ emitW_code 11 >>>ₚ emitW_code 13 >>>ₚ li_code 4 0 >>>ₚ emitW_code 4

private theorem mainBody_code  :
    Emits (mainBody) (SelfHost.Stage1.mainBody) :=
  pop_code >>>ₚ branch_ok (Sys.arg 12) cComp_code cJmp_code >>>ₚ sub_code 19 8 10

private theorem stage1_code  :
    Emits (stage1) (SelfHost.Stage1.stage1) :=
  li_code 1 IN >>>ₚ scan_code >>>ₚ
    (li_code 5 OUT >>>ₚ add_code 20 1 5 >>>ₚ add_code 6 2 2 >>>ₚ add_code 6 6 6 >>>ₚ add_code 20 20 6 >>>ₚ
     li_code 5 IN >>>ₚ sub_code 3 1 5 >>>ₚ li_code 1 IN >>>ₚ li_code 4 0 >>>ₚ add_code 9 20 4) >>>ₚ copy_code >>>ₚ
    (li_code 4 0 >>>ₚ add_code 10 9 4 >>>ₚ add_code 8 9 4 >>>ₚ push_code 0 20 20 >>>ₚ li_code 9 OUT >>>ₚ sub_code 19 8 10) >>>ₚ
    loop_ok (Sys.arg 19) mainBody_code

/-- Full generator-state equality for composition with other Sys blocks. -/
theorem codegen_run (n : Nat) :
    codegen ⟨n, .skip⟩ = ((), ⟨n, SelfHost.Stage1.stage1⟩) := by
  have h := stage1_code
  unfold Emits at h
  exact h ⟨n, .skip⟩

/-- Exact emitted syntax equality, for every allocator base. -/
theorem codegen_gen (base : Nat := 16) :
    Sys.gen codegen base = SelfHost.Stage1.stage1 :=
  emits_gen stage1_code base

/-- The Sys compiler meets the existing all-input compiler contract. -/
theorem codegen_spec : CompilerSpec (Sys.gen codegen) := by
  rw [codegen_gen]
  exact SelfHost.Stage1.stage1_spec

/-- The Sys compiler's own image is exactly the verified Stage1 image. -/
theorem codegen_image :
    assemble (compile (Sys.gen codegen)) =
      assemble (compile SelfHost.Stage1.stage1) := by
  rw [codegen_gen]

/-- Self-compilation terminates and reproduces its complete machine image. -/
theorem codegen_fixpoint (st : MSt) (hin : At st.mem IN (ser (Sys.gen codegen))) :
    ∃ st' c, Eval (Sys.gen codegen) st st' c ∧
      At st'.mem OUT (assemble (compile (Sys.gen codegen))) :=
  bootstrap_fixpoint codegen_spec st hin

end FormLang.Stage2.SysCodegen
