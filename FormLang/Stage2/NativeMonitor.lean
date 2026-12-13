import FormLang.Stage2.NativeDecode

/-! Monitor entry, after hardware has vectored to the first word of `Rv64.handler`.
PCs count words. Assume stable M-mode CSR reads (the supplied `retired` is the
sample on entry), no intervening traps and unchanged instruction memory. Cause 9
is an S-mode ECALL under the RISC-V privileged ISA v1.12. No claims here about
hardware trap delivery, timer calibration or device responses. -/
namespace FormLang.Stage2.NativeMonitor
open Backend.Rv64

/-- Only add read-only CSRRS with rs1 = x0 to the payload semantics. -/
inductive Steps (code : List Nat) (csr : Nat → Nat) :
    Int → RSt → Int → RSt → Nat → Prop where
  | refl {pc t} : Steps code csr pc t pc t 0
  | plain {pc t w i pc' endPC u n} :
      0 ≤ pc → code[pc.toNat]? = some w → NativeDecode.decode w = some i →
      next i pc t = some pc' → Steps code csr pc' (exec1 i t) endPC u n →
      Steps code csr pc t endPC u (n+1)
  | read {pc t w endPC u n} :
      0 ≤ pc → code[pc.toNat]? = some w → w < 2^32 →
      w % 128 = 0x73 → w / 4096 % 256 = 2 →
      Steps code csr (pc+1) (t.set (w / 128 % 32) (csr (w / 1048576))) endPC u n →
      Steps code csr pc t endPC u (n+1)

def prefixWords : List Nat :=
  [0xb0202373, 0x340022f3, 0x40530433, 0x100005b7, 0x342024f3, 0x00900513, 0x22a48063]

/-- Independent word witnesses for the fixed ASCII and decimal fragments.
Each literal character is ADDI x12,x0,c followed by SB x12,0(x11). -/
def literal (s : String) : List Nat :=
  s.toList.flatMap fun c => [c.toNat * 1048576 + 0x613, 0x00c58023]

def decimal : List Nat :=
  [0x806b7, 0xf06869b, 0xc69693, 0x2068693, 0x80837, 0xf08081b, 0xc81813, 0x2080813,
   0xa00713, 0x2e477b3, 0x3078793, 0xfff68693, 0xf68023, 0x2e45433, 0xfe0416e3,
   0x6c783, 0xf58023, 0x168693, 0xff069ae3]

def faultWords : List Nat :=
  literal "\n[rv64] FAULT mcause=" ++ [0x34202473] ++ decimal ++
  literal " mepc=" ++ [0x34102473] ++ decimal ++ literal " mtval=" ++ [0x34302473] ++
  decimal ++ literal "\n" ++ [0x1008b7, 0x13637, 0x3336061b, 0xc8a023, 0x6f]

def successWords : List Nat :=
  literal "\n[rv64] instret=" ++ decimal ++ literal "\n" ++
  [0x1008b7, 0x5637, 0x5556061b, 0xc8a023, 0x6f]

set_option maxRecDepth 4096 in
theorem handler_layout : handler = prefixWords ++ (faultWords ++ successWords) := by rfl

/-- The branch displacement is decoded from the production word, not
recomputed from the intended sizes of the two reports. -/
theorem handler_dispatch (csr : Nat → Nat) (t : RSt) :
    ∃ u, Steps handler csr 0 t (if csr 0x342 = 9 then 142 else 7) u 7 ∧
      u.rd 8 = wr ((csr 0xb02 : Int) - csr 0x340) ∧ u.rd 11 = UART_PA ∧
      u.rd 9 = csr 0x342 ∧ u.rd 10 = 9 ∧ u.mem = t.mem := by
  rw [handler_layout]
  refine ⟨(((((t.set 6 (csr 0xb02)).set 5 (csr 0x340)).set 8
    (wr ((csr 0xb02 : Int) - csr 0x340))).set 11 UART_PA).set 9 (csr 0x342)).set 10 9, ?_, ?_⟩
  · refine Steps.read (w := 0xb0202373) (by decide) rfl (by decide) rfl rfl ?_
    refine Steps.read (w := 0x340022f3) (by decide) rfl (by decide) rfl rfl ?_
    refine Steps.plain (w := 0x40530433) (i := .sub 8 6 5) (pc' := 3) (by decide) rfl rfl rfl ?_
    refine Steps.plain (w := 0x100005b7) (i := .lui 11 65536) (pc' := 4) (by decide) rfl rfl rfl ?_
    refine Steps.read (w := 0x342024f3) (by decide) rfl (by decide) rfl rfl ?_
    refine Steps.plain (w := 0x00900513) (i := .addi 10 0 9) (pc' := 6) (by decide) rfl rfl rfl ?_
    refine Steps.plain (w := 0x22a48063) (i := .beq 9 10 136) (by decide) rfl rfl ?_ .refl
    rfl
  · exact ⟨rfl,rfl,rfl,rfl,rfl⟩

/-- Conservative report control flow, allowing both outcomes at every BNE.
Only the two decimal loop branches, the terminal JAL x0,0 and straight-line
opcodes used in the reports are accepted. No nested traps or code mutation. -/
def successors (pc w : Nat) : List Nat :=
  if w = 0xfe0416e3 then [pc+1, pc-5]
  else if w = 0xff069ae3 then [pc+1, pc-3]
  else if w = 0x6f then [pc]
  else if w % 128 ∈ [3, 19, 27, 35, 51, 55] || (w % 128 = 0x73 && w / 4096 % 256 = 2) then [pc+1]
  else []

private def confined (x : Nat × Nat) : Bool :=
  let (w, pc) := x
  let edges := successors pc w
  !edges.isEmpty && edges.all fun q => decide (7 ≤ q ∧ q < 200 ∧ (q < 142 ↔ pc < 142))

private theorem reports_closed : ((faultWords ++ successWords).zipIdx 7).all confined = true := by
  decide +kernel

/-- Every instruction in either report has a recognized successor set and
all possible next PCs stay in the same report, even if poweroff is ignored. -/
theorem report_separation {pc w : Nat} (lo : 7 ≤ pc) (fetch : handler[pc]? = some w) :
    successors pc w ≠ [] ∧ ∀ q ∈ successors pc w, 7 ≤ q ∧ q < 200 ∧ (q < 142 ↔ pc < 142) := by
  rw [handler_layout, List.getElem?_append_right (show prefixWords.length ≤ pc from lo)] at fetch
  have h := List.all_eq_true.mp reports_closed (w,pc)
    (List.mk_mem_zipIdx_iff_le_and_getElem?_sub.mpr ⟨lo,fetch⟩)
  simpa [confined,List.all_eq_true] using h

end FormLang.Stage2.NativeMonitor
