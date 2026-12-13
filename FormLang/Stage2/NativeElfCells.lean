import FormLang.Stage2.NativeElfProof

/-! The ELF writer's actual cells fit uint32 before serialization. -/
namespace FormLang.Stage2.NativeElf
open Isa SysCodegen Backend

-- Reuse the execution and readback lemmas for the production writer.
open Lean in
local macro "elf%" n:ident : term =>
  pure (mkIdent (Name.num `_private.FormLang.Stage2.NativeElfProof 0 ++
    (`FormLang.Stage2.NativeElf ++ n.getId)))

open Lean Parser.Tactic in
local macro "unfold_elf" n:ident loc:(location)? : tactic => do
  let id := mkIdent (Name.num `_private.FormLang.Stage2.NativeElfProof 0 ++
    (`FormLang.Stage2.NativeElf ++ n.getId))
  `(tactic| unfold $id:ident $[$loc]?)

private def Fits (xs : List Nat) := ∀ w ∈ xs, w < 2^32

private theorem joined {xs ys : List Nat} (hx : Fits xs) (hy : Fits ys) : Fits (xs ++ ys) := by
  intro w hw
  exact (List.mem_append.mp hw).elim (hx w) (hy w)

private theorem zeros (n : Nat) : Fits (List.replicate n 0) := by
  intro w hw
  rw [(List.mem_replicate.mp hw).2]
  decide

private theorem header_fit (n : Nat) (h : n < 2^32) : Fits ((elf% preamble) n) := by
  unfold_elf preamble
  simp [Fits, Rv64.RAM, h]

private theorem boot_fit : Fits (elf% boot) := by unfold Fits; decide +kernel
private theorem handler_fit : Fits Rv64.handler := by unfold Fits; decide +kernel

private theorem tables_fit : Fits ((elf% readWords) (elf% fixed) (elf% root) 3072) := by
  intro w hw
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hw
  rw [(elf% fixed_table) _ (Nat.le_add_right _ _)]
  have parity : i = i/2*2 ∨ i = i/2*2+1 := by omega
  rcases parity with he | ho
  · rw [he, elf% tbl_lo]
    exact (elf% pte_bound) _
  · rw [ho, ← Nat.add_assoc, elf% tbl_hi]
    decide

private theorem fixed_fit : Fits ((elf% readWords) (elf% fixed) (elf% seg) 4096) := by
  rw [show 4096 = 512+(512+3072) from rfl, elf% read_split, elf% read_boot,
    elf% read_split, elf% read_handler]
  exact joined (joined boot_fit (zeros _)) (joined (joined handler_fit (zeros _)) tables_fit)

/-- No high bits are discarded in the published ELF, including the header,
boot code, trap handler, page tables and the supplied payload. -/
theorem cells_fit (s : MSt) (alloc : Nat) (ws : List Nat)
    (hr : s.regs 2 = payload + ws.length) (hn : 0 < ws.length) (hm : ws.length ≤ maxWords)
    (hw : ∀ i (h : i < ws.length), s.mem (payload+i) = ws[i])
    (fits : ∀ w ∈ ws, w < 2^32) {t : MSt} {c : Cost Res}
    (run : Steps (compile (Sys.gen package alloc)) 0 s (compile (Sys.gen package alloc)).length t c) :
    ∀ w ∈ ((List.range (s.regs 2 - base)).map fun i => t.mem (base+i)), w < 2^32 := by
  obtain ⟨u,_,e,_,ht⟩ := (elf% package_run) s alloc
  have h : payload < s.regs 2 ∧ s.regs 2 ≤ payload + maxWords := by omega
  unfold_elf output at ht
  simp only [ite_eq_left h] at ht
  have len : s.regs 2-base = 1024+(4096+ws.length) := by
    rw [hr,show payload = base+5120 from rfl]; omega
  have bound : (elf% bytes) (s.regs 2) < 2^32 := by
    change (s.regs 2 - (elf% seg))*4 < 2^32
    rw [hr,show payload = (elf% seg)+4096 from rfl]
    unfold maxWords at hm
    omega
  change Fits ((elf% readWords) t.mem base (s.regs 2-base))
  rw [(Steps.det (fetch_end _) run (compile_run e)).1,ht,len,elf% read_split,elf% read_hdr,
    show base+1024 = (elf% seg) from rfl,elf% read_split,elf% read_fixed,
    show (elf% seg)+4096 = payload from rfl,(elf% read_payload) s _ ws hw]
  exact joined (joined (header_fit _ bound) (zeros _)) (joined fixed_fit fits)

end FormLang.Stage2.NativeElf
