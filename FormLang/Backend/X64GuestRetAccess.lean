import FormLang.Backend.X64Receipt
import FormLang.Backend.X64GuestCall

/-! The terminal RET of the uninterrupted paired guest. `exec1 .ret` models
RSP, not instruction fetch. Read the destination via the live data translation
and separately check the ELF bytes and CPL3 walks at that destination. -/
namespace FormLang.Backend.X64.Guest.RetAccess
open Sys KBootPages KService KInvoke PairedService Placement Low.Wrapper

/-- No fallback to a direct memory key on translation failure. -/
def destination (z : XSt) : Option Nat :=
  match X86.xlate z.m (z.r RSP) false with
  | (some p, _, _, mem) => some (mem p)
  | _ => none

private theorem keep {x y : XSt} {t} (s : Dispatch.Low.Stable x y) (w : StackHit t x.m) :
    StackHit t y.m := by
  simpa only [StackHit, X86.pcid, X86.allowed, s.tlb, s.cr3, s.cpl, s.smap, s.ac, s.pkru] using w

structure Return (t : Tenant) (z : XSt) : Prop where
  atRet : fetchX Invoke.program exitPC = some .ret
  user : z.m.cpl = 3
  stack : StackHit t z.m
  rsp : z.r RSP = 0x204ff8
  slot : X86.xlate z.m (z.r RSP) false = (some (Shim.slotPA t),z.m.tlb,0,z.m.mem)
  word : z.m.mem (Shim.slotPA t) = 0x200039
  target : destination z = some 0x200039
  address : Low.Wrapper.address t z = 0x200039
  popped : (exec1 .ret z).r RSP = 0x205000

/-- The saved word is the untruncated CALL fall-through, not an assumption
on the initial stack or an equality only modulo the machine word width. -/
theorem every_return {b t q x y z n} (h : Input b t q) (start : Call.Start b t x)
    (shim : Shim.Post b t q x y) (path : XSteps Invoke.program 0 y exitPC z n) :
    Return t z ∧ z.m.cr3 = x.m.cr3 := by
  have e : Entry b t q y := ⟨shim.entry.hit,keep shim.stable start.stack,shim.stack,
    shim.direction,shim.arg,shim.ptr,shim.len,shim.gas,shim.fit,shim.entry.payload⟩
  have r := Low.Wrapper.every_return h e path
  have st := shim.stable.trans r.stable
  have sp' := r.stack.trans shim.stack
  have word : z.m.mem (stackPA t top) = 0x200039 :=
    (r.outside _ (Or.inr (Nat.le_refl _))).trans shim.ret
  refine ⟨⟨r.atRet,st.cpl.trans start.ready.hit.1,keep st start.stack,sp',r.slot,word,?_,?_,?_⟩,st.cr3⟩
  · rw [destination,r.slot]; exact congrArg some word
  · rw [Low.Wrapper.address,word]; rfl
  · change z.r RSP + 8 = _
    rw [sp']

structure SlotByte (b : ByteArray) (t : Tenant) (z : XSt) (v p : Nat) : Prop where
  low : v < X86.KBASE
  range : 0x204ff8 ≤ v ∧ v < 0x205000
  physical : (root t + 5)*4096 + 4088 ≤ p ∧ p < (root t + 6)*4096
  own : privateByte t p
  isolated : ¬ privateByte (peer t) p
  live : X86.xlate z.m v false = (some p,z.m.tlb,0,z.m.mem)
  image : ∀ k a, Walk b (z.m.cr3 / 4096) k v a ↔ k ≠ .fetch ∧ a = p

theorem Return.bytes {b t z} (r : Return t z) (pages : KBootPages.accept b)
    (cr : z.m.cr3 = jobCR3 b t) (i : Nat) (hi : i < 8) :
    SlotByte b t z (z.r RSP + i) (Shim.slotPA t + i) := by
  rw [r.rsp]
  have hv : frame sp (0x204ff8 + i) := by rw [frame_bytes]; omega
  have eq : stackPA t (0x204ff8 + i) = Shim.slotPA t + i := by
    unfold stackPA pageVA Shim.slotPA; omega
  refine ⟨by unfold X86.KBASE; omega,by omega,by unfold Shim.slotPA; omega,
    by unfold privateByte Shim.slotPA; omega,?_,?_,?_⟩
  · cases t <;> simp [privateByte,peer,Shim.slotPA,root] <;> omega
  · rw [← eq]; exact stack_translate r.stack hv false
  · intro k a
    rw [cr,stack_walk pages t k hv,← eq]; rfl

/-- The shared text is RX, unlike both private pages. This is an exact walk
under the job's checked CR3, not just a bound conditional on a successful fetch. -/
theorem text_walk {b} (pages : KBootPages.accept b) (t : Tenant) (k : KBootPages.Access)
    {v : Nat} (lo : 0x200000 ≤ v) (hi : v < 0x201000) (a : Nat) :
    Walk b (jobCR3 b t / 4096) k v a ↔ k ≠ .write ∧ a = v := by
  simp only [KBootPages.accept, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at pages
  have e0 := checked pages.1 t 0 (by decide) 0 (by decide)
  have e1 := checked pages.1 t 1 (by decide) 0 (by decide)
  have e2 := checked pages.1 t 2 (by decide) 1 (by decide)
  have e3 := checked pages.1 t 3 (by decide) 0 (by decide)
  rw [pages.2 t (by cases t <;> simp),Nat.mul_div_cancel _ (by decide)]
  unfold Walk
  dsimp only
  rw [show index v 39 = 0 by unfold index; omega,show index v 30 = 0 by unfold index; omega,
    show index v 21 = 1 by unfold index; omega,show index v 12 = 0 by unfold index; omega,
    ← Nat.add_zero (root t),e0]
  have pf (n) (hn : n ≤ 3) : pfn ((root t + n)*4096 + 7) = root t + n := by
    cases t <;> simp [pfn,root] <;> omega
  simp only [expected,Nat.one_ne_zero,↓reduceIte,pf 1 (by decide),e1,pf 2 (by decide),e2,
    pf 3 (by decide),e3]
  cases t <;> cases k <;> simp [permit,pfn,root] <;> omega

/-- Check the complete 11-byte continuation (two stores and INT 129),
starting at the translated word. Physical instructions are not executed. -/
structure Continuation (b : ByteArray) (z : XSt) (pc : Nat) : Prop where
  target : destination z = some pc
  exactPC : pc = 0x200039
  bounds : 0x200000 ≤ pc ∧ pc + 11 ≤ 0x200000 + 0x1c2 ∧ pc + 11 < X86.KBASE
  rx : ∀ i < 11, ∀ k p, Walk b (z.m.cr3 / 4096) k (pc+i) p ↔ k ≠ .write ∧ p = pc+i
  bytes : ((Shim.region b).drop (pc - 0x200000)).take 11 = Exit.tail
  decoded : let code := (Shim.region b).drop (pc - 0x200000)
    Exit.decode code = some (.store 0 0,4) ∧ Exit.decode (code.drop 4) = some (.store 2 8,5) ∧
    Exit.decode (code.drop 9) = some (.interrupt 129,2)

structure Certified (b : ByteArray) (t : Tenant) (z : XSt) : Prop extends Return t z where
  cr3 : z.m.cr3 = jobCR3 b t
  slotBytes : ∀ i < 8, SlotByte b t z (z.r RSP + i) (Shim.slotPA t + i)
  code : Continuation b z 0x200039
  linked : Invoke.Decodes Invoke.program (b.extract 0x19050 (0x19050+370)).data.toList
  opcode : (b.extract 0x19050 (0x19050+370)).data.toList[369]? = some 0xc3
  retRX : ∀ k p, Walk b (z.m.cr3 / 4096) k (0x200050+369) p ↔ k ≠ .write ∧ p = 0x200050+369

private theorem pages {b t q} (h : Input b t q) : KBootPages.accept b :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h.image).1).1

set_option maxRecDepth 4096 in
theorem certify {b t q x y z n} (h : Input b t q) (bytes : Shim.check b)
    (start : Call.Start b t x) (cr : x.m.cr3 = jobCR3 b t)
    (shim : Shim.Post b t q x y) (path : XSteps Invoke.program 0 y exitPC z n) : Certified b t z := by
  obtain ⟨r,s⟩ := every_return h start shim path
  have eq := s.trans cr
  have linked := (PairedService.linked h.image).1
  refine ⟨r,eq,r.bytes (pages h) eq,?_,?_,?_,?_⟩
  · refine ⟨r.target,rfl,by decide,?_,?_,?_⟩
    · intro i hi k p
      rw [eq]; exact text_walk (pages h) t k (by omega) (by omega) p
    · rw [show Shim.region b = Shim.expected from eq_of_beq bytes]; rfl
    · rw [show Shim.region b = Shim.expected from eq_of_beq bytes]; exact ⟨rfl,rfl,rfl⟩
  · rw [linked]; simpa using Invoke.decoded
  · rw [linked]; rfl
  · intro k p
    rw [eq]; exact text_walk (pages h) t k (by decide) (by decide) p

/-- The warm witness supplies the initial TLB entries, not an assumed RET
word or target. No hypothesis on the contents of `rest` is needed. -/
theorem paired {b t q} (h : Input b t q) (bytes : Shim.check b) (rest : Nat → Nat) :
    ∃ y z n, Shim.Run (Shim.region b) 0x200002 (Call.warm b t rest) 0x200050 y 12 ∧
      XSteps Invoke.program 0 y exitPC z n ∧ Certified b t z := by
  have start := Call.warm_start b t rest
  have cr : (Call.warm b t rest).m.cr3 = jobCR3 b t := by
    have pg := pages h
    simp only [KBootPages.accept,Bool.and_eq_true,List.all_eq_true,beq_iff_eq] at pg
    exact (pg.2 t (by cases t <;> simp)).symm
  obtain ⟨y,run,p⟩ := Shim.stage h bytes start.ready start.ptr start.rsp
  have e : Entry b t q y := ⟨p.entry.hit,keep p.stable start.stack,p.stack,p.direction,
    p.arg,p.ptr,p.len,p.gas,p.fit,p.entry.payload⟩
  obtain ⟨z,n,path,_⟩ := execute h e
  exact ⟨y,z,n,run,path,certify h bytes start cr p path⟩

set_option maxRecDepth 4096 in
/-- If the paired ELF envelope check is supplied too, the fourth ELF32
program header is PT_LOAD, offset 0x19000, VA = PA = 0x200000, file and
memory lengths 0x1c2, flags RX, alignment 4096. This is separate from the
page-table proof and does not model the loader. -/
theorem Continuation.elf {b z pc} (c : Continuation b z pc) (env : Receipt.accept b) :
    (((b.extract 52 (52+160)).data.toList.drop 96).take 32 =
      [1,0,0,0, 0,0x90,1,0, 0,0,0x20,0, 0,0,0x20,0,
       0xc2,1,0,0, 0xc2,1,0,0, 5,0,0,0, 0,0x10,0,0]) ∧
    0x19000 + (pc - 0x200000) = 0x19039 ∧ pc + 11 ≤ 0x200000 + 0x1c2 := by
  have member : (52,Receipt.spans[2].2) ∈ Receipt.spans := List.getElem_mem (l := Receipt.spans) (n := 2) (by decide)
  have eq := Receipt.linked env member
  change b.extract 52 (52+160) = _ at eq
  rw [eq,c.exactPC]
  exact ⟨rfl,rfl,by decide⟩

end FormLang.Backend.X64.Guest.RetAccess
