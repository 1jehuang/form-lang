import FormLang.Architecture.BootRestore

/-! Byte footprints of the paired normalized frame. Slot indices increase
with byte address, not PUSH order. The restore intentionally aliases saved
words. Distinct slots, including those of different jobs, never alias.
This is address arithmetic for the modeled operations, not a byte-level
execution model or a bound on arbitrary nested interrupts. -/
namespace FormLang.Architecture.BootStackSafety
open BootInterrupt BootPair BootWrapped Backend.X64 Backend.X64.Dispatch
open Sys.KBootPages (Tenant root privateByte)
open Sys.X86Trap (St)

/-- Slot `k` starts at byte address `a`. -/
def Slot (i : Bool) (k a : Nat) : Prop := k < 22 ∧ a = frame i + 8*k

theorem layout (i : Bool) :
    token i = (root (BootTSS.tenant i) + 6)*4096 ∧
    frame i % 16 = 0 ∧ frame i + 176 = token i + 16384 ∧
    stack i + 8 = frame i ∧ stack i / 4096 = token i / 4096 + 3 := by
  cases i <;> decide

/-- Bounds are half-open. Protect the whole shared kernel text/data/IDT
region, both sets of tables, both payload pairs, the first three pages of
both job records and the entire peer stack page. The word below the frame
is reserved for CALL, with six more words below it for the wrapper. -/
structure SafeByte (i : Bool) (p : Nat) : Prop where
  inFrame : frame i ≤ p ∧ p < frame i + 176
  stackPage : p / 4096 = stack i / 4096
  low : p < X86.KBASE
  shared : 0x103000 ≤ p ∧ p < 0x200000
  tables : ∀ t, p < root t * 4096 ∨ (root t + 4)*4096 ≤ p
  payload : ∀ t, ¬ privateByte t p
  control : ∀ j, p < token j ∨ token j + 3*4096 ≤ p
  peer : p < token (!i) ∨ token (!i) + 16384 ≤ p
  calls : ∀ j, p < stack j - 48 ∨ stack j + 8 ≤ p

theorem Slot.bounds {i k a} (h : Slot i k a) :
    a % 8 = 0 ∧ frame i ≤ a ∧ a + 8 ≤ token i + 16384 := by
  obtain ⟨_,align,top,_⟩ := layout i
  unfold Slot at h
  omega

theorem Slot.byte {i k a} (h : Slot i k a) (d : Nat) (hd : d < 8) : SafeByte i (a+d) := by
  obtain ⟨_,lo,hi⟩ := h.bounds
  have range : token i + 12288 ≤ a+d ∧ a+d < token i + 16384 := by
    have top := (layout i).2.2.1
    omega
  constructor
  · have top := (layout i).2.2.1
    omega
  · rw [(layout i).2.2.2.2]
    cases i <;> simp [token] at range ⊢ <;> omega
  · cases i <;> simp [token,X86.KBASE] at range ⊢ <;> omega
  · cases i <;> simp [token] at range <;> omega
  · intro t; cases t <;> cases i <;> simp [root,token] at range ⊢ <;> omega
  · intro t; cases t <;> cases i <;> simp [privateByte,root,token] at range ⊢ <;> omega
  · intro j; cases j <;> cases i <;> simp [token] at range ⊢ <;> omega
  · cases i <;> simp [token] at range ⊢ <;> omega
  · intro j
    have gap : frame i + 176 ≤ stack j - 48 ∨ stack j + 8 ≤ frame i := by
      cases i <;> cases j <;> decide
    have top := (layout i).2.2.1
    omega

theorem disjoint {i j k l a b} (ha : Slot i k a) (hb : Slot j l b)
    (different : i ≠ j ∨ k ≠ l) : a+8 ≤ b ∨ b+8 ≤ a := by
  by_cases eq : i = j
  · subst j; have ne := different.resolve_left (fun ne => ne rfl)
    unfold Slot at ha hb; omega
  · have peer : j = !i := by cases i <;> cases j <;> simp_all
    subst j
    have sep := (ha.byte 0 (by decide)).peer
    have endSep := (ha.byte 7 (by decide)).peer
    have hb' := hb.bounds
    have top := (layout (!i)).2.2.1
    omega

/-- Identity hits extend to every byte, including the seven bytes beyond
SS's start address. The admitted warmup supplies these hits for both jobs. -/
theorem Slot.hits {i k a} (h : Slot i k a) {m} {w} (hit : Low.Hit m (stack i) w)
    (d : Nat) (hd : d < 8) : Low.Hit m (a+d) w :=
  same_page hit (h.byte d hd).low (h.byte d hd).stackPage

theorem linked_hits {b : ByteArray} (cert : PairedImage.accept b = true)
    {i k a} (h : Slot i k a) (w : Bool) (d : Nat) (hd : d < 8) :
    Low.Hit (BootImageEntry.prepare b).m (a+d) w :=
  h.hits ((BootImageEntry.admitted cert).2.2 i w) d hd

theorem no_user_walk {b : ByteArray} (cert : PairedImage.accept b = true)
    {i k a} (h : Slot i k a) (d : Nat) (hd : d < 8) (t : Tenant) (op v) :
    ¬ Sys.KBootPages.Walk b (Sys.KBootPages.jobCR3 b t / 4096) op v (a+d) := by
  have admitted := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp cert).1).1
  have check := (Bool.and_eq_true_iff.mp admitted).1
  simp only [Sys.KBootPages.accept,Bool.and_eq_true,List.all_eq_true,beq_iff_eq] at admitted
  rw [admitted.2 t (by cases t <;> simp), Nat.mul_div_cancel _ (by decide)]
  intro walk
  have safe := h.byte d hd
  rcases Sys.KBootPages.confinement check t op v _ walk with code | data
  · exact Nat.not_le.mpr safe.shared.2 code.1
  · exact safe.payload t data.1

/-- From the admitted resume bytes and TSS write/readback, hardware stores
IP through SS at slots 17..21, then the stub pushes error and vector. -/
theorem linked_entry {b : ByteArray} (cert : PairedImage.accept b = true) (i : Bool)
    (bytes : Nat → UInt8) (u : St) :
    ∃ r, BootTSS.resumeAt b (token i) = some r ∧
      let top := (BootTSS.fromBytes (BootTSS.writeStack bytes 0x1010c0 r) 0x1010c0 u).rsp0
      r.restore = frame i ∧ 8*top = frame i + 176 ∧ 22 ≤ top ∧
      (∀ j, j < 5 → Slot i (17+j) (8*(top-5+j))) ∧
      Slot i 16 (8*(top-5-1)) ∧ Slot i 15 (8*(top-5-1-1)) := by
  have run := BootTSS.selected cert i
  obtain ⟨readback,top,restore,_⟩ := BootTSS.resume_stack cert i bytes u run
  refine ⟨_,run,?_⟩
  rw [readback]
  have endFrame := (layout i).2.2.1
  dsimp only
  refine ⟨restore,by omega,by omega,?_,?_,?_⟩ <;> unfold Slot <;> intros <;> omega

/-- The normalized incoming stack words and their post-save offsets. -/
theorem normalized {x i} (entry : Incoming x i) (j : Nat) (hj : j < 7) :
    Slot i (15+j) (x.r RSP + 8*j) ∧
    Slot i (15+j) ((save x).r RSP + 120 + 8*j) ∧
    (save x).m.mem ((save x).r RSP + 120 + 8*j) = x.m.mem (x.r RSP + 8*j) := by
  have saved := save_correct entry
  rw [saved.sp]
  refine ⟨?_,?_,saved.fields _⟩ <;> unfold Slot <;> have := entry.sp <;> omega

/-- CS guard, route, budget classification and continuation checks, including
classification after a synchronous trace hook. -/
theorem handler_reads {x i} (entry : Incoming x i) (trace : Hook) :
    let y := save x
    let a := y.set 3 (y.m.mem current)
    let z := if route a = .timer then a else trace.run a
    Slot i 18 (x.r RSP+24) ∧ Slot i 15 (a.r RSP+120) ∧
    Slot i 15 (z.r RSP+120) ∧ Slot i 17 (z.r RSP+136) ∧
    Slot i 20 (z.r RSP+160) ∧ Slot i 21 (z.r RSP+168) := by
  have saved := save_correct entry
  generalize save x = y at saved ⊢
  intro _ a z
  have sp : a.r RSP = frame i := saved.sp
  have post : z.r RSP = frame i := (classify_saved saved trace).1.sp
  rw [entry.sp,sp,post]
  unfold Slot
  omega

/-- Each actual GPR push and its reverse-order pop name the same slot. -/
theorem push_pop {x i} (entry : Incoming x i) (s : St) (j : Nat) (hj : j < regs.length) :
    let v := BootRestore.view (save x) i s
    Slot i (14-j) (x.r RSP - 8*(j+1)) ∧
    8*(v.rsp + regs.length - 1 - j) = x.r RSP - 8*(j+1) ∧
    (save x).m.mem (x.r RSP - 8*(j+1)) = x.r regs[j] := by
  have stored := (save_correct entry).pushed j hj
  have align := (layout i).2.1
  have len : regs.length = 15 := rfl
  have bound : j < 15 := hj
  dsimp only [BootRestore.view]
  rw [entry.sp]
  exact ⟨by unfold Slot; omega,by omega,stored⟩

/-- The exact index condition of BootRestore.Retained: POPs, then
IRETQ after skipping vector and error. No other slot is required. -/
theorem restore_slots (i : Bool) (z : XSt) (s : St) (k : Nat)
    (hk : k < 15 ∨ (17 ≤ k ∧ k < 22)) :
    let a := 8*((BootRestore.view z i s).rsp+k)
    Slot i k a ∧ (a+8 ≤ frame i+120 ∨ frame i+136 ≤ a) := by
  have align := (layout i).2.1
  dsimp only [BootRestore.view,Slot]
  omega

end FormLang.Architecture.BootStackSafety
