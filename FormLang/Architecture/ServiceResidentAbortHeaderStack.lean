import FormLang.Architecture.ServiceResidentAbortHeaderWrite
import FormLang.Architecture.ServiceResidentAbortHeaderSites
import FormLang.Architecture.ServiceResidentExit

/-! Before the nonce has arrived the linked failure path does not allocate a
frame. The mask adds 0x88 bytes. Only the account and READY loops have a
saved RBP. The other five spills occur *after* READY, so the online common
return cannot justify a failed startup. Project the linked stack, bank and
callee words here, not volatile scratch registers, flags or C reachability. -/
namespace FormLang.Architecture.ServiceResident.Abort.Early
open Backend.X64 Sys.KResident ServiceResidentWitnessElf
open ServicePilotLiveDecode (bytes)
open ServiceResidentWipe (wipe)

variable {ram : BootByteWalk.Bytes} {h : Header} {x y : XSt}

/-- At the controller CALL take the same 64-bit view of caller registers
as the successful prologue. The ring is installed before the greeting. -/
def entry (x : XSt) : XSt :=
  let w := { x with m := { x.m with reg := fun q => x.r q % W64, mem := Return.callMem x } }
  Scheduler.install (w.set RSP (x.r RSP - 8))

def reserve (w : XSt) (n : Nat) : XSt :=
  if n < 15 then w else
    let u := w.set RSP (w.r RSP - 0x88)
    if n < 17 then u else u.setM (u.r RSP + 0x60) (w.r 5)

/-- The inputs already received occupy disjoint cells from both saved words.
The receive count saturates at the complete header during READY. -/
def stage (x : XSt) (h : Header) (n : Nat) :=
  HeaderWrite.receive (reserve (entry x) n) h (n-7)

/-- State immediately before the projected near RET. Both paths through
an RBP reload use the same slot. -/
def unwind (z : XSt) (n : Nat) : XSt :=
  if n < 15 then z.set 0 0 else
    let u := if n < 17 then z else z.set 5 (z.m.mem (z.r RSP + 0x60))
    let w := (u.set 1 0).set RSP (u.r RSP + 0x88)
    w.set 0 (w.r 1)

def returned (z : XSt) := z.set RSP (z.r RSP + 8)

structure Frame (x z : XSt) : Prop where
  sp : z.r RSP = 0x11b018
  pc : z.m.mem (z.r RSP) = 0x1003da
  eax : z.r 0 = 0
  caller : Callee x (returned z)
  same : wipe resident (bytes (returned z)) = wipe resident (bytes x)

private theorem memory (armed : Startup.Armed ram x)
    (bound : ∀ p ∈ h.accounts, p.1 < 16) (n rx : Nat) :
    let w := entry x
    let z := HeaderWrite.receive (reserve (entry x) n) h rx
    w.r RSP = 0x11b018 ∧ z.m.mem 0x11b018 = 0x1003da ∧
    (17 ≤ n → z.m.mem 0x11aff0 = w.r 5) ∧
    wipe resident (bytes z) = wipe resident (bytes x) := by
  have call := Return.call armed.stack
  have sp : (entry x).r RSP = 0x11b018 := by
    rw [entry,Scheduler.install_regs,set_r,ite_eq_left rfl,armed.stack]
  obtain ⟨_,fr⟩ := HeaderWrite.frame_bounded bound (reserve (entry x) n) rx
  have off (a : Nat) (away : a ≠ 0x11aff0) :
      (reserve (entry x) n).m.mem a = (entry x).m.mem a := by
    simp only [reserve,set_r,ite_true,sp]
    split
    · rfl
    · split
      · rfl
      · exact ite_eq_right away
  dsimp only
  refine ⟨sp,?_,?_,?_⟩
  · rw [fr _ (by decide) (by decide) (by decide),off _ (by decide),entry,
      Scheduler.install_frame _ _ (by unfold Scheduler.GP; decide)]
    exact call.2.2.1
  · intro after
    rw [fr _ (by decide) (by decide) (by decide),reserve,ite_eq_right (by omega)]
    simp only [set_r,ite_true,sp,ite_eq_right (show ¬ n < 17 by omega)]
    rw [setM_mem,X86.upd,ite_eq_left (by decide)]
  · funext a
    rw [ServiceResidentWipe.exact Return.wipeCode,ServiceResidentWipe.exact Return.wipeCode]
    split
    · rfl
    · next notWritten =>
      unfold ServiceResidentWipe.Written ServiceResidentWipe.Scanned at notWritten
      have low : cell a < 0x111000 ∨ 0x11e000 ≤ cell a := by unfold cell; omega
      have gp : ¬ Scheduler.GP (cell a) := by unfold Scheduler.GP cell; omega
      have eq : (HeaderWrite.receive (reserve (entry x) n) h rx).m.mem (cell a) = x.m.mem (cell a) := by
        rw [fr _ (by omega) (by omega) (by omega),off _ (by omega),entry,Scheduler.install_frame _ _ gp]
        exact call.2.2.2 _ (by omega)
      simp only [bytes,Scrub.Low.byte,eq]

private theorem registers {w z : XSt} {n : Nat} (sp : w.r RSP = 0x11b018)
  (regs : z.r = (reserve w n).r) (slot : 17 ≤ n → z.m.mem 0x11aff0 = w.r 5) :
    (unwind z n).r RSP = 0x11b018 ∧ (unwind z n).r 0 = 0 ∧
    ∀ q, q ≠ RSP → q ≠ 0 → q ≠ 1 → (unwind z n).r q = w.r q := by
  by_cases short : n < 15
  · rw [unwind,ite_eq_left short]
    rw [reserve,ite_eq_left short] at regs
    refine ⟨?_,rfl,?_⟩
    · rw [set_r,ite_eq_right (by decide),regs,sp]
    · intro q _ nz _; rw [set_r,ite_eq_right nz,regs]
  · by_cases mask : n < 17
    · simp only [unwind,regs,reserve,short,mask,↓reduceIte,set_r,sp]
      refine ⟨rfl,rfl,?_⟩
      intro q ns nz no; simp [ns,nz,no]
    · have saved := slot (by omega)
      simp only [unwind,regs,reserve,short,mask,↓reduceIte,setM_r,set_r,sp]
      refine ⟨rfl,rfl,?_⟩
      intro q ns nz no
      by_cases five : q = 5
      · subst q; exact saved
      · simp [ns,nz,no,five]

/-- The projected stack stage is independent of RX, including a rejected nonce before allocation. -/
theorem frame_at (armed : Startup.Armed ram x)
    (bound : ∀ p ∈ h.accounts, p.1 < 16) (n rx : Nat) :
    Frame x (unwind (HeaderWrite.receive (reserve (entry x) n) h rx) n) := by
  obtain ⟨sp,ra,slot,same⟩ := memory armed bound n rx
  generalize hz : HeaderWrite.receive (reserve (entry x) n) h rx = z at ra slot same ⊢
  have regs : z.r = (reserve (entry x) n).r := by
    rw [← hz]; exact (HeaderWrite.frame_bounded bound _ _).1
  have words (q : Nat) (ne : q ≠ RSP) : (entry x).r q = x.r q % W64 := by
    rw [entry,Scheduler.install_regs,set_r,ite_eq_right ne]; rfl
  obtain ⟨top,eax,rest⟩ := registers sp regs slot
  have callee (q : Nat) (ns : q ≠ RSP) (nz : q ≠ 0) (no : q ≠ 1) :
      (returned (unwind z n)).r q = x.r q % W64 := by
    rw [returned,set_r,ite_eq_right ns,rest q ns nz no,words q ns]
  have mem : (unwind z n).m.mem = z.m.mem := by unfold unwind; split <;> first | rfl | (split <;> rfl)
  refine ⟨top,by rw [top,mem,ra],eax,?_,?_⟩
  · constructor
    · rw [returned,set_r,ite_eq_left rfl,top]
    all_goals apply callee <;> decide
  · have eq : bytes (returned (unwind z n)) = bytes z := by
      funext a
      change bytes (unwind z n) a = bytes z a
      simp only [bytes,Scrub.Low.byte,mem]
    rw [eq,same]

theorem frame_bounded (armed : Startup.Armed ram x)
    (bound : ∀ p ∈ h.accounts, p.1 < 16) (n : Nat) :
    Frame x (unwind (stage x h n) n) := by
  exact frame_at armed bound n (n-7)

theorem frame (armed : Startup.Armed ram x) (ok : h.Valid) (n : Nat) :
    Frame x (unwind (stage x h n) n) := by
  exact frame_bounded armed (HeaderWrite.bound_of_valid ok) n

#print axioms frame
end FormLang.Architecture.ServiceResident.Abort.Early
