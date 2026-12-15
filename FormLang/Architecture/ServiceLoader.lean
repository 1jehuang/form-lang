import FormLang.Backend.X64StagedRun

/-! SERVICE's fixed ELF32 envelope. Receipt checks the header location, stride,
count, and contents. Decode the five entries and perform the physical byte
writes in order, starting with arbitrary RAM. This models segment loading,
not firmware execution, entry to long mode or cache preparation. -/
namespace FormLang.Architecture.ServiceLoader
open Backend.X64 BootByteWalk BootInterrupt
open Sys.KBootPages (le)

private structure Segment where
  off : Nat
  pa : Nat
  filesz : Nat
  memsz : Nat
  deriving DecidableEq

private def decode (table : ByteArray) (i : Nat) : Option Segment :=
  let p := 32*i
  if le table p 4 = 1 then
    some ⟨le table (p+4) 4,le table (p+12) 4,le table (p+16) 4,le table (p+20) 4⟩
  else none

private def segments (b : ByteArray) :=
  (List.range 5).filterMap (decode (b.extract 52 (52+160)))

set_option maxRecDepth 4096 in
private theorem decoded {b} (ok : Receipt.accept b) : segments b =
    [⟨0x1000,0x100000,0xdb4,0xdb4⟩,⟨0x2000,0x101000,0x16000,0x16000⟩,
     ⟨0x18000,0x117000,0xc39,0xc39⟩,⟨0x19000,0x200000,0x1c2,0x1c2⟩] := by
  have member : (52,Receipt.spans[2].2) ∈ Receipt.spans :=
    List.getElem_mem (l := Receipt.spans) (n := 2) (by decide)
  have eq := Receipt.linked ok member
  change b.extract 52 (52+160) = _ at eq
  rw [segments,eq]; decide +kernel

private def put (m : Bytes) (p : Nat) (v : UInt8) : Bytes := fun a => if a = p then v else m a

private def copy (m : Bytes) (pa : Nat) (src : Bytes) : Nat → Bytes
  | 0 => m
  | n+1 => put (copy m pa src n) (pa+n) (src n)

private def install (b : ByteArray) (m : Bytes) (s : Segment) :=
  copy m s.pa (fun j => if j < s.filesz then b[s.off+j]?.getD 0 else 0) s.memsz

/-- Physical PT_LOAD writes. Only specified for the checked SERVICE layout. -/
def load (b : ByteArray) (ram : Bytes) : Bytes := (segments b).foldl (install b) ram

private theorem copied (m : Bytes) (pa : Nat) (src : Bytes) (n a : Nat) :
    copy m pa src n a = if pa ≤ a ∧ a < pa+n then src (a-pa) else m a := by
  induction n with
  | zero => rw [copy,ite_eq_right (by omega)]
  | succ n ih =>
    rw [copy,put,ih]
    by_cases eq : a = pa+n
    · subst a; simp
    · simp only [ite_eq_right eq,show (pa ≤ a ∧ a < pa+(n+1)) ↔ (pa ≤ a ∧ a < pa+n) by omega]

private theorem installed (b : ByteArray) (m : Bytes) (off pa n a : Nat) :
    install b m ⟨off,pa,n,n⟩ a =
      if pa ≤ a ∧ a < pa+n then b[off+(a-pa)]?.getD 0 else m a := by
  simp only [install,copied]
  split
  · rw [ite_eq_left (by omega)]
  · rfl

/-- Complete load map including holes and bytes outside the ELF. Every
source index selected here is in bounds by the Receipt size check. -/
theorem byte {b} (ok : Receipt.accept b) (ram : Bytes) (a : Nat) :
    load b ram a =
      if 0x200000 ≤ a ∧ a < 0x2001c2 then b[0x19000+(a-0x200000)]?.getD 0
      else if 0x117000 ≤ a ∧ a < 0x117c39 then b[0x18000+(a-0x117000)]?.getD 0
      else if 0x101000 ≤ a ∧ a < 0x117000 then b[0x2000+(a-0x101000)]?.getD 0
      else if 0x100000 ≤ a ∧ a < 0x100db4 then b[0x1000+(a-0x100000)]?.getD 0
      else ram a := by
  simp only [load,decoded ok,List.foldl_cons,List.foldl_nil,installed]

/-- Agreement with the cold image oracle is local, never global. In particular
an unaligned word straddling a segment boundary is not covered. -/
theorem cold {b} (ok : Receipt.accept b) (ram : Bytes) (a : Nat)
    (lo : 0x101000 ≤ a) (hi : a+8 ≤ 0x117000) :
    word (load b ram) a = (BootImageEntry.cold b).mem a := by
  suffices ∀ n a, 0x101000 ≤ a → a+n ≤ 0x117000 →
      readLE (load b ram) a n = le b (8192+(a-0x101000)) n from this 8 a lo hi
  intro n
  induction n with
  | zero => intros; rfl
  | succ n ih =>
    intro p hp h
    rw [readLE,Sys.KBootPages.le,ih _ (by omega) (by omega),byte ok,
      ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_left (by omega),
      show 8192+(p+1-0x101000) = 8192+(p-0x101000)+1 by omega]

theorem tables {b} (ok : Receipt.accept b) (ram : Bytes) :
    BootCacheWalk.ByteRealizes b (word (load b ram)) := by
  intro t l hl i hi
  rw [cold ok]
  · exact BootCacheWalk.byteImageMem_realizes b t l hl i hi
  all_goals cases t <;> simp only [Sys.KBootPages.root] <;> omega

/-- Only the memory field of this projection is used by `BootRestore.view`. -/
def state (b : ByteArray) (ram : Bytes) : XSt :=
  let x := ServiceStart.kernel b
  {x with m := {x.m with mem := word (load b ram)}}

theorem retained {b} (ok : Receipt.accept b) (ram : Bytes) (i : Bool) :
    BootRestore.Retained i (BootExitContext.user b i) (state b ram) := by
  intro k hk
  have bounds : 0x101000 ≤ frame i ∧ frame i + 176 ≤ 0x117000 := by cases i <;> decide
  exact cold ok ram _ (by omega) (by omega)

theorem restore {b i} (valid : ServiceCertificate.accept b) (frames : ServiceStart.frameCheck b i)
    (ram : Bytes) (scratch : Sys.X86Trap.St) :
    ∃ u, BootRestore.execute b (BootRestore.view (state b ram) i scratch) = some u ∧
      ServiceStart.Initial i u :=
  ServiceStart.restore valid frames (retained (ServiceCertificate.gate valid).2 ram i) scratch

def block (m : Bytes) (pa n : Nat) := List.ofFn fun j : Fin n => m (pa+j.val)

/-- Relate a physical block to an in-bounds slice of its source artifact. -/
theorem block_eq {b : ByteArray} {m : Bytes} {pa off n : Nat}
    (size : off+n ≤ b.size) (bytes : ∀ j, j < n → m (pa+j) = b[off+j]?.getD 0) :
    block m pa n = (b.extract off (off+n)).data.toList := by
  apply List.ext_getElem
  · simp only [block,List.length_ofFn,Array.length_toList]
    change n = (b.extract off (off+n)).size
    rw [ByteArray.size_extract]; omega
  · intro j hj h
    simp only [block,List.length_ofFn] at hj
    simp only [block,List.getElem_ofFn,Array.getElem_toList,bytes j hj,getElem?_pos b (off+j) (by omega)]
    exact (ByteArray.getElem_extract (show j < (b.extract off (off+n)).size from h)).symm

open Guest

private theorem size_of_receipt {b} (ok : Receipt.accept b) : 0x191c2 ≤ b.size := by
  simp only [Receipt.accept,Bool.and_eq_true,decide_eq_true_eq] at ok
  exact ok.1

/-- The instruction slice used by `BootRestore.execute` and the first guest
fetch are both backed by the same RAM as the two initial stacks. -/
theorem code {b} (ok : Receipt.accept b) (ram : Bytes) :
    block (load b ram) 0x10035c 39 = (b.extract 0x135c 0x1383).data.toList ∧
    block (load b ram) 0x200000 80 = Shim.region b := by
  have size := size_of_receipt ok
  constructor
  · refine block_eq (off := 0x135c) (by omega) ?_
    intro j hj
    rw [byte ok,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),
      ite_eq_left (by omega),show 0x1000+(0x10035c+j-0x100000) = 0x135c+j by omega]
  · rw [Shim.region,show 0x19050 = 0x19000+80 by rfl]
    refine block_eq (off := 0x19000) (by omega) ?_
    intro j hj
    rw [byte ok,ite_eq_left (by omega),Nat.add_sub_cancel_left]

open Backend.X64ShippedAccept Backend.X64StagedRun

/-- For the actual staged ELF neither the segment map nor initial frame
contents are premises. Each job is restored separately from fresh load RAM. -/
theorem staged_restore (ram : Bytes) (i : Bool) (scratch : Sys.X86Trap.St) :
    ∃ u, BootRestore.execute staged (BootRestore.view (state staged ram) i scratch) = some u ∧
      ServiceStart.Initial i u ∧
      block (load staged ram) 0x10035c 39 = PairedImage.restoreBytes.data.toList ∧
      Shim.fetch (block (load staged ram) 0x200000 80) u.rip = some (.int 128,2) := by
  obtain ⟨valid,shim,_⟩ := ServicePolicy.admission_iff.mp (ServiceCapstone.accepted admission).1
  obtain ⟨paired,env⟩ := ServiceCertificate.gate valid
  obtain ⟨u,path,h⟩ := restore valid (frames i) ram scratch
  obtain ⟨text,guest⟩ := code env ram
  refine ⟨u,path,h,?_,?_⟩
  · rw [text,PairedImage.restore_site paired]
  · rw [guest,h.pc]; exact (Shim.targets shim).1

end FormLang.Architecture.ServiceLoader
