import FormLang.Architecture.ServiceLoaderTrace
import FormLang.Architecture.ServiceModeSwitch
import FormLang.Architecture.ServiceKernelBoundary
import FormLang.Hardware.ServiceDma

/-! Physical byte boundary of the staged SERVICE pair. Each projection uses
one post-load, post-DMA RAM, not an assumed copy of the whole file. These
are conditional projections, not a continuous CPU, firmware or device run.
See docs/SERVICE-PLATFORM.md for the v1 environment contract. -/
namespace FormLang.Architecture.ServicePlatform
open Backend.X64 Backend.X64ShippedAccept Backend.X64StagedRun Backend.X64StagedPolicy
open BootByteWalk Hardware Sys.KBootPages

/-- Include both PT_LOADs for the supervisor, the linked procedures, guest
text and private arenas, and the accounting and row regions. Holes in this
reservation have no prescribed contents. -/
def reserved (p : Nat) := 0x100000 ≤ p ∧ p < 0x800000

/-- All intervening traffic must be represented, including reads. -/
def Handoff (initial ram : Bytes) :=
  ServiceDma.Traffic reserved (ServiceLoader.load staged initial) ram

variable {initial ram : Bytes}

theorem protected_private (t : Tenant) {p : Nat} (h : privateByte t p) : reserved p := by
  cases t <;> simp only [privateByte,root,reserved] at * <;> omega

/-- Read replies and write outcomes cannot distinguish changes confined to
one tenant's private bytes. Requests and effective access domains are fixed. -/
theorem dma_private (t : Tenant) (rs : List (ServiceDma.Request reserved))
    {m n : Bytes} (same : ServiceDma.AgreeOutside (privateByte t) m n) :
    (ServiceDma.run rs m).2 = (ServiceDma.run rs n).2 :=
  (ServiceDma.run_agree rs (fun p hp => same p (fun priv => hp (protected_private t priv)))).2

private theorem fixed {b : ByteArray} (ok : Receipt.accept b)
    (h : ServiceDma.Traffic reserved (ServiceLoader.load b initial) ram) :
    ServiceLoader.load b ram = ram := by
  funext a
  rw [ServiceLoader.byte ok]
  by_cases ha : reserved a
  · have keep := ServiceDma.preserved h a ha
    rw [ServiceLoader.byte ok] at keep
    by_cases a1 : 0x200000 ≤ a ∧ a < 0x2001c2
    · rw [ite_eq_left a1] at keep ⊢; exact keep.symm
    rw [ite_eq_right a1] at keep ⊢
    by_cases a2 : 0x117000 ≤ a ∧ a < 0x117c39
    · rw [ite_eq_left a2] at keep ⊢; exact keep.symm
    rw [ite_eq_right a2] at keep ⊢
    by_cases a3 : 0x101000 ≤ a ∧ a < 0x117000
    · rw [ite_eq_left a3] at keep ⊢; exact keep.symm
    rw [ite_eq_right a3] at keep ⊢
    by_cases a4 : 0x100000 ≤ a ∧ a < 0x100db4
    · rw [ite_eq_left a4] at keep ⊢; exact keep.symm
    rw [ite_eq_right a4]
  · unfold reserved at ha
    rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),
      ite_eq_right (by omega)]

/-- The four loaded spans are a fixed point. No second load is needed:
replaying the mathematical loader on the surviving bytes is the identity,
including at uninitialized addresses that DMA could have changed. -/
theorem reload (h : Handoff initial ram) : ServiceLoader.load staged ram = ram :=
  fixed staged_receipt h

theorem tables (h : Handoff initial ram) : BootCacheWalk.ByteRealizes staged (word ram) := by
  simpa only [reload h] using ServiceLoader.tables staged_receipt ram

/-- Cold CPL3 translation projection. This does not assert that the physical
CPU enters user mode with empty caches. -/
def user (b : ByteArray) (ram : Bytes) (t : Tenant) : X86.MSt :=
  { BootCacheLive.initial b t with mem := BootCacheWalk.tableWordView (word ram) }

theorem coupled {b : ByteArray} (ok : accept b) (bytes : BootCacheWalk.ByteRealizes b (word ram))
    (t : Tenant) : Coupled b t ram (user b ram t) := by
  refine ⟨view ram, ?_, ?_, ?_, rfl⟩
  · apply BootCacheLive.live_of_job ok
    · change BootCacheLive.Tables b (BootCacheWalk.tableWordView (word ram))
      exact BootCacheWalk.interpreted_table_view bytes
    · rfl
  · exact BootCacheLive.pscSound_cold (fun _ _ => rfl)
  · constructor <;> intro v e he <;> cases he

/-- Arbitrary translation-only histories, including misses, hits, A/D writes
and faults, for either tenant. This is not a claim about data instructions. -/
theorem isolated (h : Handoff initial ram) (t : Tenant) (ops : List (Nat × Bool))
    {va p : Nat} {wr : Bool} (low : va < X86.KBASE)
    (success : let z := history ops ram (user staged ram t)
               (translate z.1 z.2 va wr).1 = some p) : ¬ privateByte (peer t) p := by
  have c := (coupled staged_pages (tables h) t).history_safe ops
  exact no_cross c.model c.ready low (wr := wr) success

/-- ELF32 i386 executable, entry, and aligned Multiboot v1 magic, flags
and checksum in the first 8192 bytes. This checks the artifact, not the
identity or authenticity of the firmware or loader. -/
theorem headers : le staged 0 6 = 0x0101464c457f ∧ le staged 16 4 = 0x00030002 ∧
    le staged 24 4 = 0x100010 ∧ le staged 0x1000 4 = 0x1badb002 ∧
    le staged 0x1004 4 = 0 ∧ le staged 0x1008 4 = 0xe4524ffe := by
  simp only [stagedView.le]; decide +kernel

private theorem text (h : Handoff initial ram) {off n : Nat} (hi : off+n ≤ 0xdb4) :
    ServiceLoader.block ram (0x100000+off) n =
      (staged.extract (0x1000+off) (0x1000+off+n)).data.toList := by
  have size : 0x191c2 ≤ staged.size := by rw [stagedView.size]; decide +kernel
  refine ServiceLoader.block_eq (by omega) ?_
  intro j hj
  have eq := congrFun (reload h) (0x100000+off+j)
  rw [ServiceLoader.byte staged_receipt,ite_eq_right (by omega),ite_eq_right (by omega),
    ite_eq_right (by omega),ite_eq_left (by omega),
    show 0x1000+(0x100000+off+j-0x100000) = 0x1000+off+j by omega] at eq
  exact eq.symm

private theorem descriptor (h : Handoff initial ram) (a : Nat) (lo : 0x101000 ≤ a)
    (hi : a+8 ≤ 0x117000) : word ram a = le staged (8192+(a-0x101000)) 8 := by
  have eq := ServiceLoader.cold staged_receipt ram a lo hi
  rw [reload h] at eq
  exact eq

/-- Byte-addressed walk of the first long-mode target. Here the word
view is used only at the three checked, aligned entries. -/
theorem target (h : Handoff initial ram) :
    (walkBytes 0x100049 3 0x103000 true true false ram).1 =
      some ⟨0x100000,true,false,false,0x105000,false,0⟩ := by
  let m := BootCacheWalk.tableWordView (word ram)
  have entry0 (l : Nat) (hl : l < 4) : m ((root .a+l)*4096+0) = expected .a l 0 :=
    ((view ram _ 0 (by decide)).trans (tables h .a l hl 0 (by decide))).trans
      (checked (Bool.and_eq_true_iff.mp staged_pages).1 .a l hl 0 (by decide))
  have top : m 0x103000 = 0x104007 := entry0 0 (by decide)
  have mid : m 0x104000 = 0x105007 := entry0 1 (by decide)
  have leaf : m 0x105000 = 131 := entry0 2 (by decide)
  refine (four_levels ram 0x103000 0x100049).leaf.trans ?_
  change (X86.walk m 0x103000 0x100049).1.map byteLeaf = _
  simp only [X86.walk,X86.walkL,show X86.idx 0x100049 3 = 0 by decide,
    show X86.idx 0x100049 2 = 0 by decide,show X86.idx 0x100049 1 = 0 by decide,
    Nat.add_zero,top,mid,leaf,X86.upd,ite_eq_right (show 0x104000 ≠ 0x103000 by decide),
    ite_eq_right (show 0x105000 ≠ 0x103000 by decide),ite_eq_right (show 0x105000 ≠ 0x104000 by decide),
    show X86.nextBase 0x104007 = 0x104000 by decide,show X86.nextBase 0x105007 = 0x105000 by decide,
    show X86.psBit 0x104007 = false by decide,show X86.psBit 0x105007 = false by decide,
    show X86.psBit 131 = true by decide,Bool.false_eq_true,and_false,ite_false,ite_true,true_or,and_true]
  rfl

/-- Initial GDT contents, before an accessed-bit update. The 16-bit limit
and 32-bit base are the low six bytes of the LGDT operand. -/
structure Entry (ram : Bytes) (s : ServiceModeSwitch.Input) (t : ServiceModeSwitch.Output) : Prop where
  start : s.ip = le staged 24 4
  run : ServiceModeSwitch.run (ServiceLoader.block ram s.ip 57) s = some t
  controls : ServiceModeSwitch.Effects t
  gdtr : word ram t.gdtrSource % 2^48 = 0x1010700037
  code : word ram (0x101070+t.cs) = 0xaf9a000000ffff
  data : word ram (0x101070+16) = 0xcf92000000ffff
  mapped : (walkBytes t.ip 3 t.cr3 true true false ram).1 =
    some ⟨0x100000,true,false,false,0x105000,false,0⟩
  first : ServiceLoader.block ram t.ip 4 = [0x66,0xb8,0x10,0x00]

theorem enter (h : Handoff initial ram) {s : ServiceModeSwitch.Input} (r : ServiceModeSwitch.Ready s) :
    ∃ t, Entry ram s t := by
  have ip : s.ip = 0x100010 := by
    have a := r
    simp only [ServiceModeSwitch.Ready,ServiceModeSwitch.admitted,Bool.and_eq_true,beq_iff_eq] at a
    grind only
  have bytes : ServiceLoader.block ram 0x100010 57 =
      (staged.extract 0x1010 0x1049).data.toList := by
    rw [show 0x100010 = 0x100000 + 16 by rfl, text h (by decide),
      show 0x1000+16 = 0x1010 by rfl, show 0x1010+57 = 0x1049 by rfl]
  obtain ⟨t,run,e⟩ := ServiceModeSwitch.execute bytes r
  refine ⟨t,ip.trans headers.2.2.1.symm,by rw [ip]; exact run,e,?_,?_,?_,?_,?_⟩
  · rw [e.gdtrSource,descriptor h _ (by decide) (by decide),stagedView.le]; decide +kernel
  · rw [e.cs,descriptor h _ (by decide) (by decide),stagedView.le]; decide +kernel
  · rw [descriptor h _ (by decide) (by decide),stagedView.le]; decide +kernel
  · rw [e.ip,e.cr3]; exact target h
  · rw [e.ip,show 0x100049 = 0x100000+0x49 by rfl,text h (by decide),stagedView.extract]
    decide +kernel

end FormLang.Architecture.ServicePlatform
