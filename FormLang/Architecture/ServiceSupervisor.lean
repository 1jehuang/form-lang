import FormLang.Backend.X64SetupCheck
import FormLang.Architecture.BootByteWalk

/-! Static supervisor fetch on the staged service image. Both low PT_LOADs
have the same file bias. The second contains serial code despite its ELF RW
flags: the checked supervisor huge page is executable, not W^X. Walk from
either job CR3 with fresh image bytes, including the walk's own A writes.
No claim about reachability, stale caches, or subsequent code modification. -/
namespace FormLang.Architecture.ServiceSupervisor
open Backend.X64 Sys.KBootPages BootByteWalk

/-- File-backed view on the low segments. Only consulted on linked code and
at the three table words. -/
def image (b : ByteArray) : Bytes := fun a => (b[a - 0xff000]?).getD 0

private theorem read (b : ByteArray) (a n : Nat) (lo : 0xff000 ≤ a) :
    readLE (image b) a n = Sys.KBootPages.le b (a - 0xff000) n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    rw [readLE,Sys.KBootPages.le,ih _ (by omega),show a + 1 - 0xff000 = a - 0xff000 + 1 by omega]
    rfl

private theorem above (m : Bytes) (a p n : Nat) (lt : p < a) :
    readLE (access m p) a n = readLE m a n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    rw [readLE,readLE.eq_2 m a n,ih _ (by omega)]
    simp [access,mark,show a ≠ p by omega]

private def base (t : Tenant) := root t * 4096
def postRam (m : Bytes) (t : Tenant) : Bytes :=
  access (access (access m (base t)) (base t + 4096)) (base t + 8192)

private def post (b : ByteArray) (t : Tenant) := postRam (image b) t

open X86.Ni in
/-- Low walks tolerate arbitrary accessed and dirty bits in the three table words. -/
theorem walk_same {m : Bytes} (t : Tenant) (v : Nat) (lo : v < 2^21)
    (tab : ∀ l : Nat, l < 3 → X86.Ni.Same (word m (root t * 4096 + 4096*l)) (expected t l 0)) :
    walkBytes v 3 (root t * 4096) true true false m =
      (some ⟨v/4096*4096,true,false,false,root t * 4096+8192,false,0⟩,3,postRam m t) := by
  have a : X86.Ni.Same (word m (base t)) (expected t 0 0) := by
    simpa only [base,Nat.mul_zero,Nat.add_zero] using tab 0 (by decide)
  have c : X86.Ni.Same (word (access m (base t)) (base t+4096)) (expected t 1 0) := by
    rw [word,above _ _ _ _ (by omega)]; exact tab 1 (by decide)
  have d : X86.Ni.Same (word (access (access m (base t)) (base t+4096)) (base t+8192)) 131 := by
    rw [word,above _ _ _ _ (by omega),above _ _ _ _ (by omega)]; exact tab 2 (by decide)
  have i3 : X86.idx v 3 = 0 := by unfold X86.idx; omega
  have i2 : X86.idx v 2 = 0 := by unfold X86.idx; omega
  have i1 : X86.idx v 1 = 0 := by unfold X86.idx; omega
  have frame : word (access (access m (base t)) (base t+4096)) (base t+8192) % 2^52 /
      2^(12+9*(0+1)) = 0 := (X86.Ni.same_big d 16384).trans (by decide)
  change walkBytes v 3 (base t) _ _ _ _ = _
  simp only [walkBytes,i3,i2,i1,Nat.mul_zero,Nat.add_zero,frame,
    same_present a,same_w a,same_u a,same_xd a,same_nb a,
    same_present c,same_w c,same_u c,same_xd c,same_nb c,same_ps c,
    same_present d,same_w d,same_u d,same_xd d,same_ps d,same_pk d,same_g d,
    show X86.nextBase (expected t 0 0) = base t+4096 by cases t <;> decide,
    show X86.nextBase (expected t 1 0) = base t+8192 by cases t <;> decide,
    Nat.mod_eq_of_lt lo,Nat.zero_mul,Nat.zero_add]
  cases t <;> rfl

/-- Only the three initial table words constrain RAM for a low address. -/
theorem walk_ram {m : Bytes} (t : Tenant) (v : Nat) (lo : v < 2^21)
    (tab : ∀ l : Nat, l < 3 → word m (root t * 4096 + 4096*l) = expected t l 0) :
    walkBytes v 3 (root t * 4096) true true false m =
      (some ⟨v/4096*4096,true,false,false,root t * 4096+8192,false,0⟩,3,postRam m t) := by
  apply walk_same t v lo
  intro l hl
  rw [tab l hl]
  exact X86.Ni.Same.refl _

theorem walk {b : ByteArray} (ok : accept b) (t : Tenant) (v : Nat) (lo : v < 2^21) :
    walkBytes v 3 (jobCR3 b t) true true false (image b) =
      (some ⟨v/4096*4096,true,false,false,base t+8192,false,0⟩,3,post b t) := by
  simp only [accept,Bool.and_eq_true,List.all_eq_true,beq_iff_eq] at ok
  rw [ok.2 t (by cases t <;> simp)]
  have tab (l : Nat) (hl : l < 3) :
      word (image b) (base t + 4096*l) = expected t l 0 := by
    rw [word,read,← checked ok.1 t l (by omega) 0 (by decide)]
    · unfold entry; apply congrArg (fun x => Sys.KBootPages.le b x 8); unfold base; cases t <;> simp only [root] <;> omega
    · unfold base; cases t <;> simp only [root] <;> omega
  exact walk_ram t v lo tab

/-- Both roots, including the one used by `BootExitSetup.warm`. The fetched
byte is read from physical memory *after* the three access-bit updates. -/
def Fetch (b : ByteArray) (v : Nat) (byte : UInt8) : Prop :=
  ∀ t : Tenant, ∃ L : X86.Leaf, ∃ m : Bytes,
    walkBytes v 3 (jobCR3 b t) true true false (image b) = (some L,3,m) ∧
    L.frame + v % 4096 = v ∧ m (L.frame + v % 4096) = byte ∧
    ∀ s : X86.MSt, X86.fetchAllowed s L.u L.nx = decide (s.cpl ≠ 3)

/-- First PT_LOAD and the serial portion of the second, excluding the ELF hole. -/
def InCode (a n : Nat) : Prop :=
  (0x1000 ≤ a ∧ a+n ≤ 0x1db4) ∨ (0x2000 ≤ a ∧ a+n ≤ 0x206b)

structure Block (b : ByteArray) (off : Nat) (text : ByteArray) : Prop where
  range : InCode off text.size
  linked : b.extract off (off + text.size) = text
  fetch : ∀ j (hj : j < text.size), Fetch b (0xff000 + off + j) text[j]

theorem block {b : ByteArray} (ok : accept b) {a : Nat} {text : ByteArray}
    (range : InCode a text.size) (linked : b.extract a (a + text.size) = text) :
    Block b a text := by
  refine ⟨range,linked,?_⟩
  intro j hj t
  unfold InCode at range
  let v := 0xff000 + a + j
  have hi : v < base t ∧ v < 2^21 := by
    have min : 0x103000 ≤ base t := by cases t <;> decide
    unfold v; omega
  refine ⟨_,_,walk ok t v hi.2,?_,?_,?_⟩
  · change v/4096*4096 + v%4096 = v; omega
  · change post b t (v/4096*4096 + v%4096) = text[j]
    rw [show v/4096*4096 + v%4096 = v by omega]
    simp only [post,postRam,access,mark,ite_eq_right (show v ≠ base t+8192 by omega),
      ite_eq_right (show v ≠ base t+4096 by omega),ite_eq_right (show v ≠ base t by omega),
      image,show v - 0xff000 = a+j by unfold v; omega]
    have h : j < (b.extract a (a + text.size)).size := by rw [linked]; exact hj
    rw [getElem?_pos b _ (ByteArray.getElem_extract_aux h),← ByteArray.getElem_extract h]
    simp only [Option.getD_some,linked]
  · intro s; simp [X86.fetchAllowed]

theorem Block.warm {b a text} (h : Block b a text) (i : Bool) (j : Nat) (hj : j < text.size) :
    let s := (BootExitSetup.warm b i).m
    let v := 0xff000 + a + j
    ∃ L : X86.Leaf, ∃ m : Bytes,
      walkBytes v 3 s.cr3 true true false (image b) = (some L,3,m) ∧
      L.frame + v % 4096 = v ∧ m v = text[j] ∧ X86.fetchAllowed s L.u L.nx := by
  obtain ⟨L,m,w,pa,byte,perm⟩ := h.fetch j hj (ServiceHandoff.jobId i)
  rw [pa] at byte
  exact ⟨L,m,w,pa,byte,(perm _).trans rfl⟩

open PairedImage

/-- Linked inventory for the staged path, not the skipped quota hook.
Only the setup callee needs a separate byte check. -/
structure Coverage (b : ByteArray) : Prop where
  first : Block b 0x111b firstJob
  irq : Block b 0x1223 interruptBytes
  call : Block b 0x1310 callBytes
  resume : Block b 0x1337 resumeSetup
  restore : Block b 0x135c restoreBytes
  trace : Block b 0x1383 ⟨Receipt.traceBytes.toArray⟩
  dispatch : Block b 0x1640 ⟨Dispatch.expected.toArray⟩
  reset : Block b 0x1cb0 ⟨Scrub.resetBytes.toArray⟩
  hex : Block b 0x2010 ⟨Receipt.hexBytes.toArray⟩
  putc : Block b 0x2031 ⟨Receipt.putcBytes.toArray⟩
  finish : Block b 0x2044 ⟨Receipt.finishBytes.toArray⟩
  setup : BootExitToReset.SetupBytes b → Block b 0x150b ⟨Backend.X64SetupCheck.expected.toArray⟩

private theorem serial {b off bs} (ok : Sys.KBootPages.accept b) (r : Receipt.accept b)
    (mem : (off,bs) ∈ Receipt.spans) (range : InCode off bs.length) :
    Block b off ⟨bs.toArray⟩ := by
  have size : (ByteArray.mk bs.toArray).size = bs.length := by simp [ByteArray.size]
  apply block ok <;> rw [size]
  · exact range
  · exact Receipt.linked r mem

set_option maxRecDepth 4096 in
theorem certified {b uart} (ok : ServiceCapstone.check b = some uart) : Coverage b := by
  obtain ⟨p,r⟩ := ServiceCertificate.gate (ServicePolicy.admission_iff.mp (ServiceCapstone.accepted ok).1).1
  have pages := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp p).1).1
  obtain ⟨_,_,_,first,resume⟩ := task_sites p
  obtain ⟨site,fn⟩ := dispatch_site p
  obtain ⟨_,_,_,tr,hx,pt,fnsh⟩ := Receipt.boundaries
  refine ⟨block pages ?_ first,block pages ?_ (interrupt_site p),block pages ?_ site,
    block pages ?_ resume,block pages ?_ (restore_site p),?_,block pages ?_ fn,
    block pages ?_ (Scrub.Low.linked p .a (BootImageEntry.prepare b)).1,?_,?_,?_,?_⟩
  all_goals try (unfold InCode; decide +kernel)
  · apply serial pages r
    · unfold Receipt.spans; iterate 5 apply List.Mem.tail
      exact .head _
    · unfold InCode; omega
  · apply serial pages r
    · unfold Receipt.spans; iterate 7 apply List.Mem.tail
      exact .head _
    · unfold InCode; omega
  · apply serial pages r
    · unfold Receipt.spans; iterate 8 apply List.Mem.tail
      exact .head _
    · unfold InCode; omega
  · apply serial pages r
    · unfold Receipt.spans; iterate 9 apply List.Mem.tail
      exact .head _
    · unfold InCode; omega
  · intro setup
    apply block pages (by unfold InCode; decide)
    have eq := congrArg List.toArray setup
    simp only [BootSerialAccess.span,Array.toArray_toList] at eq
    exact congrArg ByteArray.mk eq

end FormLang.Architecture.ServiceSupervisor
