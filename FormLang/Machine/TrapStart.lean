import FormLang.Machine.BootTables
import FormLang.Machine.TrapReturn
import FormLang.Machine.Proc

namespace FormLang.Machine.TrapStart
open TrapReturn TrapReturn.Reg

/- Fixed x86-64 instruction interpretations, stable mapped text, exclusive
   writable stack and globals, successful port IO and no nested entry.
   Model aligned qwords on the active stack only, not byte RAM or faults. -/
def signature : List UInt8 := [
  0x48, 0x89, 0x24, 0x25, 0x50, 0x20, 0x12, 0x0, 0xbc, 0x0,
  0xd0, 0x16, 0x0, 0x6a, 0x1b, 0xff, 0x34, 0x25, 0x50, 0x20,
  0x12, 0x0, 0x41, 0x53, 0x6a, 0x23, 0x51, 0x6a, 0x0, 0x68,
  0x0, 0x1, 0x0, 0x0, 0xfc, 0x50, 0x53, 0x51, 0x52, 0x56,
  0x57, 0x55, 0x41, 0x50, 0x41, 0x51, 0x41, 0x52, 0x41, 0x53,
  0x41, 0x54, 0x41, 0x55, 0x41, 0x56, 0x41, 0x57, 0x48, 0x83,
  0x7c, 0x24, 0x78, 0x20, 0x75, 0x1b, 0xb0, 0x20, 0xe6, 0x20,
  0x48, 0x83, 0xbc, 0x24, 0x90, 0x0, 0x0, 0x0, 0x8, 0x75,
  0xc, 0x48, 0xff, 0x5, 0x98, 0xcb, 0x6, 0x0, 0xe9, 0xed,
  0x0, 0x0, 0x0]
def fatalBytes : List UInt8 := [
  0xbf, 0x7f, 0x0, 0x0, 0x0, 0xe9, 0xce, 0x3, 0x0, 0x0]

def matchesAt (f : Array UInt8) (off : Nat) (bs : List UInt8) :=
  (List.range bs.length).all fun i => f[off+i]? == bs[i]?

def accept (f : Array UInt8) : Bool := matchesAt f 0x1430 signature

def acceptFatal (f : Array UInt8) (haltPC : Nat) : Bool :=
  matchesAt f 0x120b fatalBytes && haltPC == 0x100215 + 0x3ce

theorem bytes {f : Array UInt8} {off : Nat} {bs : List UInt8}
    (h : matchesAt f off bs = true) (i : Nat) (hi : i < bs.length) :
    f[off+i]? = some bs[i] := by
  simpa [hi] using List.all_eq_true.mp h i (List.mem_range.mpr hi)

theorem fetched {f : Array UInt8} (h : accept f = true) (i : Nat)
    (hi : i < signature.length) : f[0x1430+i]? = some signature[i] := bytes h i hi

theorem extent : 0x100430 + signature.length = 0x10048d := by decide

def fatal (r : Proc.Regs) : Nat × Proc.Regs :=
  (0x100215 + 0x3ce, fun q => if q = .di then 127 else r q)

theorem fatalTarget {f : Array UInt8} {pc : Nat} (h : acceptFatal f pc = true)
    (r : Proc.Regs) : (fatal r).1 = pc ∧ (fatal r).2 .di = 127 ∧
    ∀ i (hi : i < fatalBytes.length), f[0x120b+i]? = some fatalBytes[i] := by
  simp only [acceptFatal, Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨h.2.symm, rfl, bytes h.1⟩

abbrev GPR := Reg → W
abbrev Words := List W

def pushAll (s : Words) (xs : Words) := xs.foldl (fun a x => x :: a) s

def trap (r : GPR) (s : Words) := pushAll s
  ([rax,rbx,rcx,rdx,rsi,rdi,rbp,r8,r9,r10,r11,r12,r13,r14,r15].map r)

def view (s : Words) : Frame := fun off => s[off / 8]?.getD 0

def rsp (top : Proc.Word) (s : Words) := top - UInt64.ofNat (8*s.length)

def tailWords (v err ip cs flags sp ss : W) := [v,err,ip,cs,flags,sp,ss]

theorem layout (r : GPR) (v err ip cs flags sp ss : W) (top : Proc.Word) :
    let s := trap r (tailWords v err ip cs flags sp ss)
    let m := view s
    s = [r r15,r r14,r r13,r r12,r r11,r r10,r r9,r r8,r rbp,r rdi,r rsi,
      r rdx,r rcx,r rbx,r rax,v,err,ip,cs,flags,sp,ss] ∧
    s.length = 22 ∧ rsp top s = top - 176 ∧
    (∀ q, (restore (force m) false).regs q = r q) ∧
    [m 120,m 128,m 136,m 144,m 152,m 160,m 168] = [v,err,ip,cs,flags,sp,ss] ∧
    snapshot m = ⟨if r rax = 15 then 0 else v,ip,sp,flags⟩ := by
  refine ⟨rfl,rfl,rfl,?_,rfl,rfl⟩
  intro q
  rw [(popped _ false).2.2.1 q]
  cases q <;> rfl

/-- RCX and R11 here are post-SYSCALL return IP and incoming flags. -/
def bootSys (incoming flags : W) (saved : GPR) :=
  let scratch122050 := incoming
  let r : GPR := fun q => if q = r11 then flags else saved q
  trap r (pushAll [] [27,scratch122050,r r11,35,r rcx,0,256])

theorem syscall (sp flags : W) (r : GPR) :
    let s := bootSys sp flags r
    let m := view s
    s = trap (fun q => if q = r11 then flags else r q)
      (tailWords 256 0 (r rcx) 35 flags sp 27) ∧
    rsp 0x16d000 s = 0x16cf50 ∧ m 160 = sp ∧ m 152 = m 32 ∧ m 136 = m 96 :=
  by
    have h := (layout (fun q => if q = r11 then flags else r q) 256 0 (r rcx) 35 flags sp 27 0x16d000).2.2.1
    refine ⟨rfl, h.trans (by decide), rfl,rfl,rfl⟩

structure Exit where
  pc : Nat
  stack : Words
  ticks : W
  portWrite : Option (Nat × Nat)

def route (s : Words) (ticks : W) : Exit :=
  if view s 120 ≠ 32 then ⟨0x10048d,s,ticks,none⟩ else
  let ack := some (32,32)
  if view s 144 ≠ 8 then ⟨0x10048d,s,ticks,ack⟩ else
  ⟨0x10057a,s,ticks+1,ack⟩

theorem routing (r : GPR) (v err ip cs flags sp ss ticks : W) :
    let s := trap r (tailWords v err ip cs flags sp ss)
    let x := route s ticks
    x.stack = s ∧ x.portWrite = (if v = 32 then some (32,32) else none) ∧
    (x.pc,x.ticks) = (if v = 32 ∧ cs = 8 then (0x10057a,ticks+1) else (0x10048d,ticks)) := by
  let s := trap r (tailWords v err ip cs flags sp ss)
  have hv : view s 120 = v := rfl
  have hc : view s 144 = cs := rfl
  by_cases a : v = 32 <;> by_cases b : cs = 8 <;>
    simp_all [route, s]

/-- The INC at 0x100481 uses RIP-relative addressing. -/
def updateGlobal (x : Exit) (g : Nat → W) : Nat → W := fun a =>
  if a = 0x100488 + 0x6cb98 then x.ticks else g a

theorem idle (r : GPR) (err ip flags sp ss : W) (g : Nat → W) (top : Proc.Word) :
    let s := trap r (tailWords 32 err ip 8 flags sp ss)
    let x := route s (g 0x16d020)
    x.pc = 0x10057a ∧ rsp top x.stack = top - 176 ∧ view x.stack 160 = sp ∧
    updateGlobal x g 0x16d020 = g 0x16d020 + 1 ∧
    ∀ a, a ≠ 0x16d020 → updateGlobal x g a = g a := by
  refine ⟨rfl,(layout r 32 err ip 8 flags sp ss top).2.2.1,rfl,rfl,?_⟩
  intro a ha
  exact ite_eq_right ha

def interrupt (f : Array UInt8) (i : Nat) (error : Int) (hw : List Int)
    (r : GPR) (ticks : W) : Option Exit := do
  let (pc,s) ← BootTables.dispatch f i (BootTables.cpu i error hw)
  guard (pc = 0x100452)
  return route (trap r (s.map (BitVec.ofInt 64))) ticks

theorem vectorEntry {f : Array UInt8} (ht : BootTables.accept f = true)
    (hf : accept f = true) (i : Nat) (hi : i < 33) (error ip cs flags sp ss : Int)
    (r : GPR) (ticks : W) :
    let w := BitVec.ofInt 64
    (∀ j (hj : j < signature.length), f[0x1430+j]? = some signature[j]) ∧
    interrupt f i error [ip,cs,flags,sp,ss] r ticks = some (route (trap r
      (tailWords (w i) (w (if BootTables.hasError i then error else 0))
        (w ip) (w cs) (w flags) (w sp) (w ss))) ticks) := by
  refine ⟨fetched hf,?_⟩
  unfold interrupt
  rw [BootTables.toTrap ht i hi]
  rfl

end FormLang.Machine.TrapStart
