import FormLang.Architecture.ServicePlatformInvokeText
import FormLang.Architecture.ServicePlatformInvokeFast
import FormLang.Architecture.ServicePlatformInvokeDecode
import FormLang.Architecture.ServicePlatformInvokeMarks
import FormLang.Architecture.ServicePlatformInvokeStack

/-! A live instruction window and fresh aligned operands for the paired
Invoke wrapper. The byte RAM carries walk effects and stack writes. The
XSt component also advances the existing warm projection, including its
cache annotations. Loads put the freshly read value in the destination.
Neither component models asynchronous interference. -/
namespace FormLang.Architecture.ServicePlatformInvokeStep
open Backend.X64 BootByteWalk Sys.KBootPages
open Backend.X64ShippedPaired (staged_paired)
open ServicePlatformInvokeText (Text)
open ServicePlatformInvokeMarks (Marked)
open ServicePlatformUserTables (Tables)

structure Live (x : XSt) (m : Bytes) (t : Tenant := .a) : Prop where
  tables : Tables m
  marks : Marked m t
  text : Text m
  root : x.m.cr3 = root t * 4096
  cpl : x.m.cpl = 3
  pk : x.m.pkru = 0
  hit : Guest.Low.Wrapper.StackHit t x.m
  words : ∀ a, a%8 = 0 → word m a = x.m.mem a

/-- Only the six save slots can change before the return. -/
def Keeps (m b : Bytes) (t : Tenant := .a) : Prop :=
  ∀ a, a < Guest.Shim.slotPA t - 48 ∨ Guest.Shim.slotPA t ≤ a → b a = m a

/-- Literal bounds for callers inspecting A's control and peer words. -/
theorem Keeps.first {m b} (h : Keeps m b) :
    ∀ a, a < 0x108fc8 ∨ 0x108ff8 ≤ a → b a = m a := h

/-- CPL, root and every byte are read from this prefix. The padding at
the end of the linked segment is not required to have any fixed value. -/
def fetch (pc : Nat) (x : XSt) (m : Bytes) : Option (XInstr × Nat × Bytes) := do
  guard (x.m.cpl = 3)
  let (bs,b) ← ServicePlatformInvokeFast.window x.m.cr3 pc m 15
  let (i,n) ← dec bs
  return (i,n,b)

/-- Only full-width PUSH, POP and the payload load are allowed in this
slice. RET has its own translated destination and is not a body step. -/
def act (x : XSt) (m : Bytes) (i : XInstr) : Option (XSt × Bytes) := do
  let y := exec1 i x
  match i with
  | .push r =>
    guard (r ≠ RSP ∧ 8 ≤ x.r RSP)
    let b ← ServicePlatformShimStack.push x.m (x.r RSP - 8) (x.r r) m
    return (y,b)
  | .pop r =>
    guard (r ≠ RSP)
    let (v,b) ← ServicePlatformShimData.load x.m (x.r RSP) m
    return (y.set r v,b)
  | .ld r a =>
    let (v,b) ← ServicePlatformShimData.load x.m (x.r a) m
    return (y.set r v,b)
  | .ret | .st .. | .stn .. | .ldz .. => none
  | _ => return (y,m)

abbrev Result := Nat × XSt × Bytes

def step (pc : Nat) (x : XSt) (m : Bytes) : Option Result := do
  let (i,n,b) ← fetch pc x m
  let q ← Guest.Fetch.byteNext (pc+n : Nat) x i
  guard (0 ≤ q)
  let (y,c) ← act x b i
  return (q.toNat,y,c)

def run : Nat → Nat → XSt → Bytes → Option Result
  | 0,pc,x,m => some (pc,x,m)
  | k+1,pc,x,m => do
    let (q,y,b) ← step pc x m
    run k q y b

/-- Pop the actual private return slot after the decoded RET. -/
def leave (pc : Nat) (x : XSt) (m : Bytes) : Option Result := do
  let (.ret,_,b) ← fetch pc x m | none
  let (ra,c) ← ServicePlatformShimData.load x.m (x.r RSP) b
  return (ra,exec1 .ret x,c)

variable {p : Int} {x y : XSt} {m b : Bytes} {i : XInstr}

theorem Live.fetch {t : Tenant} (h : Live x m t) (f : fetchX Invoke.program p = some i) :
    ServicePlatformInvokeStep.fetch (Guest.Fetch.rip p) x m =
      some (withRel (relAt Invoke.program p.toNat i) i,blen i,m) := by
  have c := Guest.Fetch.instruction staged_paired t f
  have bounds := c.bounds
  have window := ServicePlatformShimFetch.window_text t h.tables h.marks.text 15 (Guest.Fetch.rip p)
    (by omega) (by omega)
  have decEq := ServicePlatformInvokeDecode.decode h.text f
  simp only [ServicePlatformInvokeStep.fetch,ServicePlatformInvokeFast.window_eq,h.cpl,guard,↓reduceIte,pure,Option.bind_eq_bind,
    Option.bind_some,h.root,window,bytesOf] at decEq ⊢
  rw [decEq]; rfl

theorem set_eq (x : XSt) (r : Nat) {v : Nat} (eq : v = x.r r) : x.set r v = x := by
  subst v
  have same : X86.upd x.m.reg r (x.m.reg r) = x.m.reg := by
    funext a
    simp only [X86.upd]
    split <;> simp_all
  simp only [XSt.set,XSt.r,same]

/-- Effect of a nonterminal decoded instruction, including the byte frame. -/
def Effect (i : XInstr) (x : XSt) (m : Bytes) (t : Tenant := .a) : Prop :=
  ∃ b, act x m i = some (exec1 i x,b) ∧ Live (exec1 i x) b t ∧ Keeps m b t

#print axioms Keeps.first
#print axioms Live.fetch
#print axioms set_eq
end FormLang.Architecture.ServicePlatformInvokeStep
