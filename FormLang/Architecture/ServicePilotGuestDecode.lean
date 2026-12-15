import FormLang.Architecture.ServicePilotCallWarm
import FormLang.Architecture.ServicePilotInvokeBytes
import FormLang.Architecture.ServicePilotInvokeReady

/-! Uninterrupted normal pilot guest. The first software trap after the CALL
is INT 129, not INT 128. We use the checked CALL and RET operands, the exact
headerless payload and byte-relative Invoke trace. The leading read fill is
explicit, as in ServicePilotCallWarm. No eviction, interrupt or unrelated
memory traffic is interleaved with this sequential projection. Instruction
bytes are read from the checked ELF; see the separate identity-walk lemma.
-/
namespace FormLang.Architecture.ServicePilotGuestDecode
open Backend.X64 Sys.KInvoke Sys.KService
open Guest.Low.Wrapper (exitPC response)
open ServicePilotCallWarm (Warm prime call_warm)
open ServicePilotCallWarm renaming post → afterCall
open ServicePilotInvokeBytes (decodeAt rip)
open BootCacheWalk (Ready)

structure Entry (b : ByteArray) (q : Request) (x : XSt) : Prop where
  ready : Ready b .a x.m
  ht : x.m.tlb = fun _ _ => none
  hp : x.m.psc = fun _ _ _ => none
  hk : x.m.pkru = 0
  sp : x.r RSP = 0x205000
  fit : ∀ r, x.r r < W
  small : q.code.length ≤ 256
  arg : x.r 7 = q.input.toNat
  ptr : x.r 6 = Placement.dataVA .a / 8
  len : x.r 2 = q.code.length
  gas : x.r 1 = q.code.length
  payload : ∀ j, j < q.code.length → x.m.mem (0x107000+8*j) = loadCode q.code j

local notation "ingress(" b ")" => Array.toList (ByteArray.data (ByteArray.extract b 0x19000 0x19009))

def leave (z : XSt) := exec1 .ret z

/-- Use the translated stack word as the PC, not a PC chosen by the caller.
The saved RIP is *after* the interrupt, at the first byte of UD2. -/
def decodeInt (l : List UInt8) (dest : Option Nat) : Option (Nat × Nat) := do
  let pc ← dest
  let (.int v,k) ← Guest.Shim.fetch l pc | none
  return (v,pc+k)

def interrupt (b : ByteArray) (z : XSt) := decodeInt ingress(b) (Guest.RetAccess.destination z)

variable {b : ByteArray} {x z : XSt} {q : Request} {n : Nat}

def Sites (l : List UInt8) : Prop :=
  Guest.Shim.fetch l 0x200000 = some (.call 43,5) ∧
  Guest.Shim.fetch l 0x200005 = some (.int 129,2) ∧
  Guest.Shim.fetch l 0x200007 = some (.ud2,2)

private theorem fixed : Sites ServicePilotCode.entry.data.toList := ⟨rfl,rfl,rfl⟩

private theorem of_bytes {a : ByteArray} (eq : a = ServicePilotCode.entry) : Sites a.data.toList := by
  cases eq; exact fixed

theorem sites (ok : ServicePilotCode.check b) : Sites ingress(b) :=
  of_bytes (ServicePilotCode.user ok).1

private theorem call (ok : ServicePilotCode.check b) (x : XSt) :
    Guest.Shim.Run ingress(b) 0x200000 (prime x) 0x200030 (afterCall x) 1 :=
  .cons (sites ok).1 rfl .done

private theorem trap (ok : ServicePilotCode.check b)
    (h : Guest.RetAccess.destination z = some 0x200005) : interrupt b z = some (129,0x200007) := by
  have aux (l : List UInt8) (h : Sites l) : decodeInt l (some 0x200005) = some (129,0x200007) := by
    simp only [decodeInt,Option.bind_eq_bind,Option.bind,h.2.1]; rfl
  rw [interrupt,h]; exact aux _ (sites ok)

private theorem staged (e : Entry b q x) (w : Warm b x) : Guest.Low.Staged .a q (afterCall x) := by
  refine ⟨w.hit, e.small, (w.regs 7 (by decide)).trans e.arg,
    (w.regs 6 (by decide)).trans e.ptr, (w.regs 2 (by decide)).trans e.len,
    (w.regs 1 (by decide)).trans e.gas, ?_, ?_⟩
  · intro r
    by_cases hr : r = RSP
    · rw [hr, w.rsp]; decide
    rw [w.regs _ hr]; exact e.fit r
  · intro j hj
    have := e.small
    exact (w.data (8*j) (by omega)).trans (e.payload j hj)

structure Run (b : ByteArray) (q : Request) (x z : XSt) (n : Nat) : Prop where
  warm : Warm b x
  call : Guest.Shim.Run ingress(b) 0x200000 (prime x) 0x200030 (afterCall x) 1
  path : XSteps Invoke.program 0 (afterCall x) exitPC z n
  bytes : ServicePilotInvokeBytes.Trace b 0x200030 (afterCall x) 0x2001a1 z n
  ret : decodeAt b 0x2001a1 = some (.ret,1)
  returned : Guest.Low.Wrapper.StagedReturn .a q (afterCall x) z n
  word : z.m.mem 0x108ff8 = 0x200005
  target : Guest.RetAccess.destination z = some 0x200005
  int : interrupt b z = some (129,0x200007)
  ready : Ready b .a (leave z).m
  stack : (leave z).r RSP = 0x205000
  cr3 : (leave z).m.cr3 = x.m.cr3
  preserved : ∀ a, 0x109000 ≤ a → (leave z).m.mem a = x.m.mem a
  answer : response (leave z) = (engine q.input q.code).elim .invalid Response.result
  canonical : ((leave z).r 0 = 0 ∧ (leave z).r 2 = 0) ∨
    ((leave z).r 0 = 1 ∧ (leave z).r 2 < 256)
  bound : n + 3 ≤ 95*q.code.length + 78

/-- Exact decoded cost through INT, including CALL and RET. The marginal
price follows the actual accumulator and stops at the first bad byte. -/
theorem Run.price (run : Run b q x z n) (e : Entry b q x) :
    n + 3 = 25 + Guest.meter q.input.toNat q.code := by
  have eq := Guest.Low.Wrapper.staged_price (staged e run.warm) run.warm.stack run.warm.rsp run.path
  omega

/-- CALL, decoded Invoke, translated RET and INT. Count all three transfers,
not the non-retired read fill or the following UD2. -/
theorem execute (ok : ServicePilotCode.check b) (e : Entry b q x) :
    ∃ z n, Run b q x z n := by
  have w := call_warm e.ready e.ht e.hp e.hk e.sp
  obtain ⟨z,n,path,r⟩ := Guest.Low.Wrapper.staged_execute (staged e w) w.stack w.rsp
  obtain ⟨pc,ret⟩ := ServicePilotInvokeBytes.terminal ok
  have bytes := (ServicePilotInvokeBytes.every_prefix ok path).1
  rw [pc] at ret bytes
  have word : z.m.mem 0x108ff8 = 0x200005 :=
    (r.outside _ (Or.inr (Nat.le_refl _))).trans w.slot
  have target : Guest.RetAccess.destination z = some 0x200005 := by
    rw [Guest.RetAccess.destination, r.slot]; exact congrArg some word
  have a : (leave z).r 0 = z.r 0 := rfl
  have d : (leave z).r 2 = z.r 2 := rfl
  refine ⟨z,n,w,?_,path,bytes,ret,r,word,target,?_,?_,?_,r.stable.cr3.trans w.cr3,?_,?_,?_,?_⟩
  · exact call ok x
  · exact trap ok target
  · exact ServicePilotGprRestore.ready_withReg (ServicePilotInvokeReady.ready w.ready w.rsp path) _
  · change z.r RSP + 8 = _
    rw [r.stack]
  · intro p hp
    have off : ¬ ServicePilotDenied.TableByte .a p := by
      simp only [ServicePilotDenied.TableByte, Sys.KBootPages.root]; omega
    have outside : Guest.Low.Wrapper.stackPA .a Guest.Low.Wrapper.top ≤ p :=
      Nat.le_trans (show 0x108ff8 ≤ 0x109000 by decide) hp
    exact (r.outside p (Or.inr outside)).trans (w.mem p off (by omega))
  · unfold response; rw [a,d]; exact r.answer
  · rw [a,d]; exact r.canonical
  · have := r.bound; omega

/-- Uniqueness applies to any completed machine path, not just the witness. -/
theorem every_return (ok : ServicePilotCode.check b) (e : Entry b q x)
    (path : XSteps Invoke.program 0 (afterCall x) exitPC z n) : Run b q x z n := by
  obtain ⟨_,_,r⟩ := execute ok e
  obtain ⟨rfl,rfl⟩ := ret_det Guest.Low.Wrapper.terminal path r.path
  exact r

/-- A byte-level prefix need not come with a lifted instruction trace. Compare
it to a complete deterministic run until the prefix stops. If it reaches RET,
there is no extra ordinary step that could escape the procedure window. -/
private theorem lift {p u q v n pc y m} (ok : ServicePilotCode.check b)
    (whole : XSteps Invoke.program p u q v n) (stop : fetchX Invoke.program q = some .ret)
    (seg : ServicePilotInvokeBytes.Trace b (rip p) u pc y m) :
    ∃ j, XSteps Invoke.program p u j y m ∧ rip j = pc ∧ m ≤ n ∧
      XSteps Invoke.program j y q v (n-m) := by
  induction whole generalizing m with
  | refl =>
    cases seg with
    | done => exact ⟨_,.refl,rfl,Nat.le_refl _,.refl⟩
    | step _ _ _ dec advance _ =>
      rw [show decodeAt b _ = _ from ServicePilotInvokeBytes.instruction ok stop] at dec
      cases dec; cases advance
  | @step p u i p' _ _ n f a tail ih =>
    cases seg with
    | done => exact ⟨_, .refl,rfl,Nat.zero_le _,.step f a tail⟩
    | @step _ _ op k toPc _ _ m _ _ _ dec advance rest =>
      rw [show decodeAt b _ = _ from ServicePilotInvokeBytes.instruction ok f] at dec
      cases dec
      rw [(ServicePilotInvokeBytes.successor f a).1] at advance
      have found : rip p' = toPc := Int.ofNat_inj.mp (Option.some.inj advance)
      have same : exec1 (withRel (relAt Invoke.program p.toNat i) i) u = exec1 i u := by
        cases i <;> rfl
      rw [same,← found] at rest
      obtain ⟨j,run,pos,le,more⟩ := ih stop rest
      exact ⟨j,.step f a run,pos,Nat.succ_le_succ le,by simpa only [Nat.succ_sub_succ_eq_sub] using more⟩

/-- No supplied trace hypothesis about cache readiness or prefix cost. Every
byte prefix is a real instruction prefix and can still reach the same RET. -/
theorem every_prefix {pc y m} (ok : ServicePilotCode.check b) (r : Run b q x z n)
    (seg : ServicePilotInvokeBytes.Trace b 0x200030 (afterCall x) pc y m) :
    Ready b .a y.m ∧ m ≤ n ∧ m + 3 ≤ 95*q.code.length + 78 ∧
      ∃ j, XSteps Invoke.program 0 (afterCall x) j y m ∧ rip j = pc ∧
        XSteps Invoke.program j y exitPC z (n-m) := by
  obtain ⟨j,path,pos,le,more⟩ := lift ok r.path r.returned.atRet seg
  have := r.bound
  exact ⟨ServicePilotInvokeReady.ready_prefix r.warm.ready (by rw [r.warm.rsp]; decide) path,
    le,by omega,j,path,pos,more⟩

#print axioms execute
#print axioms every_return
#print axioms every_prefix

end FormLang.Architecture.ServicePilotGuestDecode
