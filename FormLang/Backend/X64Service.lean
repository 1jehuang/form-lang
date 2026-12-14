import FormLang.Backend.X64Invoke
import FormLang.Backend.X64Guest
import FormLang.Sys.KTrace
import FormLang.Backend.X64Scrub

/-!
# Loaded requests through the emitted SysV wrapper

No assumed safe body execution. The entry, data and stack hypotheses are for
X64Proof's direct-map model. Byte decoding and execution share one instruction
list. This does not verify the loader, trap preemption, or real hardware.
-/
namespace FormLang.Backend.X64.Service
open Isa Sys KInvoke KService

structure Entry (q : Request) (p : Nat) (s : MSt) (x : XSt) (ip : UInt64) : Prop where
  load : Loaded q p s
  span : ∀ j, j < q.code.length → Win (wEnv 0 x) (p+j)
  stack : X86.KBASE + 48 ≤ x.r RSP
  regs : ∀ r u, homeO r = some u → x.r u = s.regs r
  words : ∀ r u, homeO r = some u → s.regs r < W
  mem : ∀ a, Win (wEnv 0 x) a → x.m.mem (0 + 8*a - X86.KBASE) = s.mem a
  fits : ∀ a, Win (wEnv 0 x) a → s.mem a < W
  abi : Hardware.SysVLeaf.entry (proj x ip)
  /-- Supervisor mode: the arena and stack are in the supervisor-only direct map. -/
  supervisor : x.m.cpl ≠ 3

def stop : Int := 7 + start Invoke.code Invoke.code.length + 8

def ra (x : XSt) := UInt64.ofNat (x.m.mem (x.r RSP - X86.KBASE))

def reply (x y : XSt) : Response :=
  let z := proj (exec1 .ret y) (ra x)
  if z.reg .rax = 1 then .result (z.reg .rdx).toUInt8 else .invalid

structure Post (q : Request) (x : XSt) (ip : UInt64) (y : XSt) (n : Nat) : Prop where
  atRet : fetchX Invoke.program stop = some .ret
  slot : ra y = ra x
  abi : Hardware.SysVLeaf.returned (proj x ip) (proj (exec1 .ret y) (ra x)) (ra x)
  response : reply x y = (engine q.input q.code).elim .invalid Response.result
  bound : n + 1 ≤ 95 * q.code.length + 76
  frame : ∀ a, Win (wEnv 0 x) a → (exec1 .ret y).m.mem (8*a-X86.KBASE) = x.m.mem (8*a-X86.KBASE)

private theorem value8 (n : Nat) : (UInt64.ofNat n).toUInt8 = UInt8.ofNat n := by
  apply UInt8.toNat_inj.mp
  simp

theorem execute {q p s x ip} (h : Entry q p s x ip) :
    Invoke.Decodes Invoke.program Invoke.expected ∧
    ∃ y n, XSteps Invoke.program 0 x stop y n ∧ Post q x ip y n := by
  have span : ∀ j, j < min (s.regs 2) (s.regs 3) → Win (wEnv 0 x) (s.regs 1+j) := by
    simpa [h.load.base,h.load.len,h.load.gas] using h.span
  obtain ⟨t,c,n,r,g⟩ := guest_srun (by rw [h.load.arg]; exact q.input.toNat_lt) span
  obtain ⟨u,_,d,_,pair⟩ := terminates h.load
  obtain ⟨answer,hm,limit,_⟩ := contract h.load pair
  obtain ⟨rfl,rfl⟩ := Steps.det (fetch_end _) r.toSteps pair.eval
  obtain ⟨y,path,hf,slot,abi,ok,val,frame⟩ := Invoke.sysv h.stack h.supervisor r h.regs h.words h.mem h.fits ip h.abi
  refine ⟨Invoke.decoded,y,_,path,hf,slot,abi,?_,?_,?_⟩
  · dsimp only [reply, ra]
    simp only [ok,val,value8]
    rw [← answer]
    unfold receipt
    simp only [g.output.status]
    split <;> rfl
  · have := guest_retired r
    omega
  · intro a ha
    have eq := frame a ha
    rw [hm, ← h.mem a ha, Nat.zero_add] at eq
    exact eq

theorem every_return {q p s x ip y n} (h : Entry q p s x ip)
    (r : XSteps Invoke.program 0 x stop y n) : Post q x ip y n := by
  obtain ⟨_,v,k,path,post⟩ := execute h
  obtain ⟨rfl,rfl⟩ := ret_det post.atRet r path
  exact post

/-- The supervisor supplies the physical alias and the reset entry. This
contract does not conflate the user's virtual addresses with physical ones.
`resetEntry` may contain arbitrary prior payload and stack contents. -/
structure Finished (q : Request) (v : Response) where
  p : Nat
  s : MSt
  x : XSt
  ip : UInt64
  entry : Entry q p s x ip
  y : XSt
  n : Nat
  path : XSteps Invoke.program 0 x stop y n
  answer : v = reply x y
  arena : Nat
  resetEntry : XSt
  resetStart : Scrub.Entry resetEntry arena 1024
  cleared : XSt
  resetPath : XSteps Scrub.reset 0 resetEntry 28 cleared 11283

theorem Finished.safe {q v} (f : Finished q v) :
    v = (engine q.input q.code).elim .invalid Response.result ∧
    f.n + 1 ≤ 95 * q.code.length + 76 ∧
    ∀ i, i < 1024 → f.cleared.m.mem (8 * (f.arena+i) - X86.KBASE) = 0 := by
  have post := every_return f.entry f.path
  obtain ⟨z,path,stop,_,zero⟩ := Scrub.native_1024 f.resetStart
  have eq := (ret_det stop f.resetPath path).1
  exact ⟨f.answer.trans post.response,post.bound,eq.symm ▸ zero⟩

/-- Any supplied pair of valid entries has an actual completion witness. -/
theorem finish {q p s x ip z a} (h : Entry q p s x ip) (reset : Scrub.Entry z a 1024) :
    ∃ v, Nonempty (Finished q v) := by
  obtain ⟨_,y,n,r,_⟩ := execute h
  obtain ⟨u,d,_⟩ := Scrub.native_1024 reset
  exact ⟨_,⟨⟨p,s,x,ip,h,y,n,r,rfl,a,z,reset,u,d⟩⟩⟩

/-- Model the same successful-call API as KTrace. Admission, private staging
and the supervisor handoff remain external. Not a crash or timeout proof. -/
inductive Trace (i : Nat) : Bank → List Request → List Response × Account → Prop where
  | nil (s) : Trace i s [] ([],s i)
  | skip {s q qs tail} (no : KTrace.admit (s q.owner) q = false)
      (rest : Trace i (applyOne engine s q).2 qs tail) :
      Trace i s (q::qs) (KTrace.report i q (applyOne engine s q).1 tail)
  | call {s q qs tail v} (ok : KTrace.admit (s q.owner) q) (f : Finished q v)
      (rest : Trace i (KTrace.update s q ⟨(s q.owner).epoch+1,(s q.owner).fuel-q.code.length⟩) qs tail) :
      Trace i s (q::qs) (KTrace.report i q v tail)

theorem Trace.refines {i s qs out} (t : Trace i s qs out) : out = observe engine i s qs := by
  induction t with
  | nil => rfl
  | skip _ _ ih => rw [ih]; rfl
  | @call s q qs tail v ok f _ ih =>
    obtain ⟨e,lt,c,l,b⟩ := of_decide_eq_true ok
    rw [ih,f.safe.1,observe]
    simp [KTrace.report,applyOne,dispatch,e,Nat.not_le_of_lt lt,c,
      Nat.not_lt_of_ge l,Nat.not_lt_of_ge b]
    rfl

theorem noninterference {i s t xs ys a b} (left : Trace i s xs a) (right : Trace i t ys b)
    (account : s i = t i)
    (visible : xs.filter (fun q => i == q.owner) = ys.filter (fun q => i == q.owner)) : a = b := by
  rw [left.refines,right.refines,KService.noninterference engine account visible]

end FormLang.Backend.X64.Service
