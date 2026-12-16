import FormLang.Stage2.TermGuestDirect

/-!
# The outer `result` dispatcher

These are the remaining returns not internal to a recursive call: tags
1 through 4 resume a type computation and 0 finishes the push. Every
dispatch reads the preceding word in the returned memory. The second
request uses the memory *after* storing the first returned node.
-/
namespace FormLang.Stage2.TermGuest
open TermHeap TermMemo

inductive Follow where
  | sort (level : Nat)
  | localVar (ctx index : Nat)
  | function (ctx : Nat)
  | app

def invoke (s : St) (code : Nat) :=
  setReg (store s (s.regs R.k) code) R.k (s.regs R.k+1)

namespace Follow

def cont : Follow → Nat → Cont
  | .sort u, _ => sortCont u
  | .localVar ctx i, _ => ⟨2,ctx,i,0⟩
  | .function ctx, _ => ⟨3,ctx,0,0⟩
  | .app, lift => ⟨4,0,0,lift⟩

def code (f : Follow) := (f.cont 0).code

def Live (s : St) : Follow → Prop
  | .sort u => s.regs R.arg = u
  | .localVar ctx i => s.regs R.ctx = ctx ∧ s.regs R.arg = i
  | .function ctx => s.regs R.ctx = ctx
  | .app => True

def job : Follow → Nat → Mem → Nat → Job
  | .sort u, _, _, _ => .intern ⟨0,u,0⟩
  | .localVar ctx i, _, m, _ => .rewrite ⟨m (localSlot ctx i+1),0,0,i⟩
  | .function ctx, p, m, _ => .intern ⟨2,m (ctx+1),m (p+1)⟩
  | .app, p, m, lift => .rewrite ⟨m (m (p+1)+2),m (p+2),0,lift⟩

/-- Only arguments, not success of either computation, are needed. -/
def Valid (f : Follow) (w : World) (p : Nat) :=
  ∀ ⦃v : World⦄, Old w v → (∀ a, Low a → a ≠ p → v.mem a = w.mem a) →
    ∀ lift, lift < 2^64 → Admissible v.len (f.job p v.mem lift)

variable {s t : St} {w : World} {f : Follow} {p a : Nat}

theorem code_eq (f : Follow) (lift) : (f.cont lift).code = f.code := by cases f <;> rfl

theorem resume (f : Follow) (lift p m) :
    (f.cont lift).resume p f.code m = some (f.job p m lift) := by cases f <;> rfl

theorem preserved (h : Live s f) (keep : CallSaved s t) : Live t f := by
  cases f with
  | sort => exact keep.arg.trans h
  | localVar => exact ⟨keep.ctx.trans h.1,keep.arg.trans h.2⟩
  | function => exact keep.ctx.trans h
  | app => trivial

private def pushed (s : St) :=
  let t := setReg s R.k (s.regs R.k-1)
  let t := setReg t R.p (dispatch s.mem (s.regs R.k))
  setReg (store t (s.regs R.sp) (s.regs R.node)) R.sp (s.regs R.sp+1)

private def setup (f : Follow) (s : St) : St :=
  let t := pushed s
  match f with
  | .sort _ => setReg (setReg (setReg t R.tag 0) R.a (s.regs R.arg)) R.b 0
  | .localVar .. =>
    let p := localSlot (s.regs R.ctx) (s.regs R.arg)
    let t := setReg (setReg t R.p p) R.node (t.mem (p+1))
    setReg (setReg (setReg t R.sub 0) R.cut 0) R.lift (s.regs R.arg)
  | .function _ =>
    let t := setReg (setReg t R.tag 2) R.a (t.mem (s.regs R.ctx+1))
    setReg t R.b (t.mem (s.regs R.sp+1))
  | .app =>
    let ty := t.mem (s.regs R.sp+1)
    let t := setReg (setReg t R.p ty) R.node (t.mem (ty+2))
    setReg (setReg t R.sub (t.mem (s.regs R.sp+2))) R.cut 0

private theorem result (tag : dispatch s.mem (s.regs R.k) = f.code) (p m lift) :
    Run B.result s (atJob (f.job p m lift)) (invoke (f.setup s) 0) := by
  cases f with
  | sort =>
    exact .assign (.assign (.yes (decide_eq_true tag)
      (.store (.assign (.assign (.assign (.assign (.jump (.store (.assign (.jump .refl)))))))))))
  | localVar =>
    change dispatch s.mem (s.regs R.k) = 2 at tag
    refine .assign (.assign (.no ?_ (.yes (decide_eq_true tag)
      (.store (.assign (.assign (.assign (.assign (.assign (.assign
        (.store (.assign (.jump .refl)))))))))))))
    exact decide_eq_false (show dispatch s.mem (s.regs R.k) ≠ 1 by omega)
  | function =>
    change dispatch s.mem (s.regs R.k) = 3 at tag
    refine .assign (.assign (.no ?_ (.no ?_ (.yes (decide_eq_true tag)
      (.store (.assign (.assign (.assign (.assign (.jump (.store (.assign (.jump .refl)))))))))))))
    · exact decide_eq_false (show dispatch s.mem (s.regs R.k) ≠ 1 by omega)
    · exact decide_eq_false (show dispatch s.mem (s.regs R.k) ≠ 2 by omega)
  | app =>
    change dispatch s.mem (s.regs R.k) = 4 at tag
    refine .assign (.assign (.no ?_ (.no ?_ (.no ?_ (.yes (decide_eq_true tag)
      (.store (.assign (.assign (.assign (.assign (.assign (.store (.assign (.jump .refl))))))))))))))
    · exact decide_eq_false (show dispatch s.mem (s.regs R.k) ≠ 1 by omega)
    · exact decide_eq_false (show dispatch s.mem (s.regs R.k) ≠ 2 by omega)
    · exact decide_eq_false (show dispatch s.mem (s.regs R.k) ≠ 3 by omega)

private theorem arguments (h : Live s f) (mem : (pushed s).mem = m) (sp : s.regs R.sp = p) :
    Arguments (invoke (f.setup s) 0) (f.job p m (s.regs R.lift)) := by
  subst m p
  cases f with
  | sort => exact ⟨rfl,h,rfl⟩
  | localVar ctx i =>
    obtain ⟨rfl,rfl⟩ := h
    exact ⟨rfl,rfl,rfl,rfl⟩
  | function ctx => change s.regs R.ctx = ctx at h; subst ctx; exact ⟨rfl,rfl,rfl⟩
  | app => exact ⟨rfl,rfl,rfl,rfl⟩

/-- The actual `lift` at return is used for application, not a value
chosen by the continuation model. -/
theorem next (live : Live s f) (loaded : Loaded s w) (top : s.regs R.k = 1600001)
    (node : s.regs R.node = a) (sp : s.regs R.sp = p) (tag : dispatch w.mem 1600001 = f.code) :
    let j := f.job p (put w p a).mem (s.regs R.lift)
    ∃ t, Run B.result s (atJob j) t ∧ Loaded t (put (put w p a) 1600000 0) ∧
      CallSaved (setReg s R.sp (p+1)) t ∧ t.regs R.fuel = s.regs R.fuel ∧ Arguments t j := by
  have mem : (pushed s).mem = (put w p a).mem := by
    change Isa.upd s.mem (s.regs R.sp) (s.regs R.node) = _
    rw [loaded.mem,sp,node]; rfl
  have popped : s.regs R.k-1 = 1600000 := by omega
  have back : s.regs R.k-1+1 = s.regs R.k := by omega
  refine ⟨_,result (by rw [loaded.mem,top]; exact tag) p (put w p a).mem (s.regs R.lift),
    ⟨?_,?_,?_⟩,?_,?_,arguments live mem sp⟩
  · cases f <;> change Isa.upd (pushed s).mem (s.regs R.k-1) 0 = _ <;> rw [mem,popped] <;> rfl
  · cases f <;> exact loaded.heap
  · cases f <;> exact loaded.slots
  · cases f <;> exact ⟨⟨rfl,rfl,congrArg (·+1) sp,rfl,rfl,rfl,back⟩,rfl,rfl⟩
  · cases f <;> rfl

/-- The zero continuation skips all seven dispatches before pushing the
type word, and does not push another continuation. -/
theorem done (loaded : Loaded s w) (top : s.regs R.k = 1600001) (node : s.regs R.node = a)
    (sp : s.regs R.sp = p) (tag : dispatch w.mem 1600001 = 0) :
    ∃ t, Run B.result s B.read t ∧
      AtRead t (put w p a) ⟨s.regs R.globals,s.regs R.ctx,s.regs R.floor,p+1⟩
        (s.regs R.pc) (s.regs R.endPC) (s.regs R.fuel) := by
  have zero : dispatch s.mem (s.regs R.k) = 0 := by rw [loaded.mem,top,tag]
  refine ⟨pushed s,?_,⟨⟨?_,loaded.heap,loaded.slots⟩,rfl,rfl,rfl,congrArg (·+1) sp,
    rfl,rfl,rfl,show s.regs R.k-1 = 1600000 by omega⟩⟩
  · have skip (n : Nat) (pos : 0 < n) : decide (dispatch s.mem (s.regs R.k) = n) = false :=
      decide_eq_false (by omega)
    exact .assign (.assign (.no (skip 1 (by decide)) (.no (skip 2 (by decide))
      (.no (skip 3 (by decide)) (.no (skip 4 (by decide)) (.no (skip 5 (by decide))
      (.no (skip 6 (by decide)) (.no (skip 7 (by decide)) (.no (decide_eq_false (fun ne => ne zero))
        (.store (.assign (.jump .refl))))))))))))
  · change Isa.upd s.mem (s.regs R.sp) (s.regs R.node) = _
    rw [loaded.mem,sp,node]; rfl

end Follow
end FormLang.Stage2.TermGuest
