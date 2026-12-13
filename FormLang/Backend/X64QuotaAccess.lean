import FormLang.Backend.X64QuotaPrice

/-! Prefix safety for the low SERVICE quota routines. Check the actual lowered
instructions, following both successors of every conditional jump. No source
execution or successful decision is needed for the prefix invariant. -/
namespace FormLang.Backend.X64.Quota.Access
open Isa Sys Sys.ByteMem Sys.KAdmission Sys.KBootQuota Low
open Dispatch.Low (Hit Stable translate)

/-- Effective quadword address, including the implicit push/pop operands.
Subword instructions are ruled out. RET is the excluded caller boundary. -/
def Confined (x t : XSt) (i : Bool) : XInstr → Prop
  | .ld _ a => (∃ j, Account j ∧ t.r a = 8*j) ∧ Hit t.m (t.r a) false
  | .st a _ => (∃ k, 1 ≤ k ∧ k ≤ 3 ∧ t.r a = 8*(addr i+k)) ∧ Hit t.m (t.r a) true
  | .push _ => (∃ k, k < 6 ∧ t.r RSP - 8 = x.r RSP - 8*(k+1)) ∧
      8 ≤ t.r RSP ∧ Hit t.m (t.r RSP - 8) true
  | .pop _ => (∃ k, k < 6 ∧ t.r RSP = x.r RSP - 8*(k+1)) ∧ Hit t.m (t.r RSP) false
  | .ldz .. | .stn .. => False
  | _ => True

private structure Facts where
  depth : Nat
  reg : Nat → Option Nat

private def init : Facts := ⟨0, fun q => if q = 2 then some 0x400000 else none⟩
private def put (f : Facts) (d : Nat) (n : Option Nat) : Facts :=
  ⟨f.depth, fun q => if q = d then n else f.reg q⟩
private def write (f : Facts) (d : Nat) (n : Option Nat) : Bool × Facts :=
  (d != RSP, put f d n)
private def readOK (p : Nat) : Bool :=
  p % 8 == 0 && (p == 0x4001e0 || (0x600200 ≤ p && p < 0x600270))
private def storeOK (i : Bool) (p : Nat) : Bool :=
  p % 8 == 0 && 8*(addr i+1) ≤ p && p ≤ 8*(addr i+3)

private def transfer (i : Bool) (f : Facts) : XInstr → Bool × Facts
  | .push r => (r != RSP && f.depth < 6, ⟨f.depth+1,(put f RSP none).reg⟩)
  | .pop _ => (0 < f.depth && f.depth ≤ 6, ⟨f.depth-1,fun _ => none⟩)
  | .movI d n => write f d (some n)
  | .leaS d b a => write f d (do return (← f.reg b) + 8*(← f.reg a))
  | .movR d s => write f d (f.reg s)
  | .lea d .. | .zero d | .subR d _ | .cmovb d _ => write f d none
  | .ld d a => (d != RSP && (f.reg a).any readOK, put f d none)
  | .st a _ => ((f.reg a).any (storeOK i), f)
  | .ldz .. | .stn .. => (false,f)
  | _ => (true,f)

private def check (i : Bool) : Nat → List XInstr → Facts → Bool
  | 0, _, _ => false
  | _, [], _ => false
  | n+1, ins :: tail, f =>
    let out := transfer i f ins
    out.1 && match ins with
      | .ret => true
      | .jmp d => 0 < d && check i n (tail.drop (d.toNat-1)) out.2
      | .jz d => 0 < d && check i n (tail.drop (d.toNat-1)) out.2 && check i n tail out.2
      | _ => check i n tail out.2

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1600000 in
private theorem checked (i op) :
    (match lowerA (code i op) (epi ++ [.ret]) with
     | .ok body => check i (Price.perCall+1) (text body) init
     | .error _ => false) = true := by
  cases i <;> cases op <;> rfl

private structure Agrees (x t : XSt) (f : Facts) : Prop where
  stable : Stable x t
  sp : t.r RSP = x.r RSP - 8*f.depth
  regs : ∀ q n, f.reg q = some n → t.r q = n

private theorem Agrees.update {x t f} (h : Agrees x t f) {u : XSt} {d : Nat} {n : Option Nat}
    (ne : d ≠ RSP) (st : Stable t u) (other : ∀ q, q ≠ d → u.r q = t.r q)
    (value : ∀ k, n = some k → u.r d = k) : Agrees x u (put f d n) := by
  refine ⟨h.stable.trans st,(other _ (Ne.symm ne)).trans h.sp,?_⟩
  intro q k eq
  by_cases e : q = d
  · subst q; exact value _ (by simpa [put] using eq)
  · exact (other q e).trans (h.regs q k (by simpa [put,e] using eq))

private theorem read_hit {x t : XSt} {m i f a} (e : Entry x m i) (h : Agrees x t f)
    (ok : (f.reg a).any readOK) :
    (∃ j, Account j ∧ t.r a = 8*j) ∧ Hit t.m (t.r a) false := by
  cases ha : f.reg a with
  | none => simp [ha] at ok
  | some p =>
    rw [h.regs _ _ ha]
    simp [ha,readOK] at ok
    exact ⟨⟨p/8,by unfold Account base Kernel.CUR; omega,by omega⟩,h.stable.hit (e.hot p ok.2 _)⟩

private theorem store_hit {x t : XSt} {m i f a} (e : Entry x m i) (h : Agrees x t f)
    (ok : (f.reg a).any (storeOK i)) :
    (∃ k, 1 ≤ k ∧ k ≤ 3 ∧ t.r a = 8*(addr i+k)) ∧ Hit t.m (t.r a) true := by
  cases ha : f.reg a with
  | none => simp [ha] at ok
  | some p =>
    rw [h.regs _ _ ha]
    simp [ha,storeOK] at ok
    refine ⟨⟨p/8 - addr i,by omega,by omega,by omega⟩, h.stable.hit (e.hot p ?_ _)⟩
    have b : 0xc0040 ≤ addr i ∧ addr i ≤ 0xc0047 := by cases i <;> decide
    omega

private theorem sound {x t f m i} (e : Entry x m i) (h : Agrees x t f) (ins : XInstr)
    (nr : ins ≠ .ret) (ok : (transfer i f ins).1) :
    Confined x t i ins ∧ Agrees x (exec1 ins t) (transfer i f ins).2 := by
  cases ins <;> simp only [transfer,write,Confined,Bool.and_eq_true, bne_iff_ne,
    decide_eq_true_eq] at ok ⊢
  case push r =>
    obtain ⟨ne,lt⟩ := ok
    have sp := h.sp
    have sz := e.stack.1
    have eq : t.r RSP - 8 = x.r RSP - 8*(f.depth+1) := by omega
    have hit : Hit t.m (t.r RSP - 8) true := by
      rw [eq]; exact h.stable.hit (e.stackHit _ lt _)
    obtain ⟨s,r',_,st⟩ := Dispatch.Low.pushSlot ne hit
    refine ⟨⟨⟨_,lt,eq⟩,by omega,hit⟩,h.stable.trans st,s.trans eq,?_⟩
    intro q k a
    simp [put] at a
    exact (r' _ a.1).trans (h.regs _ _ a.2)
  case pop r =>
    have sp := h.sp
    have sz := e.stack.1
    have eq : t.r RSP = x.r RSP - 8*(f.depth-1+1) := by omega
    have hit : Hit t.m (t.r RSP) false := by
      rw [eq]; exact h.stable.hit (e.stackHit _ (by omega) _)
    refine ⟨⟨⟨_,by omega,eq⟩,hit⟩,?_⟩
    have tr := translate (m := t.m) (a := t.m.reg RSP) (w := false) hit
    simp only [exec1,x86,X86.step,tr]
    exact ⟨h.stable.trans ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,by simp; omega,by simp⟩
  case ld d a =>
    have hit := read_hit e h (a := a) ok.2
    refine ⟨hit,?_⟩
    have tr := translate (m := t.m) (a := t.m.reg a) (w := false) hit.2
    simp only [exec1,x86,X86.step,tr]
    exact h.update ok.1 ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
      (by intro q ne; simp [XSt.r,X86.upd,ne]) (by simp)
  case st a r =>
    have hit := store_hit e h (a := a) ok
    refine ⟨hit,?_⟩
    have tr := translate (m := t.m) (a := t.m.reg a) (w := true) hit.2
    simp only [exec1,x86,X86.step,tr]
    exact ⟨h.stable.trans ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,h.sp,h.regs⟩
  case cmovb =>
    rw [exec1]; split
    · exact ⟨trivial,h.update ok ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ (by intro q ne; simp [ne]) (by simp)⟩
    · exact ⟨trivial,h.update ok ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ (by intros; rfl) (by simp)⟩
  case movR d s =>
    exact ⟨trivial,h.update ok ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ (by intro q ne; simp [exec1,ne])
      (by intro k he; simp [exec1,h.regs s k he])⟩
  case leaS d b a =>
    refine ⟨trivial,h.update ok ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ (by intro q ne; simp [exec1,ne]) ?_⟩
    intro k he
    cases hb : f.reg b <;> cases ha : f.reg a <;> simp [hb,ha] at he
    simp [exec1,h.regs _ _ hb,h.regs _ _ ha,he]
  all_goals first
    | contradiction
    | exact ⟨trivial,h⟩
    | exact ⟨trivial,h.stable.trans ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,h.sp,h.regs⟩
    | exact ⟨trivial,h.update ok ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
        (by intro q ne; simp [exec1,x86_mov,x86_add,XSt.r,XSt.set,X86.upd,ne])
        (by simp [exec1,x86_mov])⟩

private theorem site {i p pc ins f n} (ok : check i (n+1) (List.drop (Int.toNat pc) p) f)
    (fetch : fetchX p pc = some ins) :
    (transfer i f ins).1 = true ∧ ∀ t pc', next ins pc t = some pc' →
      check i n (p.drop pc'.toNat) (transfer i f ins).2 = true := by
  unfold fetchX at fetch
  split at fetch
  · rename_i pos
    rw [← List.head?_drop] at fetch
    cases eq : p.drop pc.toNat with
    | nil => simp [eq] at fetch
    | cons head tail =>
      simp [eq] at fetch
      subst head
      rw [eq,check.eq_def] at ok
      obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
      refine ⟨a,?_⟩
      intro t pc' step
      have shift (d : Int) (hd : 0 < d) :
          p.drop (pc+d).toNat = tail.drop (d.toNat-1) := by
        rw [show (pc+d).toNat = pc.toNat + (1 + (d.toNat-1)) by omega,
          ← List.drop_drop,eq,← List.drop_drop]
        rfl
      have fall : p.drop (pc+1).toNat = tail := by rw [shift 1 (by decide)]; rfl
      cases ins <;> simp only [next,Option.some.injEq] at step
      case ret => contradiction
      case jmp d =>
        simp only [Bool.and_eq_true,decide_eq_true_eq] at b
        rw [← step,shift d b.1]; exact b.2
      case jz d =>
        simp only [Bool.and_eq_true,decide_eq_true_eq] at b
        rw [← step]; split
        · rw [shift d b.1.1]; exact b.1.2
        · rw [fall]; exact b.2
      all_goals rw [← step,fall]; exact b
  · contradiction

private theorem reached {p x m i} (e : Entry x m i) {pc t pc' u k}
    (path : XSteps p pc t pc' u k) {f n} (h : Agrees x t f)
    (ok : check i n (p.drop pc.toNat) f) :
    ∃ g l, Agrees x u g ∧ check i (l+1) (p.drop pc'.toNat) g ∧ k+l+1 = n := by
  induction path generalizing f n with
  | refl =>
    cases n with
    | zero => contradiction
    | succ n => exact ⟨f,n,h,ok,by omega⟩
  | @step pc t ins pc' _ _ _ hf hn _ ih =>
    cases n with
    | zero => contradiction
    | succ n =>
      have a := site ok hf
      have nr : ins ≠ .ret := by intro eq; subst ins; contradiction
      obtain ⟨g,l,z,v,c⟩ := ih (sound e h ins nr a.1).2 (a.2 _ _ hn)
      exact ⟨g,l,z,v,by omega⟩

/-- Any prefix, even without a suffix witness, has bounded length and stable
translations. Every reached operand is confined and identity-translated. -/
theorem prefix_safe {b i op body x m pc t k} (d : Decoded b i op body)
    (e : Entry x m i) (path : XSteps (text body) 0 x pc t k) :
    k ≤ Price.perCall ∧ Stable x t ∧
      ∀ ins, fetchX (text body) pc = some ins → Confined x t i ins := by
  have ok := checked i op
  rw [d.1] at ok
  have start : Agrees x x init := by
    refine ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,by simp [init],?_⟩
    intro q n a
    simp [init] at a
    rw [a.1,← a.2]; exact e.ptr
  obtain ⟨g,l,h,c,v⟩ := reached e path (n := Price.perCall+1) start ok
  refine ⟨by omega,h.stable,?_⟩
  intro ins fetch
  by_cases nr : ins = .ret
  · subst ins; trivial
  exact (sound e h ins nr (site c fetch).1).1

/-- Operand of a data access before RET. Unsupported subword operations
cannot be reached by `prefix_safe`, independently of this projection. -/
def attempt (t : XSt) : XInstr → Option (Nat × Bool)
  | .ld _ a => some (t.r a,false)
  | .st a _ => some (t.r a,true)
  | .push _ => some (t.r RSP - 8,true)
  | .pop _ => some (t.r RSP,false)
  | _ => none

/-- The whole interval [a,a+8) is in the 48-byte save area or exactly
one account cell. Account writes are limited to the selected row's
phase, epoch and charge. `Entry` does not assume stack alignment. -/
def Target (x : XSt) (i : Bool) (a : Nat) (w : Bool) :=
  (x.r RSP - 48 ≤ a ∧ a + 8 ≤ x.r RSP) ∨
  (∃ j, Account j ∧ a = 8*j ∧ (w = true → ∃ k, 1 ≤ k ∧ k ≤ 3 ∧ j = addr i+k))

theorem every_attempt {b i op body x m pc t k ins a w} (d : Decoded b i op body)
    (e : Entry x m i) (path : XSteps (text body) 0 x pc t k)
    (fetch : fetchX (text body) pc = some ins) (event : attempt t ins = some (a,w)) :
    Target x i a w ∧ X86.xlate t.m a w = (some a,t.m.tlb,0,t.m.mem) := by
  have safe := (prefix_safe d e path).2.2 ins fetch
  have sp := e.stack.1
  cases ins <;> simp only [attempt,Option.some.injEq,Prod.mk.injEq] at event <;> try contradiction
  all_goals obtain ⟨rfl,rfl⟩ := event
  case ld =>
    obtain ⟨⟨j,hj,eq⟩,hit⟩ := safe
    exact ⟨.inr ⟨j,hj,eq,by simp⟩,translate hit⟩
  case st =>
    obtain ⟨⟨l,lo,hi,eq⟩,hit⟩ := safe
    have row : 0xc0040 ≤ addr i ∧ addr i ≤ 0xc0047 := by cases i <;> decide
    exact ⟨.inr ⟨_,.inr (by omega),eq,fun _ => ⟨l,lo,hi,rfl⟩⟩,translate hit⟩
  case push =>
    obtain ⟨⟨l,lt,eq⟩,_,hit⟩ := safe
    exact ⟨.inl (by omega),translate hit⟩
  case pop =>
    obtain ⟨⟨l,lt,eq⟩,hit⟩ := safe
    exact ⟨.inl (by omega),translate hit⟩

/-- Bind the prefix result to the very body and entry used for the accepted
image's priced call. No final state or path is required from the caller. -/
theorem execute {b x m i r op n bit} (gate : Architecture.PairedImage.accept b)
    (e : Entry x m i) (call : KBootQuota.Call r i op m n bit) :
    ∃ body y k, Decoded b i op body ∧ XSteps (text body) 0 x (stop i op) y k ∧
      fetchX (text body) (stop i op) = some .ret ∧ Post x y i n bit ∧ k ≤ Price.perCall ∧
      ∀ pc t l ins, XSteps (text body) 0 x pc t l → fetchX (text body) pc = some ins →
        Confined x t i ins := by
  obtain ⟨y,k,⟨body,d,path,last,post⟩,bound⟩ := Price.execute gate e call
  exact ⟨body,y,k,d,path,last,post,bound,fun _ _ _ _ run => (prefix_safe d e run).2.2 _⟩

end FormLang.Backend.X64.Quota.Access
