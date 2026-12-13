import FormLang.Backend.X64GuestPrice
import FormLang.Sys.KBitsetOptimal
import FormLang.Backend.X64Sys

/-!
# Specializing the valid bitset profile, without benchmarking

The bitset ingress expands each bit to a word. For that input language only,
replace opcode dispatch with one unconditional accumulation per word. Same
argument and result homes as the guest, not a substitute for arbitrary VM
requests. Count until RET, excluding wrappers and the actual RET. This is a
candidate, not a change to the admitted executable or its digest.
-/
namespace FormLang.Backend.X64.BitsetPlan
open Isa Sys Sys.ByteMem KBitset KInvoke

def count : Sys Unit := do
  setImm (arg 4) 1
  setImm (arg 5) 0
  whileNz (arg 2) do
    let bit ← load (arg 1)
    setAdd (arg 5) (arg 5) bit
    setAdd (arg 1) (arg 1) (arg 4)
    setSub (arg 2) (arg 2) (arg 4)

private def setup : Stmt := .seq (.basic (.li 4 1)) (.basic (.li 5 0))
private def body : Stmt := .seq (.seq (.seq (.basic (.ld 16 1)) (.basic (.add 5 5 16)))
  (.basic (.add 1 1 4))) (.basic (.sub 2 2 4))
private theorem shape : gen count = .seq setup (.whilenz 2 body) := rfl

def price (l : Nat) := mk (2+6*l+1) l 0 (2*l+1) 0

private structure Inv (p : Nat) (bs : List Bool) (m : Nat → Nat) (k : Nat) (s : MSt) : Prop where
  mem : s.mem = m
  status : s.regs 4 = 1
  left : s.regs 2 = k
  suffix : ∃ xs : List Bool, xs.length = k ∧ k ≤ bs.length ∧
    s.regs 1 = p + (bs.length-k) ∧ Span (s.regs 1) xs m ∧
    s.regs 5 + xs.count true = bs.count true

private theorem advance {E p bs m k s} (inv : Inv p bs m (k+1) s)
    (fits : bs.length < 256) (span : ∀ j, j < bs.length → Win E (p+j)) :
    GOk (SafeG E) body s ∧ Inv p bs m k (srun body s) := by
  obtain ⟨mem,ok,left,xs,len,bound,ptr,data,total⟩ := inv
  cases xs with
  | nil => simp at len
  | cons x xs =>
    have tail : xs.length = k := Nat.succ.inj len
    have hd : s.mem (s.regs 1) = if x then 1 else 0 := by
      rw [mem]
      cases x <;> simpa [loadCode,encode] using data 0 (by simp)
    have tl : Span (s.regs 1+1) xs m := by
      intro i hi
      rw [Nat.add_assoc,Nat.add_comm 1 i]
      simpa [loadCode,encode] using data (i+1) (by simp [hi])
    have w : Win E (s.regs 1) := by rw [ptr]; exact span _ (by omega)
    have width := w.2.1
    have small : 256 < W := by decide
    have num : bs.count true ≤ bs.length := List.count_le_length
    constructor
    · simp [GOk,body,SafeG,Safe,srun,execB,upd,ok,w,hd]
      split <;> omega
    · refine ⟨mem,ok,?_,xs,tail,by omega,?_,?_,?_⟩
      · simp [body,srun,execB,upd,ok,left]
      · simp [body,srun,execB,upd,ok,ptr]; omega
      · simpa [body,srun,execB,upd,ok] using tl
      · cases x <;> simp [body,srun,execB,upd,hd] at total ⊢ <;> omega

private theorem run {E s bits p owner epoch}
    (h : Loaded (request owner epoch bits) p s) (fits : bits.length < 256)
    (span : ∀ j, j < bits.length → Win E (p+j)) :
    ∃ u, GEval (SafeG E) (gen count) s u (price bits.length) ∧
      u.mem = s.mem ∧ u.regs 4 = 1 ∧ u.regs 5 = bits.count true := by
  have len : s.regs 2 = bits.length := by simpa [request,encode] using h.len
  have data : Span p bits s.mem := by simpa [Span,request,encode] using h.own
  have first : Inv p bits s.mem bits.length (srun setup s) := by
    refine ⟨rfl,rfl,len,bits,rfl,Nat.le_refl _,?_,?_,?_⟩ <;>
      simp [setup,srun,execB,upd,h.base,data]
  obtain ⟨u,loop,fin⟩ := gwhile_exact (g := SafeG E) (r := 2) (body := body)
    (c := scost body) (Inv p bits s.mem) (fun _ h => h.left) (fun _ _ inv =>
      ⟨by rw [inv.left]; omega, _, gstraight _ _ (advance inv fits span).1,
        (advance inv fits span).2⟩) _ _ first
  obtain ⟨xs,empty,_,_,_,total⟩ := fin.suffix
  have eq (n) : price n = scost setup + (nsm n (brC + scost body + brC) + brC) := by
    apply cost_ext <;> simp [price, nsm_get, scost, bcost, brC, mk, setup, body] <;> omega
  rw [shape,eq]
  exact ⟨u,.seq (gstraight _ _ (by simp [GOk,setup,SafeG,Safe])) loop,fin.mem,fin.status,
    by simpa [List.length_eq_zero_iff.mp empty] using total⟩

def image := (lowerA (compile (gen count))).toOption.getD []
theorem lower : lowerA (compile (gen count)) = .ok image := rfl

theorem execute {E s bits p owner epoch x}
    (h : Loaded (request owner epoch bits) p s) (fits : bits.length < 256)
    (span : ∀ j, j < bits.length → Win E (p+j)) (rel : Rel E s x) :
    ∃ u v, Steps (compile (gen count)) 0 s (compile (gen count)).length u (price bits.length) ∧
      XSteps image 0 x 14 v (4+12*bits.length) ∧ fetchX image 14 = some .ret ∧
      Rel E u v ∧ u.mem = s.mem ∧ v.r 8 = 1 ∧ v.r 9 = bits.count true := by
  obtain ⟨u,e,mem,ok,val⟩ := run h fits span
  have isa := sys_correct count e.eval
  have l := lower
  rw [shape] at e l
  obtain ⟨k,hk,v,path,rep,stop⟩ := x64_run_loop rfl rfl l e rel
  have it : k = bits.length := by
    have := congrArg (fun c => c.get .load) hk
    simpa [price,nsm_get,scost,bcost,brC,mk,setup,body] using this.symm
  rw [it, show xs setup = 2 by rfl, show xs body = 9 by rfl,
      show 2 + (bits.length * (9 + 3) + 2) = 4+12*bits.length by omega] at path
  exact ⟨u,v,isa,path,stop,rep,mem,(rep.reg 4 8 rfl).trans ok,(rep.reg 5 9 rfl).trans val⟩

/-- Exact comparison on the same valid input, memory and x64 representation.
The candidate still has a load at every position; no instruction counts are
assumed for either side. Competitors in the last clause have no code oracle. -/
theorem improves {E s bits p owner epoch x}
    (h : Loaded (request owner epoch bits) p s) (fits : bits.length < 256)
    (span : ∀ j, j < bits.length → Win E (p+j)) (rel : Rel E s x) :
    ∃ old new k, XSteps guestProgram 0 x Guest.Low.stop old k ∧
      XSteps image 0 x 14 new (4+12*bits.length) ∧
      old.r 8 = new.r 8 ∧ old.r 9 = new.r 9 ∧
      (∀ a, Win E a → old.m.mem (E.gp+8*a-X86.KBASE) = new.m.mem (E.gp+8*a-X86.KBASE)) ∧
      k = (4+12*bits.length) + (3+9*bits.length+17*bits.count true) ∧
      4+12*bits.length < k ∧
      ∀ q : Query, q.Correct p bits.length → (price bits.length).get .load ≤ (q.run s.mem).2.length := by
  have len : (request owner epoch bits).code.length = bits.length := by simp [request,encode]
  obtain ⟨t,c,k,old,r,_,path,_,_,ok,val,_,frame,_⟩ := guest_loaded h (by rwa [len]) rel
  obtain ⟨_,_,opt,st,total,read,best⟩ := guest_optimal h fits
  obtain ⟨rfl,rfl⟩ := Steps.det (Isa.fetch_end _) r.toSteps opt
  obtain ⟨u,new,_,exec,_,rep,mem,flag,num⟩ := execute h fits span rel
  have kEq := Guest.bitset_price h fits span rel path
  refine ⟨old,new,k,path,exec,?_,by rw [val,total,num],?_,by omega,by omega,?_⟩
  · rw [ok,flag,st]
  · intro a w
    rw [frame a w,rep.mem a w,mem,rel.mem a w]
  · intro q good
    rw [read] at best
    exact best q good

/-- Same public length, but counting instructions in the generic guest reveals
one extra bit of private information even for two one-word requests. -/
theorem variable_cost :
    (∃ x y, XSteps guestProgram 0 x Guest.Low.stop y 28) ∧
    (∃ x y, XSteps guestProgram 0 x Guest.Low.stop y 45) ∧
    (∃ x y, XSteps image 0 x 14 y 16) := by
  obtain ⟨_,_,x,y,h,rel,span,run⟩ := Guest.bitset_witness [false] (by decide)
  obtain ⟨_,_,x',y',_,_,_,run'⟩ := Guest.bitset_witness [true] (by decide)
  obtain ⟨_,z,_,exec,_⟩ := execute h (by decide) (fun j hj => by rw [Nat.zero_add]; exact span j hj) rel
  exact ⟨⟨x,y,run⟩,⟨x',y',run'⟩,⟨x,z,exec⟩⟩

end FormLang.Backend.X64.BitsetPlan
