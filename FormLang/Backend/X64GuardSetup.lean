import FormLang.Backend.X64GuardBase
import FormLang.Backend.X64Abi

/-! Register-only setup for the fixed-pointer TSO CFG. An incoming pointer
home contains a word index, not an already shifted byte address. R15 is
reserved scratch, cleared at handoff to match the compiler's exact register
file. No user data memory access or flag change is required. -/
namespace FormLang.Backend.X64.TsoCfg.Base
open Sys.Tso Control.Fence

private def owner (q : Nat) := (List.range 22).find? (fun r => homeO r == some q)

def pointers (ptr : Mask) : List Nat :=
  (List.range 16).filter fun q => ((owner q).map ptr).getD false

def setup (gp : Nat) (ptr : Mask) : List XInstr :=
  .movI GP gp :: ((pointers ptr).map (fun q => .leaS q GP q) ++ [.movI GP 0])

private theorem mapped {q r} (eq : owner q = some r) : homeO r = some q := by
  unfold owner at eq
  have flag := List.find?_some eq
  exact beq_iff_eq.mp flag

private theorem valid {q ptr} (mem : q ∈ pointers ptr) : q < 16 ∧ q ≠ RSP ∧ q ≠ GP := by
  obtain ⟨_,flag⟩ := List.mem_filter.mp mem
  cases e : owner q with
  | none => simp [e] at flag
  | some r =>
    obtain ⟨lt,sp,_,_,gp⟩ := homeO_ne (mapped e)
    exact ⟨lt,sp,gp⟩

private theorem scan (gp : Nat) (qs : List Nat) (x : XSt) (base : x.r GP = gp)
    (unique : qs.Nodup) (ok : ∀ q ∈ qs, q ≠ GP) :
    let y := execL (qs.map fun q => .leaS q GP q) x
    y.m.mem = x.m.mem ∧ y.zf = x.zf ∧ y.cf = x.cf ∧
    ∀ q, y.r q = if q ∈ qs then gp + 8*x.r q else x.r q := by
  induction qs generalizing x with
  | nil => simp [execL]
  | cons a qs ih =>
    obtain ⟨notin,tail⟩ := List.nodup_cons.mp unique
    have ne := ok a (.head _)
    let v := x.set a (gp + 8*x.r a)
    have step : exec1 (.leaS a GP a) x = v := by simp [exec1,base,v]
    have ind := ih v (by simp [v,Ne.symm ne,base]) tail (fun q h => ok q (.tail _ h))
    simp only [List.map_cons,execL,List.foldl_cons,step] at ind ⊢
    refine ⟨ind.1,ind.2.1,ind.2.2.1,?_⟩
    intro q
    rw [ind.2.2.2 q]
    by_cases eq : q = a <;> simp [v,eq,notin]

private theorem files (gp : Nat) (ptr : Mask) (r : Nat → Nat) (q : Nat) :
    Homes.initRegs (file gp ptr r) q =
      if q ∈ pointers ptr then gp + 8*Homes.initRegs r q else Homes.initRegs r q := by
  unfold Homes.initRegs
  change (match owner q with | some i => file gp ptr r i | none => 0) = _
  unfold pointers
  cases eq : owner q with
  | none => unfold owner at eq; simp [eq,owner]
  | some i =>
    have lt := (homeO_ne (mapped eq)).1
    unfold owner at eq
    cases h : ptr i <;> simp [file,TsoRefine.va,owner,eq,h,lt]

theorem setup_run {gp ptr s m} (h : Ready gp ptr s m) (u : Control.Cpu) (hu : u ∈ s.cpus)
    (x : XSt) (initial : x.r = Homes.initRegs u.regs) :
    let y := execL (setup gp ptr) x
    y.r = Homes.initRegs (file gp ptr u.regs) ∧ y.m.mem = x.m.mem ∧ y.zf = x.zf ∧ y.cf = x.cf ∧
      ∀ q ∈ pointers ptr, gp + 8*x.r q + 7 < W64 := by
  have ind := scan gp (pointers ptr) (x.set GP gp) (by simp)
    (List.nodup_range.filter _) (fun _ mem => (valid mem).2.2)
  have eq : execL (setup gp ptr) x =
      (execL ((pointers ptr).map fun q => .leaS q GP q) (x.set GP gp)).set GP 0 := by
    rw [setup,show ∀ i p, execL (i::p) x = execL p (exec1 i x) from fun _ _ => rfl,
      execL_append]; rfl
  simp only [eq,set_mem,set_zf,set_cf]
  refine ⟨?_,ind.1,ind.2.1,ind.2.2.1,?_⟩
  · funext q
    rw [set_r,ind.2.2.2 q]
    by_cases isGP : q = GP
    · subst q; rw [ite_eq_left rfl]; rfl
    · rw [ite_eq_right isGP,set_r,ite_eq_right isGP,initial,files]
  · intro q mem
    obtain ⟨_,flag⟩ := List.mem_filter.mp mem
    cases e : owner q with
    | none => simp [e] at flag
    | some i =>
      simp [e] at flag
      rw [initial,Homes.initRegs,show (List.range 22).find? (fun r => homeO r == some q) = _ from e]
      exact h.addresses u hu i flag

private theorem seq (gp ptr) : ∀ i ∈ setup gp ptr, isSeq i = true := by
  intro i hi
  simp only [setup,List.mem_cons,List.mem_append,List.mem_map,List.not_mem_nil,or_false] at hi
  rcases hi with rfl | ⟨q,_,rfl⟩ | rfl <;> rfl

private theorem wellFormed {gp : Nat} (bound : gp < W64) (ptr : Mask) :
    ∀ i ∈ setup gp ptr, XOk i := by
  intro i hi
  simp only [setup,List.mem_cons,List.mem_append,List.mem_map,List.not_mem_nil,or_false] at hi
  rcases hi with rfl | ⟨q,hq,rfl⟩ | rfl
  · exact ⟨by decide,bound⟩
  · have ok := valid hq
    exact ⟨ok.1,by decide,ok.1,ok.2.1⟩
  · exact ⟨by decide,by decide⟩

/-- Reject an unencodable base even if the mask happens to be empty. -/
def emitSetup (gp : Nat) (ptr : Mask) : Option (List UInt8) :=
  if gp < W64 && gp % 8 == 0 then (encFrom (setup gp ptr) 0 (setup gp ptr)).toOption else none

theorem setup_decoded {gp ptr bs} (accepted : emitSetup gp ptr = some bs) :
    let code := setup gp ptr
    gp < W64 ∧ gp % 8 = 0 ∧ bs.length = bpos code code.length ∧
    ∀ k (hk : k < code.length),
      dec ((bs.map UInt8.toNat).drop (bpos code k)) = some (code[k],blen code[k]) := by
  intro code
  unfold emitSetup at accepted
  split at accepted
  · rename_i ok
    simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at ok
    cases eq : encFrom code 0 code with
    | error => rw [eq] at accepted; cases accepted
    | ok text =>
      rw [eq] at accepted; cases accepted
      obtain ⟨len,each⟩ := encodeAll_dec eq (wellFormed ok.1 ptr)
      refine ⟨ok.1,ok.2,len,?_⟩
      intro k hk
      have hs := seq gp ptr _ (List.getElem_mem hk)
      have rel := (each k hk).1
      change isSeq code[k] = true at hs
      cases i : code[k] <;> rw [i] at hs rel <;> first | exact rel | cases hs
  · contradiction

/-- Execute the setup in front of any suffix. Its endpoint equals the
physical register file used by the guarded CFG compiler, not merely the
values of the address registers. -/
theorem handoff {gp ptr s m bs} (h : Ready gp ptr s m) (accepted : emitSetup gp ptr = some bs)
    (u : Control.Cpu) (hu : u ∈ s.cpus) (x : XSt) (initial : x.r = Homes.initRegs u.regs)
    (body : List XInstr) :
    let y := execL (setup gp ptr) x
    XSteps (setup gp ptr ++ body) 0 x (setup gp ptr).length y ((pointers ptr).length + 2) ∧
    y.r = (Homes.allocateCpu (cpu gp ptr u)).regs ∧ y.m.mem = x.m.mem ∧
    y.zf = x.zf ∧ y.cf = x.cf ∧ y.df = x.df ∧ gp < W64 ∧
    ∀ q ∈ pointers ptr, gp + 8*x.r q + 7 < W64 := by
  obtain ⟨regs,mem,z,c,bound⟩ := setup_run h u hu x initial
  refine ⟨?_,regs,mem,z,c,execL_df _ _,(setup_decoded accepted).1,bound⟩
  have run := run_seq (setup gp ptr ++ body) body (setup gp ptr) [] x rfl (seq gp ptr)
  simpa [setup,Nat.add_assoc] using run

/-- Execute setup once per CPU before concurrent scheduling. Offsets in the
body are relative to the start of that body, not the setup fragment. -/
def launchCpu (gp : Nat) (ptr : Mask) (u : Control.Cpu) : Cpu :=
  let v := execL (setup gp ptr) (flags (Homes.initRegs u.regs) false)
  {compileCpu (instrument (Homes.allocateCpu u)) with regs := v.r, zf := v.zf}

def launch (gp : Nat) (ptr : Mask) (s : Control.Machine) (m : Nat → Nat) : Machine :=
  ⟨s.cpus.map (launchCpu gp ptr),m⟩

theorem launch_eq {gp ptr s m} (h : Ready gp ptr s m) (empty : ∀ u ∈ s.cpus, u.buf = []) :
    launch gp ptr s m = compileMachine (transform (Homes.allocate (prepare gp ptr s m))) := by
  simp only [launch,compileMachine,transform,Homes.allocate,prepare,List.map_map]
  congr 1
  apply List.map_congr_left
  intro u hu
  obtain ⟨regs,_,zf,_⟩ := setup_run h u hu (flags (Homes.initRegs u.regs) false) rfl
  simp only [launchCpu,regs,zf,Function.comp_apply,instrument,Homes.allocateCpu,cpu,
    compileCpu,empty u hu,TsoRefine.liftQ,List.map_nil]
  rfl

/-- Entry is computed by executing the register setup, not supplied as an
already scaled register file. No concurrent steps are hidden inside setup. -/
theorem launch_trace {gp ptr s m xs code bs} (h : Ready gp ptr s m)
    (ok : emitSetup gp ptr = some bs) (images : Homes.Images s code)
    (empty : ∀ u ∈ s.cpus, u.buf = []) (tr : Prefix.Trace Step (launch gp ptr s m) xs) :
    bs.length = bpos (setup gp ptr) (setup gp ptr).length ∧
    ∃ ss, Prefix.Trace Sample s ss ∧ Prefix.Aligned (Observes gp ptr) ss xs ∧
      ∀ x ∈ xs, ∀ j (hx : j < x.cpus.length) (_hs : j < s.cpus.length) rd ra,
        fetch x.cpus[j] = some (.ld rd ra) → x.cpus[j].buf = [] ∧
        dec (((code j).map UInt8.toNat).drop (bpos x.cpus[j].image x.cpus[j].pc.toNat)) =
          some (.ld rd ra,blen (.ld rd ra)) := by
  rw [launch_eq h empty] at tr
  obtain ⟨⟨ss,path,rel⟩,drain⟩ := checked_trace h images tr
  exact ⟨(setup_decoded ok).2.2.1,ss,path,rel,drain empty⟩

end FormLang.Backend.X64.TsoCfg.Base
