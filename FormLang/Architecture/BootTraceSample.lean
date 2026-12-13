import FormLang.Architecture.BootInterrupt
import FormLang.Architecture.BootReportHistory

/-! Snapshot at the reporting CALL. The timer bypasses this call, so its
snapshot is counterfactual. No UART behavior or progress is assumed. -/
namespace FormLang.Architecture.BootTraceSample
open Backend.X64 Backend.X64.Dispatch BootPair BootWrapped BootInterrupt

variable {x : XSt} {i : Bool} {image : ByteArray}

def physical (i : Bool) : Nat := if i then 0x111000 else 0x107000

def offset (i : Bool) := token i + 24 - 0x100000 + 0x1000

/-- Loader and subsequent preservation obligation, only for the current job. -/
def Metadata (x : XSt) (i : Bool) (image : ByteArray) :=
  (x.m.mem (token i + 24), BitVec.ofNat 64 (x.m.mem (token i + 32))) =
    Receipt.job image (offset i)

theorem metadata_eq (cert : Receipt.accept image) (loaded : Metadata x i image) :
    x.m.mem (token i + 24) = physical i ∧
    BitVec.ofNat 64 (x.m.mem (token i + 32)) = BootReportHistory.address i := by
  have job : Receipt.job image (offset i) = (physical i, BootReportHistory.address i) := by
    cases i
    · exact (Receipt.jobs cert).1
    · exact (Receipt.jobs cert).2
  exact Prod.mk.inj (loaded.trans job)

def entry (x : XSt) (ra : Nat) :=
  let y := save x
  BootCallSite.call (y.set 3 (y.m.mem current)) ra

def sample (x : XSt) (ra : Nat) : Receipt.Frame :=
  let y := entry x ra
  let p := y.m.mem (y.r 3 + 24)
  ⟨BitVec.ofNat 64 (y.m.mem (y.r RSP + 128)), BitVec.ofNat 64 (y.m.mem (y.r 3 + 32)),
   BitVec.ofNat 64 (y.m.mem p), BitVec.ofNat 64 (y.m.mem (p + 8))⟩

private theorem outside (h : Incoming x i) : Low.Stable x (save x) ∧
    ∀ p, p < frame i ∨ x.r RSP ≤ p → (save x).m.mem p = x.m.mem p := by
  have sp : (cld x).r RSP = frame i + 120 := h.sp
  have hits (k) (hk : k < regs.length) : Low.Hit (cld x).m ((cld x).r RSP - 8*(k+1)) true := by
    rw [sp]; change k < 15 at hk
    have eq : frame i + 120 - 8*(k+1) = frame i + (120 - 8*(k+1)) := by omega
    rw [eq]; exact (BootInterrupt.operand_hits h).2.2 true _ (by omega)
  have bound : 8*regs.length ≤ (cld x).r RSP := by rw [sp]; change 120 ≤ _; omega
  obtain ⟨_,_,rest,ctx⟩ := Low.pushes regs (cld x) (by decide) bound hits
  rw [sp,show 8*regs.length = 120 from rfl,Nat.add_sub_cancel] at rest
  unfold save
  generalize execL (regs.map .push) (cld x) = y at ctx rest ⊢
  rw [h.sp]; exact ⟨⟨ctx.tlb,ctx.cr3,ctx.cpl,ctx.smap,ctx.ac,ctx.pkru⟩,rest⟩

structure Layout (x y : XSt) (i : Bool) : Prop where
  sp : y.r RSP = stack i
  job : y.r 3 = token i
  vector : y.m.mem (y.r RSP + 128) = x.m.mem (x.r RSP)
  below : ∀ p, p < stack i → y.m.mem p = x.m.mem p
  stable : Low.Stable x y

theorem layout (h : Incoming x i) (ra : Nat) : Layout x (entry x ra) i := by
  have saved := save_correct h
  obtain ⟨stable,rest⟩ := outside h
  unfold entry
  generalize save x = y at saved stable rest ⊢
  let a := y.set 3 (y.m.mem current)
  have sp : (a.set 0 ra).r RSP - 8 = stack i := by
    change y.r RSP - 8 = _
    rw [saved.sp,BootInterrupt.frame,Nat.add_sub_cancel]
  have hit : Low.Hit (a.set 0 ra).m ((a.set 0 ra).r RSP - 8) true := by
    rw [sp]; exact saved.stackPage true
  have pr := Low.pushSlot (r := 0) (by decide) hit
  change Layout x ((exec1 (.push 0) (a.set 0 ra)).set 0 (a.r 0)) i
  generalize exec1 (.push 0) (a.set 0 ra) = v at pr ⊢
  obtain ⟨rsp,reg,mem,ctx⟩ := pr
  rw [sp] at rsp mem
  have stable' : Low.Stable y (v.set 0 (a.r 0)) :=
    ⟨ctx.tlb,ctx.cr3,ctx.cpl,ctx.smap,ctx.ac,ctx.pkru⟩
  refine ⟨rsp,(reg 3 (by decide)).trans saved.active,?_,?_,stable.trans stable'⟩
  · change v.m.mem (v.r RSP + 128) = _
    rw [rsp,mem,X86.upd,ite_eq_right (by omega)]
    rw [show stack i + 128 = frame i + 120 by unfold BootInterrupt.frame; omega]
    exact saved.fields 0
  · intro p hp
    change v.m.mem p = _
    rw [mem,X86.upd,ite_eq_right (by omega)]
    exact rest p (.inl (by unfold BootInterrupt.frame; omega))

/-- Both entire qwords fit within one page, below the current job and
stack. In particular neither the save nor the CALL can alias them. -/
theorem read_bounds (i : Bool) : physical i % 4096 = 0 ∧
    physical i + 16 ≤ token i ∧ token i + 40 ≤ stack i ∧
    stack i + 136 ≤ X86.KBASE ∧
    X86.vpn (physical i + 15) = X86.vpn (physical i) := by
  cases i <;> decide

private theorem below (i : Bool) : token i + 24 < stack i ∧ token i + 32 < stack i ∧
    physical i < stack i ∧ physical i + 8 < stack i := by
  obtain ⟨_,a,b,_⟩ := read_bounds i
  omega

theorem agreement (h : Incoming x i) (cert : Receipt.accept image)
    (loaded : Metadata x i image) (ra : Nat) :
    sample x ra = ⟨BitVec.ofNat 64 (x.m.mem (x.r RSP)), BootReportHistory.address i,
      BitVec.ofNat 64 (x.m.mem (physical i)), BitVec.ofNat 64 (x.m.mem (physical i + 8))⟩ := by
  obtain ⟨ptr,id⟩ := metadata_eq cert loaded
  obtain ⟨a,b,c,d⟩ := below i
  have l := layout h ra
  unfold sample
  generalize entry x ra = y at l ⊢
  dsimp only
  rw [l.vector,l.job,l.below _ a,ptr,l.below _ b,id,l.below _ c,l.below _ d]

/-- The response page needs an additional identity read translation. The
stack and job translations already follow from the interrupt contract. -/
theorem operand_hits (h : Incoming x i) (cert : Receipt.accept image)
    (loaded : Metadata x i image) (aliasHit : Low.Hit x.m (physical i) false) (ra : Nat) :
    let y := entry x ra
    let p := y.m.mem (y.r 3 + 24)
    Low.Hit y.m (y.r RSP + 128) false ∧ Low.Hit y.m (y.r 3 + 24) false ∧
    Low.Hit y.m (y.r 3 + 32) false ∧ p = physical i ∧
    Low.Hit y.m p false ∧ Low.Hit y.m (p + 8) false := by
  have l := layout h ra
  generalize entry x ra = y at l ⊢
  dsimp only
  rw [l.sp,l.job,l.below _ (below i).1,(metadata_eq cert loaded).1]
  obtain ⟨_,jobs,fields⟩ := BootInterrupt.operand_hits h
  refine ⟨l.stable.hit ?_,l.stable.hit (jobs false _ (by decide)),
    l.stable.hit (jobs false _ (by decide)),rfl,l.stable.hit aliasHit,l.stable.hit ?_⟩
  · rw [show stack i + 128 = BootInterrupt.frame i + 120 by unfold BootInterrupt.frame; omega]
    exact fields false _ (by decide)
  · exact same_page aliasHit (by cases i <;> decide) (by cases i <;> decide)

/-- Project one native load with its effective address in a temporary.
Each operand is evaluated on the same snapshot, not a trace of cache effects. -/
def load (y : XSt) (a : Nat) := (exec1 (.ld 0 14) (y.set 14 a)).r 0

private theorem load_eq {y : XSt} {a : Nat} (hit : Low.Hit y.m a false) :
    load y a = y.m.mem a := by
  rw [load,Low.load y 0 a hit]; rfl

theorem sample_loads (h : Incoming x i) (cert : Receipt.accept image)
    (loaded : Metadata x i image) (aliasHit : Low.Hit x.m (physical i) false) (ra : Nat) :
    let y := entry x ra
    let p := load y (y.r 3 + 24)
    sample x ra = ⟨BitVec.ofNat 64 (load y (y.r RSP + 128)),
      BitVec.ofNat 64 (load y (y.r 3 + 32)), BitVec.ofNat 64 (load y p),
      BitVec.ofNat 64 (load y (p + 8))⟩ := by
  have hits := operand_hits h cert loaded aliasHit ra
  unfold sample
  generalize entry x ra = y at hits ⊢
  obtain ⟨vec,ptr,id,_,ok,val⟩ := hits
  dsimp only
  rw [load_eq vec,load_eq ptr,load_eq id,load_eq ok,load_eq val]

/-- No truncation when the three incoming natural-valued words fit in a
qword. No assumption that the response is canonical or even an exit. -/
theorem exact_words (h : Incoming x i) (cert : Receipt.accept image)
    (loaded : Metadata x i image) (ra : Nat) (hv : x.m.mem (x.r RSP) < 2^64)
    (ho : x.m.mem (physical i) < 2^64) (hd : x.m.mem (physical i + 8) < 2^64) :
    let f := sample x ra
    f.vector.toNat = x.m.mem (x.r RSP) ∧ f.slot = BootReportHistory.address i ∧
    f.ok.toNat = x.m.mem (physical i) ∧ f.value.toNat = x.m.mem (physical i + 8) := by
  rw [agreement h cert loaded]
  simp [Nat.mod_eq_of_lt hv,Nat.mod_eq_of_lt ho,Nat.mod_eq_of_lt hd]

end FormLang.Architecture.BootTraceSample
