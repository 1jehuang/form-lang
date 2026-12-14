import FormLang.Architecture.BootScheduleFrame
import FormLang.Architecture.BootExitSetup

/-! Terminal dispatch on the state left by the reset wrapper. The ABI projection
skips the quota hook and its stack traffic, not the dispatcher. It reuses the
saved job pointer, peer link, translation state, and physical RAM. -/
namespace FormLang.Architecture.ServiceDispatch
open Backend.X64 Dispatch BootPair BootWrapped BootCallSite ServiceCertificate
open Sys.KBootPages (privateByte)
open BootTSS (tenant)

variable {i : Bool} {irq x y z : XSt} {b : Image}

def stage (y : XSt) : XSt :=
  (((y.set RSP (y.r RSP + 24)).set 7 (y.r 3)).set 6 (y.m.mem (y.r 3 + 16))).set 2 0

theorem record (r : Scrub.Low.Result (tenant i) x y) (j : Bool) (d : Nat) (hd : d ≤ 40) :
    y.m.mem (token j+d) = x.m.mem (token j+d) := by
  apply r.frame
  · unfold Scrub.Low.outside
    cases i <;> cases j <;> simp [Scrub.Low.stack,BootTSS.tenant,Sys.KBootPages.root,token] <;> omega
  · intro n hn; cases i <;> cases j <;> simp only [Scrub.Low.first,BootTSS.tenant,Sys.KBootPages.root,token,ite_true,ite_false,Bool.false_eq_true] <;> omega

theorem ready (inc : BootInterrupt.Incoming irq i) (rd : BootExitToReset.Ready i irq x)
    (r : Scrub.Low.Result (tenant i) x y) : Ready (stage y) i false := by
  have ptr := (r.savedRegs 3 (by decide)).trans rd.job
  have link := (record r i 16 (by decide)).trans ((rd.record i 16 (by decide)).trans inc.peer)
  have st := rd.stable.trans r.stable
  have sp : Scrub.Low.stack (tenant i) + 24 = stack i + 8 := by cases i <;> decide
  refine ⟨ptr,?_,rfl,?_,r.df.trans rd.df,fun w => st.hit (inc.stackPage w),
    st.hit (inc.jobs i true),st.hit (inc.jobs (!i) false),fun w => st.hit (inc.resultPage w)⟩
  · change y.m.mem (y.r 3 + 16) = _; rw [ptr,link]
  · change y.r RSP + 24 = _; rw [r.sp,sp]

/-- Memory observed *after* the terminal branch reload. -/
structure Branch (i : Bool) (y z : XSt) (k : Nat) : Prop where
  run : XSteps program 0 (issue service (stage y)) 24 z k
  selected : (reload service z).r 0 = y.m.mem (8*slot (!i))
  pc : nextPC service z = if y.m.mem (8*slot (!i)) = 0 then service.donePC else service.resumePC
  dead : (reload service z).m.mem (8*slot i) = 0
  peer : (reload service z).m.mem (8*slot (!i)) = y.m.mem (8*slot (!i))
  payload : ∀ t a, privateByte t a → (reload service z).m.mem a = y.m.mem a
  metadata : ∀ d, d ∈ [8,16,24,32] → (reload service z).m.mem (token true+d) = y.m.mem (token true+d)

private theorem apart (i : Bool) {t a} (ha : privateByte t a) :
    (a < stack i - 48 ∨ stack i + 8 ≤ a) ∧ a ≠ 8*result ∧ a ≠ 8*slot i := by
  have bounds : ∀ j, let lo := (Sys.KBootPages.root j + 4)*4096
                     let hi := (Sys.KBootPages.root j + 6)*4096
                     (hi ≤ stack i - 48 ∨ stack i + 8 ≤ lo) ∧ 8*result < lo ∧
                     (8*slot i < lo ∨ hi ≤ 8*slot i) := by intro j; cases j <;> cases i <;> decide
  have sep := bounds t
  unfold privateByte at ha
  dsimp only at sep
  omega

private theorem apartRecord (i : Bool) {d : Nat} (hd : d ∈ [8,16,24,32]) :
    (token true+d < stack i - 48 ∨ stack i + 8 ≤ token true+d) ∧
    token true+d ≠ 8*result ∧ token true+d ≠ 8*slot i := by
  simp at hd
  rcases hd with rfl|rfl|rfl|rfl <;> cases i <;> decide

theorem execute (cert : PairedImage.accept b) (h : Ready (stage y) i false) :
    ∃ z k, Branch i y z k := by
  obtain ⟨c,dc,_,_,z,run,_,_,_,ret,branch,pick⟩ := BootCallSite.execute cert h
  rw [(linked cert).1] at dc
  cases dc
  have sel : (Low.view z).mem result = y.m.mem (8*slot (!i)) := by
    rw [pick]; simp [BootDispatch.pick,resume,stage,XSt.set]; exact Eq.symm
  obtain ⟨args,e,sv,_,mem,read⟩ := prepare h
  obtain ⟨_,sp,_⟩ := issued h
  obtain ⟨w,path,stop,_,_,_,_,cells,hits⟩ := Low.wrapped e _ sv
  obtain ⟨rfl,_⟩ := ret_det stop run path
  have frame (a : Nat) (out : a < stack i - 48 ∨ stack i + 8 ≤ a) (nd : a ≠ 8*result) :
      (reload service z).m.mem a = if a = 8*slot i then 0 else y.m.mem a := by
    have safe : Low.Outside (issue service (stage y)) a := by rw [Low.Outside,sp]; exact out
    have cur : (issue service (stage y)).r 7 = slot i := args.1
    have dest : (issue service (stage y)).r 1 = result := args.2.2.2
    have zero : (issue service (stage y)).r 2 = 0 := args.2.2.1
    have ns : a ≠ stack i := by omega
    rw [BootScheduleFrame.reload_mem (site := service) (hits _ _ read),cells _ safe,
      Low.writes,cur,dest,zero,mem]
    simp only [X86.upd,ite_eq_right nd,ite_eq_right ns]; rfl
  rw [sel] at branch
  refine ⟨z,_,run,ret.trans sel,branch,?_,?_,?_,?_⟩
  · rw [frame _ (by cases i <;> decide) (by cases i <;> decide),ite_eq_left rfl]
  · rw [frame _ (by cases i <;> decide) (by cases i <;> decide),ite_eq_right (by cases i <;> decide)]
  · intro t a ha
    have sep := apart i ha
    rw [frame _ sep.1 sep.2.1,ite_eq_right sep.2.2]
  · intro d hd
    have sep := apartRecord i hd
    rw [frame _ sep.1 sep.2.1,ite_eq_right sep.2.2]

end FormLang.Architecture.ServiceDispatch
