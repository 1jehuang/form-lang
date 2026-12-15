import FormLang.Architecture.ServicePlatformYieldStep

namespace FormLang.Architecture.ServicePlatformYieldSpill
open Backend.X64 Dispatch Low BootCallSite

def regs : List Nat := saved

-- Reconstruct the wrapper path locally: wrapped_stable hides the body endpoint.
private theorem extend {P : List XInstr} (post : List XInstr) {a b : Int}
    {s t : XSt} {n : Nat} (h : XSteps P a s b t n) : XSteps (P ++ post) a s b t n := by
  induction h with
  | refl => exact .refl
  | @step pc t i _ _ _ _ hf hn _ ih =>
    refine .step ?_ hn ih
    unfold fetchX at hf ⊢
    split at hf
    · next pos =>
      have lt : pc.toNat < P.length := by
        exact List.getElem?_eq_some_iff.mp hf |>.choose
      rw [ite_eq_left pos,List.getElem?_append_left lt]; exact hf
    · contradiction

private theorem wrap {P : List XInstr} {s t : XSt} {n : Nat}
    (h : XSteps P 0 (execL (pro 0) s) P.length t n) :
    XSteps (wrappedCode P) 0 s (stopPC P) (execL epi t) (7+n+6) := by
  have a : XSteps (wrappedCode P) 0 s 7 (execL (pro 0) s) 7 :=
    run_seq _ (P ++ epi ++ [.ret]) (pro 0) [] s (by simp [wrappedCode]) (by decide)
  have b : XSteps (wrappedCode P) 7 (execL (pro 0) s) (7+P.length : Int) t n := by
    simp only [wrappedCode,List.append_assoc]
    exact (extend (epi ++ [.ret]) h).shift (pro 0)
  have c : XSteps (wrappedCode P) (7+P.length : Int) t (stopPC P) (execL epi t) 6 := by
    have r := run_seq (wrappedCode P) [.ret] epi (pro 0 ++ P) t rfl (by decide)
    simpa [stopPC,show (pro 0).length = 7 by rfl,
      show epi.length = 6 by rfl] using r
  exact (a.trans b).trans c

private theorem body_sp {a b : Int} {s t : XSt} {n : Nat} (h : XSteps body a s b t n) :
    t.r RSP = s.r RSP := by
  induction h with
  | refl => rfl
  | @step pc t i _ _ _ _ hf _ _ ih =>
    rw [ih]
    have mem : i ∈ body := by
      unfold fetchX at hf
      split at hf
      · obtain ⟨_,eq⟩ := List.getElem?_eq_some_iff.mp hf
        rw [← eq]; exact List.getElem_mem _
      · contradiction
    simp only [body,List.mem_cons,List.mem_nil_iff,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      first | rfl | (simp only [exec1,x86,X86.step]; split <;> rfl)

private theorem slots {s z : XSt} (e : WrappedEntry s)
    (h : XSteps program 0 s 24 z 22) : ∀ i (hi : i < regs.length),
    z.m.mem (s.r RSP - 8*(i+1)) = s.r regs[i] := by
  obtain ⟨rs,words,_,ctx⟩ := Low.pushes saved s (by decide) e.stack
    (fun k hk => e.stackHit k hk true)
  have eq : execL (pro 0) s = (execL (saved.map .push) s).set GP 0 := by
    rw [pro,execL_append]; rfl
  generalize execL (saved.map .push) s = t at rs words ctx eq
  have en : Low.Entry (t.set GP 0) := by
    refine ⟨?_,?_,?_,?_,?_⟩
    · simp [GP]
    · simp [rs,RSP,GP]; exact e.sep
    · simp [rs,RSP,GP]; exact ctx.hit e.current
    · simp [rs,RSP,GP]; exact ctx.hit e.peer
    · simp [rs,RSP,GP]; exact ctx.hit e.dest
  obtain ⟨v,path,mem,p⟩ := Low.run en
  have sp : v.r RSP = s.r RSP - 48 := (body_sp path).trans (by simp [rs,RSP,GP,saved])
  rw [← eq] at path
  have run : XSteps program 0 s 24 (execL epi v) _ := wrap (P := body) (s := s) path
  obtain ⟨rfl,_⟩ := ret_det (by rfl : fetchX program 24 = some .ret) h run
  have enough := e.stack
  have hit (k : Nat) (hk : k < saved.reverse.length) : Low.Hit v.m (v.r RSP + 8*k) false := by
    change k < 6 at hk
    rw [sp,show s.r RSP - 48 + 8*k = s.r RSP - 8*((5-k)+1) by omega]
    exact p.hit (ctx.hit (e.stackHit (5-k) (by omega) false))
  obtain ⟨_,_,_,pm,_⟩ := Low.pops saved.reverse v (by decide) (by decide) hit
  intro i hi
  have cur := e.curOut
  have dst := e.destOut
  unfold Outside at cur dst
  change i < 6 at hi
  rw [epi,pm,mem]
  simp only [writes,show (t.set GP 0).r 1 = s.r 1 by simp [rs,GP,RSP],
    show (t.set GP 0).r 7 = s.r 7 by simp [rs,GP,RSP],X86.upd,
    ite_eq_right (show s.r RSP - 8*(i+1) ≠ 8*s.r 1 by omega),
    ite_eq_right (show s.r RSP - 8*(i+1) ≠ 8*s.r 7 by omega)]
  exact words i hi

private theorem issue_saved {x : XSt} {i : Bool} (r : BootCallSite.Ready x i true)
    (q : Nat) (hq : q ∈ regs) : (issue service x).r q = x.r q := by
  have hit : Low.Hit (arguments service x).m ((arguments service x).r RSP - 8) true := by
    change Low.Hit _ (x.r RSP - 8) true
    rw [r.sp,Nat.add_sub_cancel]
    exact r.page true
  have keep := (call_step (arguments service x) service.returnPC hit).2.1
  unfold issue
  rw [keep q (by simp [regs,saved] at hq; unfold RSP; omega)]
  simp [regs,saved] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

private theorem reload_sp {z : XSt} {c : Site} (hit : Low.Hit z.m c.reload false) :
    (reload c z).r RSP = z.r RSP + 8 := by
  let a := (exec1 .ret z).set 0 c.reload
  have eq : a.m.reg 0 = c.reload := rfl
  have tr := Low.translate (m := a.m) (a := c.reload) (w := false) hit
  change (exec1 (.ld 0 0) a).r RSP = _
  simp only [exec1,x86,X86.step,eq,tr]; rfl

/-- The peer dispatch leaves the caller's return PC and all six saves in memory. -/
theorem spills_at {x z : XSt} (i : Bool) (r : BootCallSite.Ready x i true)
    (h : XSteps Dispatch.program 0 (issue service x) 24 z 22) :
    (reload service z).r RSP = BootInterrupt.frame i ∧ (reload service z).m.mem (BootWrapped.stack i) = 0x100326 ∧
    ∀ j (hj : j < regs.length), (reload service z).m.mem (BootWrapped.stack i - 8*(j+1)) = x.r regs[j] := by
  obtain ⟨_,en,sv,ra,_,dest⟩ := BootCallSite.prepare r
  have sp : (issue service x).r RSP = BootWrapped.stack i := (issued r).2.1
  have keep := issue_saved r
  generalize issue service x = s at en sv ra dest sp keep h
  have words := slots en h
  obtain ⟨v,path,stop,zsp,_,ret,_,_,stable⟩ := Low.wrapped_stable en _ sv
  obtain ⟨rfl,_⟩ := ret_det stop h path
  have hit : Low.Hit z.m service.reload false := stable.hit dest
  rw [reload_sp (c := service) hit,BootRestore.reload_memory (z := z) (c := service) hit,zsp,sp]
  rw [zsp,sp] at ret
  rw [sp] at words ra
  refine ⟨rfl,ret.trans ra,?_⟩
  intro j hj
  exact (words j hj).trans (keep _ (List.getElem_mem hj))

theorem spills {x z : XSt} (r : BootCallSite.Ready x false true)
    (h : XSteps Dispatch.program 0 (issue service x) 24 z 22) :
    (reload service z).r RSP = 0x10cf50 ∧ (reload service z).m.mem 0x10cf48 = 0x100326 ∧
    ∀ i (hi : i < regs.length), (reload service z).m.mem (0x10cf48 - 8*(i+1)) = x.r regs[i] := by
  exact spills_at false r h

end FormLang.Architecture.ServicePlatformYieldSpill
