import FormLang.Architecture.ServicePilotTickDispatch

namespace FormLang.Architecture.ServicePilotTickTlb
open Backend.X64 Dispatch Dispatch.Low
open ServicePilotPublishB (pilotSite)

-- Adapt the private wrapper lemmas to retain Stable at every boundary.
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

private theorem pushed {s : XSt} (e : WrappedEntry s) :
    let u := execL (pro 0) s
    Low.Entry u ∧ u.r RSP = s.r RSP - 48 ∧ Stable s u := by
  obtain ⟨regs,_,_,ctx⟩ := Low.pushes saved s (by decide) e.stack
    (fun k hk => e.stackHit k hk true)
  have eq : execL (pro 0) s = (execL (saved.map .push) s).set GP 0 := by
    rw [pro,execL_append]; rfl
  dsimp only
  rw [eq]
  generalize execL (saved.map .push) s = x at regs ctx ⊢
  refine ⟨⟨?_,?_,?_,?_,?_⟩,?_,⟨ctx.tlb,ctx.cr3,ctx.cpl,ctx.smap,ctx.ac,ctx.pkru⟩⟩
  · simp [GP]
  · simp [regs,RSP,GP]; exact e.sep
  · simp [regs,RSP,GP]; exact ctx.hit e.current
  · simp [regs,RSP,GP]; exact ctx.hit e.peer
  · simp [regs,RSP,GP]; exact ctx.hit e.dest
  · simp [regs,RSP,GP,saved]

private theorem dispatch {s z : XSt} {n : Nat} (e : WrappedEntry s)
    (path : XSteps program 0 s 24 z n) : Stable s z := by
  obtain ⟨entry,sp,ctx⟩ := pushed e
  obtain ⟨v,run,_,p⟩ := Low.run entry
  have vsp := (body_sp run).trans sp
  have hits (a w) (h : Hit s.m a w) : Hit v.m a w := p.hit (ctx.hit h)
  have enough := e.stack
  have popHit (k : Nat) (hk : k < saved.reverse.length) : Hit v.m (v.r RSP + 8*k) false := by
    change k < 6 at hk
    rw [vsp,show s.r RSP - 48 + 8*k = s.r RSP - 8*((5-k)+1) by omega]
    exact hits _ _ (e.stackHit (5-k) (by omega) false)
  obtain ⟨_,_,_,_,stable⟩ := Low.pops saved.reverse v (by decide) (by decide) popHit
  have eq := (ret_det rfl path (wrap run)).1
  rw [eq]
  have mid : Stable (execL (pro 0) s) v := ⟨p.tlb,p.cr3,p.cpl,p.smap,p.ac,p.pkru⟩
  exact ctx.trans (mid.trans stable)

private theorem reload_tlb {z : XSt} {c : BootCallSite.Site} (hit : Hit z.m c.reload false) :
    (BootCallSite.reload c z).m.tlb = z.m.tlb := by
  let a := (exec1 .ret z).set 0 c.reload
  have eq : a.m.reg 0 = c.reload := rfl
  have tr := Low.translate (m := a.m) (a := c.reload) (w := false) hit
  change (exec1 (.ld 0 0) a).m.tlb = _
  simp only [exec1,x86,X86.step,eq,tr]
  rfl

/-- TLB preservation is independent of the peer word. -/
theorem same {x z : XSt} (ready : BootCallSite.Ready x false true)
    (zero : x.m.mem 0x113000 = 0) (r : ServicePilotTickDispatch.Result x z) :
    (BootCallSite.reload pilotSite z).m.tlb = x.m.tlb := by
  obtain ⟨_,e,_,_,_,read⟩ := BootCallSite.prepare ready
  have path := r.path
  rw [ServicePilotSiteRun.issue_eq] at path
  have st := dispatch e path
  have hit : Hit z.m pilotSite.reload false := st.hit read
  exact (reload_tlb (c := pilotSite) (z := z) hit).trans <|
    st.tlb.trans (BootCallSite.issued ready).2.2.2.2.tlb

#print axioms same
end FormLang.Architecture.ServicePilotTickTlb
