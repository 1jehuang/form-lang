import Lean
import FormLang.Backend.X64TsoCfgGpMemory

/-! Dynamic GP-relative addresses: the load address is computed at runtime by
`add`, and a peer overwrites the target word between LEA and MOV. -/
namespace FormLang.Backend.X64.TsoCfg.Gp.Regression
open Isa Sys.Tso
open TsoRefine (va liftQ view)

private def zero : Nat → Nat := fun _ => 0
def prog : List Control.Instr :=
  [.effect (.basic (.li 1 3)), .effect (.basic (.add 2 1 1)),
   .effect (.basic (.ld 3 2)), .effect (.basic (.st 2 3))]

example : lower prog =
    [.movI 1 3, .lea 2 1 1, .leaS T GP 2, .ld 3 T, .leaS T GP 2, .st T 3] := rfl
example : prog.all clean = true := rfl
example : clean (.effect (.basic (.ld T 2))) = false := rfl
example : clean (.effect (.basic (.st GP 1))) = false := rfl

def m0 : Nat → Nat := upd zero 4144 5
def src : Control.Machine := ⟨[⟨prog,0,zero,[]⟩],view 4096 m0⟩

private def Good (d : Control.Machine) : Prop :=
  (∀ a, d.mem a < W64) ∧ ∀ t ∈ d.cpus, t.image = prog ∧ t.regs 1 ≤ 3 ∧ t.regs 2 ≤ 6 ∧
    (∀ a, t.regs a < W64) ∧ ∀ w ∈ t.buf, w.2 < W64

private theorem small {v : Nat} (h : v ≤ 6) : v < W64 := by unfold W64; omega

private theorem local_good {t m u n} (mem : ∀ a, m a < W64)
    (h : t.image = prog ∧ t.regs 1 ≤ 3 ∧ t.regs 2 ≤ 6 ∧ (∀ a, t.regs a < W64) ∧
      ∀ w ∈ t.buf, w.2 < W64) (act : Control.Local t m u n) :
    (∀ a, n a < W64) ∧ u.image = prog ∧ u.regs 1 ≤ 3 ∧ u.regs 2 ≤ 6 ∧
      (∀ a, u.regs a < W64) ∧ ∀ w ∈ u.buf, w.2 < W64 := by
  obtain ⟨img,r1,r2,regs,buf⟩ := h
  cases act with
  | @effect p pc r b m o r' b' n hp ex =>
    simp only at img r1 r2 regs buf; subst img
    rcases pc with _|_|_|_|pc <;> simp [prog] at hp <;> subst hp <;>
      simp only [Sys.Tso.exec1,Option.some.injEq,Prod.mk.injEq] at ex <;>
      obtain ⟨rfl,rfl,rfl⟩ := ex
    · refine ⟨mem,rfl,by simp [upd],by simp [upd]; omega,fun a => ?_,buf⟩
      simp only [upd]; split; exact small (by omega); exact regs a
    · refine ⟨mem,rfl,by simp [upd]; omega,by simp [upd]; omega,fun a => ?_,buf⟩
      simp only [upd]; split; exact small (by omega); exact regs a
    · refine ⟨mem,rfl,by simp [upd]; omega,by simp [upd]; omega,fun a => ?_,buf⟩
      simp only [upd]; split
      · exact readB_bound buf mem
      · exact regs a
    · refine ⟨mem,rfl,r1,r2,regs,fun w hw => ?_⟩
      rcases List.mem_append.mp hw with old | last
      · exact buf w old
      · simp at last; subst last; exact regs 3
  | @branch p pc r b m a target hp =>
    simp only at img; subst img; rcases pc with _|_|_|_|pc <;> simp [prog] at hp
  | @jump p pc r b m target hp =>
    simp only at img; subst img; rcases pc with _|_|_|_|pc <;> simp [prog] at hp
  | flush =>
    refine ⟨fun a => ?_,img,r1,r2,regs,fun w hw => buf w (.tail _ hw)⟩
    simp only [upd]; split
    · exact buf _ (.head _)
    · exact mem a

private theorem good_step {d e} (h : Good d) (s : SourceStep d e) : Good e := by
  rcases s with (rfl | ⟨i,hi,u,n,act,rfl⟩) | ⟨cpus,words⟩
  · exact h
  · have post := local_good h.1 (h.2 _ (List.getElem_mem hi)) act
    refine ⟨post.1,fun v hv => ?_⟩
    rcases List.mem_or_eq_of_mem_set hv with old | rfl
    · exact h.2 _ old
    · exact post.2
  · exact ⟨words,cpus ▸ h.2⟩

private theorem good_fit {d} (h : Good d) : ∀ t ∈ d.cpus, Fits 4096 t d.mem := by
  intro t ht o hp
  obtain ⟨img,r1,r2,regs,buf⟩ := h.2 t ht
  rw [img] at hp
  rcases hpc : t.pc with _|_|_|_|pc <;> simp [prog,hpc] at hp <;> subst hp <;>
    simp only [Supported,EffectFits,true_and,va]
  · decide
  · unfold W64; omega
  · exact ⟨by unfold W64; omega,readB_bound buf h.1⟩
  · exact ⟨by unfold W64; omega,regs 3⟩

private theorem initial : Good src := by
  refine ⟨fun a => ?_,?_⟩
  · simp only [src,view,m0,upd,zero]; split <;> decide
  · intro t ht; simp [src] at ht; subst ht
    exact ⟨rfl,by simp [zero],by simp [zero],fun _ => by simp [zero,W64],by simp⟩

theorem safe : Safe 4096 src := safe_of_inv Good initial good_step good_fit

/-- Peer overwrites native byte 4144 (source word 6) with 99 after the LEA. -/
def peer : Nat → Nat := upd m0 4144 99

private theorem single {u v m n} (act : Local u m v n) :
    Step ⟨[u],m⟩ ⟨[v],n⟩ := ⟨0,by simp,v,n,act,rfl⟩

theorem dynamic :
    ∃ xs, Prefix.Trace EnvStep (compileMachine 4096 src m0) xs ∧
      (∃ y ∈ xs, y.cpus.head?.map (fun u => u.regs 3) = some 99) ∧
      ∃ cs, Prefix.Trace SourceStep src cs ∧ ∃ d ∈ cs, ∃ t ∈ d.cpus, t.regs 3 = 99 := by
  let x0 := compileMachine 4096 src m0
  let a := x0.cpus[0]
  let b := {a with pc := a.pc+1, regs := upd a.regs 1 (3 % W64)}
  let c := {b with pc := b.pc+1, regs := upd b.regs 2 ((b.regs 1 + b.regs 1) % W64)}
  let e := {c with pc := c.pc+1, regs := upd c.regs T ((c.regs GP + 8*c.regs 2) % W64)}
  let f := {e with pc := e.pc+1, regs := upd e.regs 3 (readB e.buf peer (e.regs T) % W64)}
  let xs : List Machine := [x0,⟨[b],m0⟩,⟨[c],m0⟩,⟨[e],m0⟩,⟨[e],peer⟩,⟨[f],peer⟩]
  have tr : Prefix.Trace EnvStep x0 xs := by
    have s1 : Local a m0 b m0 := .issue (.data (i := .movI 1 3) (by decide +kernel) .imm)
    have s2 : Local b m0 c m0 := .issue (.data (i := .lea 2 1 1) (by decide +kernel) .add)
    have s3 : Local c m0 e m0 := .issue (.data (i := .leaS T GP 2) (by decide +kernel) .addr)
    have s5 : Local e peer f peer := .issue (.data (i := .ld 3 T) (by decide +kernel) .load)
    have w : EnvStep ⟨[e],m0⟩ ⟨[e],peer⟩ := Or.inr ⟨rfl,fun i => by
      simp only [peer,m0,upd,zero]; split <;> (try split) <;> decide⟩
    exact .next (Or.inl (single s1)) (.next (Or.inl (single s2)) (.next (Or.inl (single s3))
      (.next w (.next (Or.inl (single s5)) (.stop _)))))
  obtain ⟨cs,run,aligned⟩ := compile_trace (by intro t ht; simp [src] at ht; subst ht; rfl)
    rfl safe tr
  have last : (⟨[f],peer⟩ : Machine) ∈ xs := by simp [xs]
  obtain ⟨d,hd,rel⟩ := aligned.right_mem _ last
  have h0 : 0 < d.cpus.length := by rw [rel.len]; simp
  have m := rel.cpu 0 h0 (by simp)
  refine ⟨xs,tr,⟨_,last,by decide +kernel⟩,cs,run,d,hd,_,List.getElem_mem h0,?_⟩
  have regs : ∀ {t u}, Match 4096 t u → ∀ a, a ≠ T → a ≠ GP → u.regs a = t.regs a := by
    intro t u h a ht hg
    cases h with
    | start _ r => exact r.data a ht hg
    | tested _ r _ => exact r.data a ht hg
    | addressed _ r _ _ _ => exact r.data a ht hg
  rw [← regs m 3 (by decide) (by decide)]
  decide +kernel

/-- Control: the direct-cell CFG compiler would load from byte 6, not the
GP-relative byte 4144 that holds source word 6. -/
example : TsoCfg.lower prog ≠ lower prog := by decide +kernel
example : va 4096 6 = 4144 := rfl
example : clean (.branchZero T 0) = false := rfl

/-- The source-level `Safe` proof above drives the whole allocated, fenced,
GP-relative pipeline: no numeric obligation is stated on compiled code. -/
theorem allocated_trace {m xs} (mem : src.mem = view 4096 m)
    (tr : Prefix.Trace EnvStep
      (compileMachine 4096 (Control.Fence.transform (Homes.allocate src)) m) xs) :
    ∃ ss, Prefix.Trace SourceStep src ss ∧ Prefix.Aligned (Alloc.Observes 4096) ss xs :=
  Alloc.compile_trace_src (by intro u hu; simp [src] at hu; subst hu; rfl) mem safe tr

private theorem reachable {s ss} (inv : Good s) (tr : Prefix.Trace SourceStep s ss) :
    ∀ t ∈ ss, Good t := by
  induction tr with
  | stop => intro t ht; cases List.mem_singleton.mp ht; exact inv
  | next event _ ih =>
    intro t ht
    rcases List.mem_cons.mp ht with rfl | ht
    · exact inv
    · exact ih (good_step inv event) t ht

private def bytes (_ : Nat) := (Alloc.emit prog).getD []

/-- Even under unrestricted foreign 64-bit writes, both MOVs through the
ADD-computed index stay inside the first seven words. All eight lanes fit. -/
theorem computed {ys} (tr : Prefix.Trace (Fenced.ByteStep bytes)
    (Fenced.project (compileMachine 4096 (Control.Fence.transform (Homes.allocate src)) m0)) ys)
    {y} (seen : y ∈ ys) (j : Nat) (hj : j < y.cpus.length) {w a r n}
    (hit : Fenced.read (bytes j) y.cpus[j].pc = some (Fenced.mov w a r,n)) :
    4096 ≤ y.cpus[j].regs a ∧ y.cpus[j].regs a + 7 < 4152 := by
  have images : Alloc.Images src bytes := by
    intro i hi; cases i
    · change Alloc.emit prog = some (bytes 0); decide +kernel
    · simp [src] at hi
  have entry : Alloc.Entry 4096 src m0 := by
    refine ⟨rfl,by decide,rfl,fun p _ => ?_,?_,?_⟩
    · simp only [m0,upd,zero]; split <;> decide
    · intro t ht _ _ _; cases List.mem_singleton.mp ht; exact (by decide : 0 < W64)
    · intro t ht; cases List.mem_singleton.mp ht; rfl
  obtain ⟨ss,run,pairs,_⟩ := Alloc.certified images entry safe tr
  obtain ⟨s,hs,pair⟩ := pairs.right_mem y seen
  have h : j < s.cpus.length := pair.observations.2.1.symm ▸ hj
  obtain ⟨b,c,origin⟩ := pair.address j h hj hit
  obtain ⟨img,_,bound,_⟩ := (reachable initial run s hs).2 _ (List.getElem_mem h)
  have site := List.mem_of_getElem? origin.source
  rw [img] at site
  have addr : b = 2 := by cases w <;> simp [prog,Fenced.access] at site <;> simp [site]
  rw [origin.effective,addr]; unfold va; omega

open Lean in
run_meta do
  for n in #[``compile_trace, ``env_sim, ``local_sim, ``safe_of_inv, ``safe, ``dynamic,
      ``allocated_trace, ``Alloc.safe_lift, ``computed] do
    let axs ← collectAxioms n
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError m!"unapproved axiom in {n}: {ax}"
    logInfo m!"{n}: {axs}"

end FormLang.Backend.X64.TsoCfg.Gp.Regression
