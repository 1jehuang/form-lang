import FormLang.Tenancy
import FormLang.TenancySet

/-!
# Linking the shared-hardware set model to the two-tier kernel

`Tenancy.KParams` virtualizes each tenant as a private machine. Here the private
machine is the cold partition `VM` (private memory, every access a cold access) and
the Linux tier is plain loads and stores. `hw_refines_kernel`: on the shared
set-indexed cache + PCID TLB hardware, the flushing kernel's observations of every
tenant are exactly that tenant's view of `kp.Kernel`. So the main theorem
(`secure_cost_complete`, `unaware_linux_only`, ...) holds of the shared hardware:
`set_end_to_end`.
-/

namespace FormLang.Tenancy.Link

inductive Res | instr | cmiss | tmiss | flush
deriving DecidableEq

def toCost (c : SetHw.C) : Cost Res :=
  ⟨fun r => match r with | .instr => c.instr | .cmiss => c.cmiss | .tmiss => c.tmiss | .flush => c.flush⟩

theorem toCost_add (a b : SetHw.C) : toCost (a + b) = toCost a + toCost b := by
  ext r; cases r <;> rfl

structure VSt where
  mem : Nat → Nat
  reg : Nat

/-- The cold private partition a tenant sees. -/
def VM : Iface Res where
  Op := SetHw.Op
  St := VSt
  step o s := match o with
    | .ld a => (⟨s.mem, s.mem a⟩, toCost ⟨1, 1, 1, 0⟩)
    | .st a v => (⟨SetHw.upd s.mem a v, s.mem a⟩, toCost ⟨1, 1, 1, 0⟩)

def kp : KParams Res VM where
  out s := s.reg
  LOp := SetHw.Op
  lcode o := .op o
  pub _ := 0
  install _ s := s
  cShare := 0
  cSnap := 0
  π := toCost SetHw.π

variable {Tn : Type} [DecidableEq Tn] (n : Nat) (own : Nat → Tn)

def lift (t : List (Tn × SetHw.Op)) : List (kp.Op Tn) := t.map (fun p => .lin p.1 p.2)

def WF (t : List (Tn × SetHw.Op)) : Prop := ∀ p ∈ t, own p.2.addr = p.1

theorem link_lrun (u : Tn) : ∀ (t : List (Tn × SetHw.Op)) (s : SetHw.S Tn) (p : Part VSt),
    WF own t → (∀ a, own a = u → s.mem a = p.vm.mem a) →
    (SetHw.obs n own SetHw.kpre u t s).map (fun x => (x.1, toCost x.2)) =
      (kp.loc Tn).lrun u (lift t) p
  | [], _, _, _, _ => rfl
  | (v, o) :: t, s, p, hw, hm => by
    have ho : own o.addr = v := hw _ List.mem_cons_self
    have hw' : WF own t := fun q hq => hw q (List.mem_cons_of_mem _ hq)
    by_cases hv : v = u
    · subst hv
      have ih := link_lrun v t (SetHw.step n own SetHw.kpre v o s).1
        (kp.kstep (.lin v o) p).1 hw' ?_
      · simp only [SetHw.obs, ↓reduceIte, List.singleton_append, List.map_cons, lift,
          List.map, Local.lrun, KParams.owner] at ih ⊢
        rw [SetHw.flush_cost_exact n own v o s ho]
        refine List.cons_eq_cons.2 ⟨?_, ih⟩
        simp only [SetHw.step, SetHw.kpre_run, ho, ↓reduceIte]
        cases o <;> simp [KParams.kstep, KParams.body, kp, post, cost, exec, VM, toCost_add, hm _ ho,
          SetHw.Op.addr] <;> exact hm _ ho
      · intro a ha
        simp only [SetHw.step, SetHw.kpre_run, ho, ↓reduceIte]
        cases o with
        | ld b => simpa [SetHw.Op.raw, SetHw.ex1, KParams.kstep, KParams.body, kp, post, exec, VM] using hm a ha
        | st b x =>
          simp only [SetHw.Op.raw, SetHw.ex1, KParams.kstep, KParams.body, kp, post, exec, VM, SetHw.upd]
          split <;> simp_all
    · simp only [SetHw.obs, hv, ↓reduceIte, List.nil_append, lift, List.map, Local.lrun, KParams.owner]
      refine link_lrun u t _ p hw' fun a ha => ?_
      simp only [SetHw.step, SetHw.kpre_run, ho, ↓reduceIte]
      rw [SetHw.raw_mem n v o _ a (fun e => hv (ho ▸ e ▸ ha))]; exact hm a ha

/-- **The shared hardware refines the kernel.** -/
theorem hw_refines_kernel (u : Tn) (t : List (Tn × SetHw.Op)) (hw : WF own t) (s : SetHw.S Tn) :
    (SetHw.obs n own SetHw.kpre u t s).map (fun x => (x.1, toCost x.2)) =
      view u ((kp.Kernel Tn).run (lift t) (kp.init ⟨s.mem, 0⟩)) := by
  rw [(kp.loc Tn).local_view_eq u (lift t) (kp.init ⟨s.mem, 0⟩)]
  exact link_lrun n own u t s _ hw (fun _ _ => rfl)

/-- **Main theorem on the set model.** Every tenant's view of the shared hardware is
its view of `kp.Kernel`, which is noninterfering (timing included) and provides every
timing-noninterfering design over the partition machine at price `π`. -/
theorem set_end_to_end (G : Grounded VM Tn) (s : SetHw.S Tn)
    (hG : NI .included (G.toDesign kp.out) ⟨s.mem, 0⟩) :
    (∀ u t, WF own t → (SetHw.obs n own SetHw.kpre u t s).map (fun x => (x.1, toCost x.2)) =
      view u ((kp.Kernel Tn).run (lift t) (kp.init ⟨s.mem, 0⟩))) ∧
    NI .included (kp.Kernel Tn) (kp.init ⟨s.mem, 0⟩) ∧
    Provides (kp.Kernel Tn) (G.toDesign kp.out) (kp.init ⟨s.mem, 0⟩) ⟨s.mem, 0⟩ kp.π :=
  ⟨fun u t hw => hw_refines_kernel n own u t hw s, kp.secure_cost_complete .included G _ hG⟩

end FormLang.Tenancy.Link
