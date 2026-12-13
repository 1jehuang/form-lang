import FormLang.Backend.X64TsoCfg

/-! Full-width values for the load/store/control fragment, including every
64-bit payload and non-Boolean address. ISA addition is deliberately excluded:
without an extra bound it need not agree with native wraparound. -/
namespace FormLang.Backend.X64.TsoCfg
open Isa Sys.Tso

def WordOp : TOp → Prop
  | .basic (.li _ n) => n < W64
  | .basic (.ld ..) | .basic (.st ..) | .basic .fence | .mfence => True
  | _ => False

def WordCpu (t : Control.Cpu) :=
  (∀ o, Control.Instr.effect o ∈ t.image → WordOp o) ∧
  (∀ a, t.regs a < W64) ∧ (∀ w ∈ t.buf, w.2 < W64)

def WordInv (c : Control.Machine) := (∀ a, c.mem a < W64) ∧ ∀ t ∈ c.cpus, WordCpu t

theorem of_boolean {s} (h : Control.Inv s) : WordInv s := by
  have small (v : Nat) (hv : v ≤ 1) : v < W64 := by unfold W64; omega
  refine ⟨fun a => small _ (h.1 a),?_⟩
  intro t ht
  obtain ⟨code,regs,buf⟩ := h.2 t ht
  refine ⟨?_,fun a => small _ (regs a),fun w hw => small _ (buf w hw)⟩
  intro o ho
  have ok := code o ho
  cases o with
  | basic b => cases b <;> first | exact ok | exact small _ ok | contradiction
  | _ => first | exact ok | contradiction

private theorem file_update {r a v} (bound : ∀ i, r i < W64) (small : v < W64) :
    ∀ i, upd r a v i < W64 := by
  intro i; unfold upd; split <;> first | exact small | exact bound _

private theorem local_inv {u m v n} (act : Control.Local u m v n)
    (h : WordCpu u) (mem : ∀ a, m a < W64) : WordCpu v ∧ ∀ a, n a < W64 := by
  obtain ⟨code,regs,buf⟩ := h
  cases act with
  | jump | branch => exact ⟨⟨code,regs,buf⟩,mem⟩
  | flush =>
    exact ⟨⟨code,regs,fun w hw => buf w (.tail _ hw)⟩,file_update mem (buf _ (.head _))⟩
  | @effect p pc r b m o _ _ _ fetch run =>
    have ok := code o (List.mem_of_getElem? fetch)
    cases o with
    | basic ins =>
      cases ins with
      | li => cases run; exact ⟨⟨code,file_update regs ok,buf⟩,mem⟩
      | ld => cases run; exact ⟨⟨code,file_update regs (readB_bound buf mem),buf⟩,mem⟩
      | st =>
        cases run
        refine ⟨⟨code,regs,?_⟩,mem⟩
        intro w hw
        rcases List.mem_append.mp hw with hw | last
        · exact buf w hw
        · cases List.mem_singleton.mp last; exact regs _
      | fence => cases b <;> cases run; exact ⟨⟨code,regs,buf⟩,mem⟩
      | _ => contradiction
    | mfence => cases b <;> cases run; exact ⟨⟨code,regs,buf⟩,mem⟩
    | _ => contradiction

theorem WordInv.run {s t} (inv : WordInv s) (tr : Control.Run s t) : WordInv t := by
  induction tr with
  | refl => exact inv
  | @step a b c act _ ih =>
    apply ih
    obtain ⟨i,hi,u,n,mv,rfl⟩ := act
    obtain ⟨post,mem⟩ := local_inv mv (inv.2 _ (List.getElem_mem hi)) inv.1
    refine ⟨mem,?_⟩
    intro v hv
    obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hv
    simp only [List.length_set] at hj
    by_cases eq : i = j
    · subst j; simpa [hj] using post
    · simpa only [List.getElem_set_ne eq] using inv.2 a.cpus[j] (List.getElem_mem hj)

theorem WordInv.safe {s} (inv : WordInv s) : Safe s := by
  intro d run t ht o atPC
  have post := inv.run run
  obtain ⟨code,reg,buf⟩ := post.2 t ht
  have ok := code o (List.mem_of_getElem? atPC)
  cases o with
  | basic ins =>
    cases ins with
    | li => exact ⟨trivial,ok⟩
    | ld => exact ⟨trivial,readB_bound buf post.1⟩
    | st => exact ⟨trivial,reg _⟩
    | fence => exact ⟨trivial,trivial⟩
    | _ => contradiction
  | mfence => exact ⟨trivial,trivial⟩
  | _ => contradiction

theorem word_trace {c xs} (tr : Prefix.Trace Step (compileMachine c) xs) (inv : WordInv c) :
    ∃ cs, Prefix.Trace SampleStep c cs ∧ Prefix.Aligned Related cs xs :=
  trace_sim tr (compile_related c) inv.safe

end FormLang.Backend.X64.TsoCfg
