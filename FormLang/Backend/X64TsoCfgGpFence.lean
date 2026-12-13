import FormLang.Backend.X64TsoCfgGp
import FormLang.Sys.TsoControlProjection

/-! Automatic fence placement followed by the dynamic GP-relative CFG
lowering. Native traces may interleave foreign 64-bit writes to any physical
cell. Every native ordinary load (`mov d,[T]`, after its LEA) runs with an
empty local FIFO, without a loop bound or a bound on publication delay. -/
namespace FormLang.Backend.X64.TsoCfg.Gp.Fenced
open Isa Sys.Tso Control.Fence
open TsoRefine (liftQ view)

theorem place_clean {p : List Control.Instr} (ok : p.all clean = true) :
    (place p).all clean = true := by
  apply List.all_eq_true.mpr
  intro a ha
  obtain ⟨k,hk⟩ := List.mem_iff_getElem?.mp ha
  obtain ⟨i,hi,⟨_,eq⟩ | ⟨_,eq⟩⟩ := slots hk
  · subst eq; split <;> rfl
  · subst eq
    have c := List.all_eq_true.mp ok _ (List.getElem_mem hi)
    cases h : p[i] <;> rw [h] at c <;> simp [relocate,clean] at c ⊢ <;> exact c

theorem transform_admitted {s} (ok : Admitted s) : Admitted (transform s) := by
  intro v hv
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hv
  exact place_clean (ok u hu)

/-- A native MOV-load is the second slot of a source load block, and the
native FIFO is the lifted source FIFO. -/
theorem at_load {g t v d a} (rel : Match g t v) (ld : fetch v = some (.ld d a)) :
    (∃ q, t.image[t.pc]? = some (.effect (.basic (.ld d q)))) ∧ v.buf = liftQ g t.buf := by
  cases rel with
  | @start p pc r b x z _ _ =>
    refine ⟨?_,rfl⟩
    exfalso
    cases hp : p[pc]? with
    | none => rw [show (offset p pc : Int) = (offset p pc : Int) + (0:Nat) by simp] at ld
              have := fetch_none (r := x) (b := liftQ g b) (z := z) hp; simp_all
    | some i =>
      have f := fetch_at (r := x) (b := liftQ g b) (z := z) 0 hp
        (by cases i with
            | effect o => simp only [width]; split <;> omega
            | _ => simp [width])
      simp at f
      rw [f] at ld
      cases i with
      | effect o =>
        cases o with
        | basic b => cases b <;> simp [block,effectCode,TsoCfg.effectCode] at ld
        | _ => simp [block,effectCode,TsoCfg.effectCode] at ld
      | _ => simp [block] at ld
  | @tested p pc r b x a' target _ _ hp =>
    have f := fetch_at (r := x) (b := liftQ g b) (z := decide (r a' = 0)) 1 hp (by simp [width])
    simp only [Int.natCast_one] at f; rw [f] at ld; simp [block] at ld
  | @addressed p pc r b x o q z _ _ hp ho _ =>
    have m : Mem o = true := by cases o with
      | basic b => cases b <;> simp_all [addr,Mem]
      | _ => simp [addr] at ho
    have f := fetch_at (r := x) (b := liftQ g b) (z := z) 1 hp (by simp [width,m])
    simp only [Int.natCast_one] at f
    rw [f] at ld
    refine ⟨?_,rfl⟩
    cases o with
    | basic b => cases b <;> simp_all [block,effectCode,addr]
    | _ => simp [addr] at ho

private theorem env_run {c cs} (run : Prefix.Trace SourceStep c cs) :
    ∀ d ∈ cs, EnvRun c d := by
  induction run with
  | stop => intro d hd; cases List.mem_singleton.mp hd; exact .refl _
  | next h _ ih =>
    intro d hd
    rcases List.mem_cons.mp hd with rfl | hd
    · exact .refl _
    · rcases h with (rfl | h) | ⟨eq,_⟩
      · exact ih d hd
      · exact .step h (ih d hd)
      · exact .env eq (ih d hd)

/-- Fence placement, then dynamic GP-relative lowering: every native load in
every trace with foreign writes sees an empty store FIFO. -/
theorem load_drained {g s m xs} (ok : Admitted s) (mem : s.mem = view g m)
    (safe : Safe g (transform s)) (empty : ∀ u ∈ s.cpus, u.buf = [])
    (tr : Prefix.Trace EnvStep (compileMachine g (transform s) m) xs)
    {x} (seen : x ∈ xs) {v} (cpu : v ∈ x.cpus) {d a} (ld : fetch v = some (.ld d a)) :
    v.buf = [] := by
  obtain ⟨cs,run,alignment⟩ := compile_trace (transform_admitted ok) mem safe tr
  obtain ⟨c,hc,rel⟩ := alignment.right_mem x seen
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp cpu
  have hci : i < c.cpus.length := rel.len.symm ▸ hi
  obtain ⟨⟨q,load⟩,buf⟩ := at_load (rel.cpu i hci hi) ld
  have reach := env_run run c hc
  have member := List.getElem_mem hci
  have image : c.cpus[i].image ∈ (transform s).cpus.map Control.Cpu.image := by
    rw [← reach.images]; exact List.mem_map_of_mem member
  obtain ⟨u,hu,eq⟩ := List.mem_map.mp image
  obtain ⟨source,_,rfl⟩ := List.mem_map.mp hu
  have src : c.cpus[i].buf = [] := by
    apply place_safe_env reach _ member (p := source.image) eq.symm load
    intro w hw
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hw
    exact empty t ht
  rw [buf,src]; rfl

end FormLang.Backend.X64.TsoCfg.Gp.Fenced
