import FormLang.Backend.X64TsoCfgGp
import FormLang.Sys.TsoControlProjection
import FormLang.Backend.X64GuardBytes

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

private instance (i : XInstr) : Decidable (XOk i) := by
  cases i <;> simp only [XOk] <;> infer_instance

/-- Byte admission for the fenced GP-relative image: every instruction,
including each `lea T,[GP+8*a]`, has valid register fields and no RET sentinel. -/
def emit (p : List Control.Instr) : Option (List UInt8) := do
  let code := lower (place p)
  guard (code.all (fun i => decide (XOk i) && i != .ret))
  (encFrom code 0 code).toOption

def admit (p : List Control.Instr) (bytes : List UInt8) := decide (emit p = some bytes)

theorem decoded {p bytes} (ok : admit p bytes) :
    let code := lower (place p)
    ∀ k (hk : k < code.length),
      dec ((bytes.map UInt8.toNat).drop (bpos code k)) =
        some (withRel (relAt code k code[k]) code[k],blen code[k]) := by
  intro code
  have h := of_decide_eq_true ok
  unfold emit at h
  change (do guard (code.all (fun i => decide (XOk i) && i != .ret));
              (encFrom code 0 code).toOption) = some bytes at h
  simp [_root_.guard] at h
  split at h
  · rename_i fields
    cases eq : encFrom code 0 code with
    | error => simp [eq,Except.toOption] at h
    | ok bs =>
      simp [eq,Except.toOption] at h
      subst bs
      obtain ⟨_,atPC⟩ := encodeAll_dec eq (fun i hi => (fields i hi).1)
      exact fun k hk => (atPC k hk).1
  · cases h

theorem image_at {a xs} (tr : Prefix.Trace EnvStep a xs) {x} (seen : x ∈ xs) :
    x.cpus.map Cpu.image = a.cpus.map Cpu.image := by
  induction tr with
  | stop => cases List.mem_singleton.mp seen; rfl
  | next act rest ih =>
    rcases List.mem_cons.mp seen with rfl | seen
    · rfl
    rw [ih seen]
    rcases act with act | ⟨eq,_⟩
    · exact GuardTrace.image_at (.next act (.stop _)) (by simp)
    · rw [eq]

/-- Bytes-checked: at every native load the admitted bytes decode to that
MOV and the local FIFO is drained, under foreign writes to any cell. -/
theorem load_bytes {g s m xs} (ok : Admitted s) (mem : s.mem = view g m)
    (safe : Safe g (transform s)) (empty : ∀ u ∈ s.cpus, u.buf = [])
    (tr : Prefix.Trace EnvStep (compileMachine g (transform s) m) xs)
    {x} (seen : x ∈ xs) (j : Nat) (hx : j < x.cpus.length) (hs : j < s.cpus.length)
    {bytes} (adm : admit s.cpus[j].image bytes) {d a}
    (ld : fetch x.cpus[j] = some (.ld d a)) :
    x.cpus[j].buf = [] ∧ dec ((bytes.map UInt8.toNat).drop (bpos x.cpus[j].image x.cpus[j].pc.toNat)) =
      some (.ld d a,blen (.ld d a)) := by
  refine ⟨load_drained ok mem safe empty tr seen (List.getElem_mem hx) ld,?_⟩
  have atPC := congrArg (fun codes => codes[j]?) (image_at tr seen)
  simp [compileMachine,compileCpu,transform,instrument,List.getElem?_eq_getElem hx,
    List.getElem?_eq_getElem hs] at atPC
  unfold fetch fetchX at ld
  split at ld
  · obtain ⟨hk,eq⟩ := List.getElem?_eq_some_iff.mp ld
    have info := decoded adm
    rw [← atPC] at info
    have got := info _ hk
    rw [eq] at got
    exact got
  · contradiction

end FormLang.Backend.X64.TsoCfg.Gp.Fenced
