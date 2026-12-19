import FormLang.Backend.X64TsoCfgGp
import FormLang.Sys.TsoControlProjection
import FormLang.Backend.X64GuardBytes

/-! Automatic fence placement followed by the dynamic GP-relative CFG
lowering. Native traces may interleave foreign 64-bit writes to any physical
cell. Every native ordinary load (`mov d,[T]`, after its LEA) runs with an
empty local FIFO, without a loop bound or a bound on publication delay. -/
namespace FormLang.Backend.X64.TsoCfg.Gp.Fenced
open Isa Sys.Tso Control.Fence
open TsoRefine (va liftQ view)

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

/-- The direction bit keeps the address and data operands in the same order
for both directions of a full-width memory MOV. -/
def mov (write : Bool) (a r : Nat) : XInstr := if write then .st a r else .ld r a

def access (write : Bool) (a r : Nat) : Control.Instr :=
  .effect (.basic (if write then .st a r else .ld r a))

private theorem not_first (p pc i w a r) :
    (block p pc i)[0]? ≠ some (mov w a r) := by
  cases i with
  | effect o =>
    cases o with
    | basic b => cases b <;> cases w <;> intro h <;> cases h
    | _ => cases w <;> intro h <;> cases h
  | _ => cases w <;> intro h <;> cases h

/-- Only the second slot of a memory block can be a native MOV. Its scratch
still holds the scaled address, including after intervening foreign writes. -/
theorem at_mov {g t v w a r} (rel : Match g t v) (ld : fetch v = some (mov w a r)) :
    a = T ∧ v.buf = liftQ g t.buf ∧ ∃ q, t.image[t.pc]? = some (access w q r) ∧
      v.regs T = va g (t.regs q) ∧ fetch {v with pc := v.pc-1} = some (.leaS T GP q) := by
  cases rel with
  | @start p pc r b x z _ _ =>
    exfalso
    cases hp : p[pc]? with
    | none => rw [fetch_none hp] at ld; contradiction
    | some i =>
      have f := fetch_at (r := x) (b := liftQ g b) (z := z) 0 hp
        (by cases i with
            | effect o => simp only [width]; split <;> omega
            | _ => simp [width])
      simp at f
      exact not_first _ _ _ _ _ _ (f.symm.trans ld)
  | @tested p pc r b x a' target _ _ hp =>
    have f := fetch_at (r := x) (b := liftQ g b) (z := decide (r a' = 0)) 1 hp (by simp [width])
    simp only [Int.natCast_one] at f; rw [f] at ld; cases w <;> cases ld
  | @addressed p pc r b x o q z _ _ hp ho _ =>
    have m : Mem o = true := by cases o with
      | basic b => cases b <;> simp_all [addr,Mem]
      | _ => simp [addr] at ho
    have f := fetch_at (r := x) (b := liftQ g b) (z := z) 1 hp (by simp [width,m])
    simp only [Int.natCast_one] at f
    rw [f] at ld
    have first := fetch_at (r := x) (b := liftQ g b) (z := z) 0 hp (by simp [width,m])
    simp only [Int.natCast_zero,Int.add_zero] at first
    rw [Int.add_sub_cancel]
    cases o with
    | basic b =>
      cases b <;> simp only [addr,Option.some.injEq,reduceCtorEq] at ho <;> try contradiction
      all_goals subst q; cases w <;> cases ld <;> exact ⟨rfl,rfl,_,hp,by assumption,first⟩
    | _ => simp [addr] at ho

/-- A native MOV-load is the second slot of a source load block, and the
native FIFO is the lifted source FIFO. -/
theorem at_load {g t v d a} (rel : Match g t v) (ld : fetch v = some (.ld d a)) :
    (∃ q, t.image[t.pc]? = some (.effect (.basic (.ld d q)))) ∧ v.buf = liftQ g t.buf := by
  obtain ⟨_,buf,q,hit,_⟩ := at_mov (w := false) (a := a) (r := d) rel ld
  exact ⟨⟨q,hit⟩,buf⟩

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

/-- Whole-image facts needed to transfer byte-PC execution, including the
end boundary and the signed displacement checks for both branch forms. -/
def Encoding (code : List XInstr) (bytes : List UInt8) : Prop :=
  bytes.length = bpos code code.length ∧ ∀ k (hk : k < code.length),
    dec ((bytes.map UInt8.toNat).drop (bpos code k)) =
      some (withRel (relAt code k code[k]) code[k],blen code[k]) ∧ brOk code k code[k] = true

theorem encoding {p bytes} (ok : admit p bytes) : Encoding (lower (place p)) bytes := by
  let code := lower (place p)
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
      exact encodeAll_dec eq (fun i hi => (fields i hi).1)
  · cases h

theorem decoded {p bytes} (ok : admit p bytes) :
    let code := lower (place p)
    ∀ k (hk : k < code.length),
      dec ((bytes.map UInt8.toNat).drop (bpos code k)) =
        some (withRel (relAt code k code[k]) code[k],blen code[k]) :=
  fun k hk => ((encoding ok).2 k hk).1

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
