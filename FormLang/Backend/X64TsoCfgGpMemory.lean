import FormLang.Backend.X64TsoCfgGpWords

/-! A single source history certifies every load, store and pending FIFO word
of the admitted GP-relative bytes. Addresses are computed dynamically. To
interpret this TSO result on hardware, require coherent write-back memory,
nonfaulting access, no aliases between distinct cells, atomic aligned 64-bit
traffic, and immutable instruction bytes. No MMIO or device ordering claim. -/
namespace FormLang.Backend.X64.TsoCfg.Gp.Alloc
open Isa Sys.Tso Control.Fence Fenced
open TsoRefine (File liftQ va view)

/-- An emitted body has only full-width data MOVs through the scratch.
In particular this excludes narrow accesses, stack accesses and RET. -/
def bodyInstruction : XInstr → Bool
  | .ld _ a | .st a _ => a == T
  | .leaS d a _ => d == T && a == GP
  | .movI .. | .lea .. | .test .. | .jz .. | .jmp .. | .mfence => true
  | _ => false

private theorem body_block {i} (h : clean i) (p k) : (block p k i).all bodyInstruction = true := by
  cases i with
  | effect o =>
    cases o with
    | basic ins => cases ins <;> first | rfl | cases h
    | _ => first | rfl | cases h
  | _ => rfl

private theorem body_lower (p l : List Control.Instr) (k : Nat) (h : l.all clean) :
    (lowerFrom p k l).all bodyInstruction = true := by
  induction l generalizing k with
  | nil => rfl
  | cons i l ih =>
    rw [List.all_cons,Bool.and_eq_true] at h
    rw [lowerFrom,List.all_append,body_block h.1,ih _ h.2]; rfl

private theorem body_fetch {g t u i} (rel : Match g t u) (hit : fetch u = some i) :
    bodyInstruction i = true := by
  have good : u.image.all bodyInstruction = true := by
    cases rel <;> exact body_lower _ _ _ (by assumption)
  unfold fetch fetchX at hit
  split at hit
  · exact List.all_eq_true.mp good _ (List.mem_of_getElem? hit)
  · contradiction

/-- The same source state is used for every CPU and memory observation at
this sample. The instruction-indexed witness is not a byte-step premise. -/
structure Sample (g : Nat) (bytes : Nat → List UInt8) (s : Control.Machine) (y : ByteMachine) : Prop where
  indexed : ∃ x, project x = y ∧ Observes g s x ∧ Layout bytes x
  fit : ∀ t ∈ s.cpus, Fits g t s.mem
  aligned : g % 8 = 0
  drained : ∀ i (hi : i < y.cpus.length) r a n,
    Fenced.read (bytes i) y.cpus[i].pc = some (.ld r a,n) → y.cpus[i].buf = []

theorem Sample.observations {g bytes s y} (h : Sample g bytes s y) :
    s.mem = view g y.mem ∧ s.cpus.length = y.cpus.length ∧
    ∀ j (hs : j < s.cpus.length) (hy : j < y.cpus.length),
      y.cpus[j].buf = liftQ g s.cpus[j].buf ∧
      ∀ r q, homeO r = some q → s.cpus[j].regs r = y.cpus[j].regs q := by
  obtain ⟨x,rfl,rel,_⟩ := h.indexed
  simpa [project,projectCpu] using Alloc.observations rel

theorem Sample.decoded {g bytes s y} (h : Sample g bytes s y)
    (j : Nat) (hy : j < y.cpus.length) {i n}
    (hit : Fenced.read (bytes j) y.cpus[j].pc = some (i,n)) : bodyInstruction i = true := by
  obtain ⟨x,rfl,⟨a,_,f,_,rel⟩,layout⟩ := h.indexed
  have hx : j < x.cpus.length := by simpa [project] using hy
  have hf : j < f.cpus.length := rel.len.symm ▸ hx
  simp only [project,List.getElem_map] at hit
  obtain ⟨k,atK,rfl,_⟩ := (layout j hx).recover hit
  have ok := body_fetch (rel.cpu j hf hx) atK
  cases k <;> exact ok

private theorem phys_home {a} (h : (homeO a).isSome) : homeO a = some (Homes.phys a) := by
  cases e : homeO a <;> simp_all [Homes.phys]

private theorem source_site {s a f : Control.Cpu} {w q r} (ca : Homes.CpuRel s a)
    (img : f.image = place a.image) (pa : a = Control.Fence.erase a.image f)
    (site : f.image[f.pc]? = some (access w q r)) :
    ∃ b c, s.image[s.pc]? = some (access w b c) ∧ homeO b = some q ∧ homeO c = some r := by
  unfold access at site
  rcases effect_site ca img pa site with bad | ⟨o,atPC,ok,eq⟩
  · cases bad
  cases o with
  | basic ins =>
    cases ins <;> simp [Homes.checked] at ok <;> cases w <;> cases eq
    · exact ⟨_,_,atPC,phys_home ok.2,phys_home ok.1⟩
    · exact ⟨_,_,atPC,phys_home ok.1,phys_home ok.2⟩
  | _ => cases eq

private theorem preceding {bytes u q} (ok : Encoding u.image bytes)
    (hit : fetch {u with pc := u.pc-1} = some (.leaS T GP q)) :
    Fenced.read bytes ((projectCpu u).pc - blen (.leaS T GP q)) =
      some (.leaS T GP q,blen (.leaS T GP q)) := by
  let t := {u with pc := u.pc-1}
  have step : (projectCpu t).pc + blen (.leaS T GP q) = (projectCpu u).pc := by
    simpa [projectCpu] using fallthrough hit
  have valid : Encoding t.image bytes := ok
  rw [← step,Int.add_sub_cancel,valid.lookup,hit]; rfl

private theorem fetched_mov {bytes u w a r n} (ok : Encoding u.image bytes)
    (hit : Fenced.read bytes (projectCpu u).pc = some (mov w a r,n)) :
    fetch u = some (mov w a r) ∧ n = blen (mov w a r) := by
  obtain ⟨i,f,eq,rfl⟩ := ok.recover hit
  have same : i = mov w a r := by cases i <;> first | exact eq | cases w <;> cases eq
  rw [← same]; exact ⟨f,rfl⟩

/-- `b` and `c` are the original source address and data register numbers.
The PC of the immediately preceding scaled LEA is derived from the actual
MOV byte PC. The two retirements need not be adjacent in time. -/
structure Origin (g : Nat) (bytes : List UInt8) (t : Control.Cpu) (u : ByteCpu)
    (write : Bool) (a r n b c : Nat) : Prop where
  source : t.image[t.pc]? = some (access write b c)
  scratch : a = T
  length : n = blen (mov write a r)
  base : u.regs GP = g
  dataHome : homeO c = some r
  data : u.regs r = t.regs c
  lea : ∃ q, homeO b = some q ∧ u.regs q = t.regs b ∧
    Fenced.read bytes (u.pc - blen (.leaS T GP q)) = some (.leaS T GP q,blen (.leaS T GP q))
  effective : u.regs a = va g (t.regs b)
  span : Span (u.regs a)

/-- Recover both original operands, not just the allocated address or the
existence of a matching word somewhere in the static source image. -/
theorem Sample.address {g bytes s y} (h : Sample g bytes s y) (j : Nat)
    (hs : j < s.cpus.length) (hy : j < y.cpus.length) {w a r n}
    (hit : Fenced.read (bytes j) y.cpus[j].pc = some (mov w a r,n)) :
    ∃ b c, Origin g (bytes j) s.cpus[j] y.cpus[j] w a r n b c := by
  obtain ⟨x,rfl,obs,layout⟩ := h.indexed
  have hx : j < x.cpus.length := by simpa [project] using hy
  simp only [project,List.getElem_map] at hit ⊢
  have regs := ((Alloc.observations obs).2.2 j hs hx).2
  obtain ⟨z,home,f,guard,rel⟩ := obs
  have hz : j < z.cpus.length := home.length ▸ hs
  have hf : j < f.cpus.length := guard.length ▸ hz
  have ca := home.cpu j hs hz
  obtain ⟨img,pa⟩ := guard.cpu j hz hf
  have m := rel.cpu j hf hx
  obtain ⟨fetchAt,size⟩ := fetched_mov (layout j hx) hit
  obtain ⟨scratch,_,q,site,addr,lea⟩ := at_mov m fetchAt
  obtain ⟨b,c,src,ha,hr⟩ := source_site ca img pa site
  have fr : f.cpus[j].regs = z.cpus[j].regs := by rw [pa]; rfl
  have effective : x.cpus[j].regs a = va g (s.cpus[j].regs b) := by
    rw [scratch,addr,fr,← ca.regs b q ha]
  have base : ∀ {t u}, Match g t u → u.regs GP = g := by
    intro t u matched
    cases matched with
    | start _ rg | tested _ rg _ | addressed _ rg _ _ _ => exact rg.base
  refine ⟨b,c,src,scratch,size,base m,hr,(regs c r hr).symm,
    ⟨q,ha,(regs b q ha).symm,preceding (layout j hx) lea⟩,effective,?_⟩
  change Span (x.cpus[j].regs a)
  rw [effective]
  have fit := h.fit _ (List.getElem_mem hs)
  have al := h.aligned
  apply span (by unfold va; omega)
  cases w <;> exact (fit _ src).2.1

/-- A load takes the *current* shared word. In particular a write between
LEA and MOV is not lost. No truncation or private forwarding is needed. -/
theorem Sample.load {g bytes s y} (h : Sample g bytes s y) (j : Nat)
    (hs : j < s.cpus.length) (hy : j < y.cpus.length) {a r n}
    (hit : Fenced.read (bytes j) y.cpus[j].pc = some (.ld r a,n)) :
    let t := s.cpus[j]
    let u := y.cpus[j]
    ∃ b c, Origin g (bytes j) t u false a r n b c ∧ u.buf = [] ∧
      loadWord (byteView y.mem) (u.regs a) = s.mem (t.regs b) ∧ s.mem (t.regs b) < W64 ∧
      ∀ v, Issue (bytes j) u y.mem v ↔
        v = {u with pc := u.pc+n,regs := upd u.regs r (s.mem (t.regs b))} := by
  obtain ⟨b,c,src⟩ := h.address j hs hy (w := false) (a := a) (r := r) hit
  have empty := h.drained j hy _ _ _ hit
  have clear : s.cpus[j].buf = [] := by
    rw [(h.observations.2.2 j hs hy).1] at empty
    simpa [liftQ] using empty
  have word : readB s.cpus[j].buf s.mem (s.cpus[j].regs b) < W64 :=
    (h.fit _ (List.getElem_mem hs) _ src.source).2.2
  rw [clear] at word
  change s.mem (s.cpus[j].regs b) < W64 at word
  have val : y.mem (y.cpus[j].regs a) = s.mem (s.cpus[j].regs b) := by
    rw [src.effective,h.observations.1]; rfl
  refine ⟨b,c,src,empty,?_,word,fun v => ?_⟩
  · exact (load_word src.span.aligned (val.symm ▸ word)).trans val
  · rw [load_iff hit,empty]
    simp only [readB,List.foldl_nil,Option.getD_none,val,Nat.mod_eq_of_lt word]

/-- The only MOV-store retirement appends the original untruncated word and
its computed byte address. Publication is a separate `ByteLocal.flush`. -/
theorem Sample.store {g bytes s y} (h : Sample g bytes s y) (j : Nat)
    (hs : j < s.cpus.length) (hy : j < y.cpus.length) {a r n}
    (hit : Fenced.read (bytes j) y.cpus[j].pc = some (.st a r,n)) :
    let t := s.cpus[j]
    let u := y.cpus[j]
    ∃ b c, Origin g (bytes j) t u true a r n b c ∧ t.regs c < W64 ∧
      ∀ v, Issue (bytes j) u y.mem v ↔
        v = {u with pc := u.pc+n,buf := u.buf ++ [(va g (t.regs b),t.regs c)]} := by
  obtain ⟨b,c,src⟩ := h.address j hs hy (w := true) (a := a) (r := r) hit
  have word : s.cpus[j].regs c < W64 := (h.fit _ (List.getElem_mem hs) _ src.source).2.2
  refine ⟨b,c,src,word,fun v => ?_⟩
  rw [store_iff hit,src.data,src.effective,Nat.mod_eq_of_lt word]

/-- A concrete source store site and payload in a specified history. -/
def Stored (g : Nat) (ss : List Control.Machine) (p w : Nat) : Prop :=
  ∃ s ∈ ss, ∃ t ∈ s.cpus, ∃ b c, t.image[t.pc]? = some (access true b c) ∧
    p = va g (t.regs b) ∧ w = t.regs c

/-- No numeric premises on future native states or on unhomed registers.
Only aligned cells of the initial physical file are data words. -/
structure Entry (g : Nat) (s : Control.Machine) (m : File) : Prop where
  memory : s.mem = view g m
  base : g < W64
  aligned : g % 8 = 0
  words : ∀ p, p%8 = 0 → m p < W64
  registers : ∀ t ∈ s.cpus, ∀ a q, homeO a = some q → t.regs a < W64
  empty : ∀ t ∈ s.cpus, t.buf = []

private theorem Entry.cells {g s m P} (h : Entry g s m) :
    Cells P (project (compileMachine g (transform (Homes.allocate s)) m)) := by
  refine ⟨h.words,fun u hu => ?_⟩
  simp only [project,compileMachine,transform,Homes.allocate,List.map_map] at hu
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hu
  change CpuWords P (initRegs g (Homes.initRegs t.regs)) (liftQ g t.buf)
  rw [h.empty t ht]
  refine ⟨fun i => ?_,by simp [liftQ]⟩
  unfold initRegs Homes.initRegs
  split
  · exact h.base
  split
  · rename_i a eq
    have flag := List.find?_some eq
    exact h.registers t ht a i (beq_iff_eq.mp flag)
  · decide

private theorem paired {g bytes ss xs} (h : Prefix.Aligned (Observes g) ss xs)
    (check : ∀ s ∈ ss, ∀ x ∈ xs, Observes g s x → Sample g bytes s (project x)) :
    Prefix.Aligned (Sample g bytes) ss (xs.map project) := by
  induction h with
  | nil => exact .nil
  | cons obs _ ih =>
    refine .cons (check _ (.head _) _ (.head _) obs) (ih ?_)
    exact fun s hs x hx => check s (.tail _ hs) x (.tail _ hx)

private theorem cells_through {P g bytes ss y ys k z}
    (run : Prefix.Trace (ByteStep bytes) y ys) (init : Cells P y)
    (pairs : Prefix.Aligned (Sample g bytes) ss ys) (seen : ys[k]? = some z)
    (allow : ∀ s ∈ ss.take k, ∀ t ∈ s.cpus, ∀ b c, t.image[t.pc]? = some (access true b c) →
      P (va g (t.regs b)) (t.regs c)) : Cells P z := by
  induction run generalizing k ss with
  | stop => cases k <;> cases seen; exact init
  | next act _ ih =>
    cases pairs with
    | @cons s y ss ys h tail =>
      cases k with
      | zero => cases seen; exact init
      | succ k =>
        rw [List.take_succ_cons] at allow
        apply ih (init.step ?_ act) tail seen (fun t ht => allow t (.tail _ ht))
        intro i hi a r n hit
        have hs : i < s.cpus.length := h.observations.2.1.symm ▸ hi
        obtain ⟨b,c,src⟩ := h.address i hs hi (w := true) (a := a) (r := r) hit
        refine ⟨src.span,?_⟩
        rw [src.effective,src.data]
        exact allow s (.head _) _ (List.getElem_mem hs) b c src.source

/-- End-to-end from ordinary byte fetches. One source trace witnesses every
sample, including CPU stalls, flushes and foreign updates. Each pending FIFO
entry is a full-width, aligned word from a source store site in the *strictly
earlier* prefix, even at a halted PC. See `Sample.load`, `Sample.store` and
`Fenced.Cells.local_effect` for the exact retirement and publication laws. -/
theorem certified {g s m bytes ys} (images : Images s bytes) (entry : Entry g s m)
    (safe : Safe g s) (run : Prefix.Trace (ByteStep bytes)
      (project (compileMachine g (transform (Homes.allocate s)) m)) ys) :
    ∃ ss, Prefix.Trace SourceStep s ss ∧ Prefix.Aligned (Sample g bytes) ss ys ∧
      ∀ k y, ys[k]? = some y → Cells (Stored g (ss.take k)) y := by
  obtain ⟨xs,ss,path,rfl,trace,orig⟩ := emitted_trace images entry.memory safe run
  have pairs : Prefix.Aligned (Sample g bytes) ss (xs.map project) := by
    apply paired orig
    intro t ht x hx obs
    have layout := (images.layout g m).seen path hx
    refine ⟨⟨x,rfl,obs,layout⟩,safe ss trace t ht,entry.aligned,?_⟩
    intro i hi r a n hit
    have h : i < x.cpus.length := by simpa [project] using hi
    simp only [project,List.getElem_map] at hit ⊢
    have ld := (fetched_mov (w := false) (a := a) (r := r) (layout i h) hit).1
    have clear : ∀ u ∈ (Homes.allocate s).cpus, u.buf = [] := by
      intro u hu
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hu
      exact entry.empty v hv
    exact load_drained (allocate_admitted images.admitted) entry.memory
      (safe_lift images.admitted safe) clear path hx (List.getElem_mem h) ld
  refine ⟨ss,trace,pairs,fun k y hy => cells_through run entry.cells pairs hy ?_⟩
  exact fun t ht u hu b c site => ⟨t,ht,u,hu,b,c,site,rfl,rfl⟩

end FormLang.Backend.X64.TsoCfg.Gp.Alloc
