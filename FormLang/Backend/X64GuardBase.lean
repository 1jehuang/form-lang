import FormLang.Backend.X64GuardHomes

/-! GP-relative addressing for the fixed-pointer CFG fragment. The ABI
prepares pointer homes as GP + 8*word before the first instruction. Data
registers and address registers are separate; the latter cannot be assigned,
stored as values or tested as Boolean conditions. The model has no paging.
This is not a lowering of dynamically computed pointer arithmetic. -/
namespace FormLang.Backend.X64.TsoCfg.Base
open Sys.Tso Control.Fence
open TsoRefine (va liftQ view)

abbrev Mask := Nat → Bool

def allowed (ptr : Mask) : Control.Instr → Bool
  | .effect (.basic (.li d _)) => !ptr d
  | .effect (.basic (.ld d a)) => ptr a && !ptr d
  | .effect (.basic (.st a v)) => ptr a && !ptr v
  | .effect (.basic .fence) | .effect .mfence | .jump _ => true
  | .branchZero r _ => !ptr r
  | _ => false

def file (gp : Nat) (ptr : Mask) (r : Nat → Nat) (i : Nat) :=
  if ptr i then va gp (r i) else r i

def cpu (gp : Nat) (ptr : Mask) (u : Control.Cpu) : Control.Cpu :=
  {u with regs := file gp ptr u.regs, buf := liftQ gp u.buf}

def prepare (gp : Nat) (ptr : Mask) (s : Control.Machine) (m : Nat → Nat) : Control.Machine :=
  ⟨s.cpus.map (cpu gp ptr),m⟩

structure Ready (gp : Nat) (ptr : Mask) (s : Control.Machine) (m : Nat → Nat) : Prop where
  aligned : gp % 8 = 0
  memory : s.mem = view gp m
  words : ∀ a, m a < W64
  source : WordInv s
  checked : ∀ u ∈ s.cpus, u.image.all (allowed ptr) = true
  addresses : ∀ u ∈ s.cpus, ∀ i, ptr i = true → va gp (u.regs i) + 7 < W64

private theorem data_write (gp : Nat) (ptr : Mask) (r : Nat → Nat) (d w : Nat)
    (hd : ptr d = false) : file gp ptr (Isa.upd r d w) = Isa.upd (file gp ptr r) d w := by
  funext i
  by_cases h : i = d <;> simp [file,Isa.upd,h,hd]

private theorem effect {gp ptr o r b m v q n} (ok : allowed ptr (.effect o))
    (act : Sys.Tso.exec1 o (file gp ptr r) (liftQ gp b) m = some (v,q,n)) :
    ∃ t c, Sys.Tso.exec1 o r b (view gp m) = some (t,c,view gp n) ∧
      v = file gp ptr t ∧ q = liftQ gp c := by
  cases o with
  | basic ins =>
    cases ins <;> simp [allowed] at ok
    · cases act; exact ⟨_,_,rfl,(data_write _ _ _ _ _ ok).symm,rfl⟩
    · rename_i d a
      cases act
      have addr : file gp ptr r a = va gp (r a) := by simp [file,ok.1]
      simp only [addr,TsoRefine.forward]
      exact ⟨_,_,rfl,(data_write _ _ _ _ _ ok.2).symm,rfl⟩
    · cases act
      refine ⟨_,_,rfl,rfl,?_⟩
      simp [liftQ,file,ok.1,ok.2]
    · cases b <;> cases act; exact ⟨_,_,rfl,rfl,rfl⟩
  | mfence => cases b <;> cases act; exact ⟨_,_,rfl,rfl,rfl⟩
  | _ => contradiction

private theorem local_step {gp ptr u m v n} (ok : u.image.all (allowed ptr) = true)
    (act : Control.Local (cpu gp ptr u) m v n) :
    ∃ w, Control.Local u (view gp m) w (view gp n) ∧ v = cpu gp ptr w := by
  rcases u with ⟨p,pc,r,b⟩
  dsimp only [cpu] at act
  generalize eq : liftQ gp b = q at act
  cases act with
  | effect fetch exec =>
    subst q
    obtain ⟨t,c,h,rv,bv⟩ := effect (List.all_eq_true.mp ok _ (List.mem_of_getElem? fetch)) exec
    subst_vars; exact ⟨_,.effect fetch h,rfl⟩
  | branch fetch =>
    have flag := List.all_eq_true.mp ok _ (List.mem_of_getElem? fetch)
    simp [allowed] at flag
    subst q
    refine ⟨_,.branch fetch,?_⟩
    simp [cpu,file,flag]
  | jump fetch => subst q; exact ⟨_,.jump fetch,rfl⟩
  | flush =>
    cases b with
    | nil => cases eq
    | cons w b =>
      rcases w with ⟨a,x⟩
      simp only [liftQ,List.map_cons,List.cons.injEq,Prod.mk.injEq] at eq
      obtain ⟨⟨rfl,rfl⟩,rfl⟩ := eq
      rw [TsoRefine.publish]
      exact ⟨_,.flush,rfl⟩

private theorem stable {ptr : Mask} {u v m n} (ok : u.image.all (allowed ptr) = true)
    (step : Control.Local u m v n) (a : Nat) (ha : ptr a = true) : v.regs a = u.regs a := by
  cases step with
  | @effect p pc r b m o r1 b1 n fetch act =>
    have h := List.all_eq_true.mp ok _ (List.mem_of_getElem? fetch)
    cases o with
    | basic ins =>
      cases ins <;> simp [allowed] at h
      · cases act; simp [Isa.upd]; intro eq; subst a; simp_all
      · cases act; simp [Isa.upd]; intro eq; subst a; simp_all
      · cases act; rfl
      · cases b <;> cases act <;> rfl
    | mfence => cases b <;> cases act <;> rfl
    | _ => contradiction
  | _ => rfl

structure Link (gp : Nat) (ptr : Mask) (s p : Control.Machine) : Prop where
  mem : s.mem = view gp p.mem
  cpus : p.cpus = s.cpus.map (cpu gp ptr)
  valid : ∀ u ∈ s.cpus, u.image.all (allowed ptr) = true
  fit : ∀ u ∈ s.cpus, ∀ i, ptr i = true → va gp (u.regs i) + 7 < W64

private theorem project_step {gp ptr s p q} (rel : Link gp ptr s p) (act : Control.Step p q) :
    ∃ t, Control.Step s t ∧ Link gp ptr t q := by
  obtain ⟨i,hi,v,n,step,rfl⟩ := act
  have hs : i < s.cpus.length := by simpa [rel.cpus] using hi
  have valid := rel.valid _ (List.getElem_mem hs)
  have step' : Control.Local (cpu gp ptr s.cpus[i]) p.mem v n := by simpa only [rel.cpus,List.getElem_map] using step
  obtain ⟨u,run,rfl⟩ := local_step valid step'
  have st := run
  rw [← rel.mem] at st
  refine ⟨_,⟨i,hs,u,view gp n,st,rfl⟩,rfl,?_,?_,?_⟩
  · simp [rel.cpus,List.map_set]
  · intro w hw
    rcases List.mem_or_eq_of_mem_set hw with old | rfl
    · exact rel.valid _ old
    · rw [run.image]; exact valid
  · intro w hw a ha
    rcases List.mem_or_eq_of_mem_set hw with old | rfl
    · exact rel.fit _ old a ha
    · rw [stable valid run a ha]; exact rel.fit _ (List.getElem_mem hs) a ha

private theorem prepared_words {gp ptr s m} (h : Ready gp ptr s m) :
    WordInv (prepare gp ptr s m) := by
  refine ⟨h.words,?_⟩
  intro u hu
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hu
  obtain ⟨code,reg,queue⟩ := h.source.2 _ hv
  refine ⟨code,?_,?_⟩
  · intro a
    change file gp ptr v.regs a < W64
    unfold file
    split
    · rename_i yes; have := h.addresses _ hv a yes; omega
    · exact reg _
  · intro w hw
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hw
    exact queue e he

/-- Observations include every intermediate CPU's data, rebased pointer
homes, physical FIFO and projected memory, even in pending JZ phases. -/
def Observes (gp : Nat) (ptr : Mask) (s : Control.Machine) (x : Machine) :=
  ∃ p, Link gp ptr s p ∧ Homes.Observes p x

private theorem unbase {gp ptr s p ps xs} (rel : Link gp ptr s p)
    (tr : Prefix.Trace Sample p ps) (aligned : Prefix.Aligned Homes.Observes ps xs) :
    ∃ ss, Prefix.Trace Sample s ss ∧ Prefix.Aligned (Observes gp ptr) ss xs := by
  induction tr generalizing s xs with
  | stop =>
    cases aligned with
    | cons h rest => cases rest; exact ⟨_,.stop _,.cons ⟨_,rel,h⟩ .nil⟩
  | next event _ ih =>
    cases aligned with
    | cons h rest =>
      rcases event with rfl | step
      · obtain ⟨ss,path,pairs⟩ := ih rel rest
        exact ⟨_,.next (.inl rfl) path,.cons ⟨_,rel,h⟩ pairs⟩
      · obtain ⟨t,act,next⟩ := project_step rel step
        obtain ⟨ss,path,pairs⟩ := ih next rest
        exact ⟨_,.next (.inr act) path,.cons ⟨_,rel,h⟩ pairs⟩

theorem observations {gp ptr s x} (h : Observes gp ptr s x) :
    s.mem = view gp x.mem ∧ s.cpus.length = x.cpus.length ∧
    ∀ i (hs : i < s.cpus.length) (hx : i < x.cpus.length),
      Homes.RelatedRegs (file gp ptr s.cpus[i].regs) x.cpus[i].regs ∧
      x.cpus[i].buf = liftQ gp s.cpus[i].buf := by
  obtain ⟨p,link,trace⟩ := h
  obtain ⟨mem,len,atCPU⟩ := Homes.observations trace
  refine ⟨link.mem.trans (congrArg (view gp) mem),by simpa [link.cpus] using len,?_⟩
  intro i hs hx
  have hp : i < p.cpus.length := len.symm ▸ hx
  obtain ⟨regs,buf⟩ := atCPU i hp hx
  simpa only [link.cpus,List.getElem_map,cpu] using And.intro regs buf.symm

theorem checked_trace {gp ptr s m xs bytes} (h : Ready gp ptr s m)
    (images : Homes.Images s bytes)
    (tr : Prefix.Trace Step (compileMachine (transform (Homes.allocate (prepare gp ptr s m)))) xs) :
    (∃ ss, Prefix.Trace Sample s ss ∧ Prefix.Aligned (Observes gp ptr) ss xs) ∧
    ((∀ u ∈ s.cpus, u.buf = []) → ∀ x ∈ xs, ∀ j (hx : j < x.cpus.length)
      (_hs : j < s.cpus.length) rd ra, fetch x.cpus[j] = some (.ld rd ra) →
        x.cpus[j].buf = [] ∧ dec (((bytes j).map UInt8.toNat).drop
          (bpos x.cpus[j].image x.cpus[j].pc.toNat)) = some (.ld rd ra,blen (.ld rd ra))) := by
  have code : Homes.Images (prepare gp ptr s m) bytes := by
    intro j hj
    have hs : j < s.cpus.length := by simpa [prepare] using hj
    simpa only [prepare,List.getElem_map,cpu] using images j hs
  obtain ⟨⟨_,path,aligned⟩,loads⟩ := Homes.checked_trace_words code (prepared_words h) tr
  have initial : Link gp ptr s (prepare gp ptr s m) := ⟨h.memory,rfl,h.checked,h.addresses⟩
  refine ⟨unbase initial path aligned,?_⟩
  intro empty x seen j hx hs rd ra ld
  have clear : ∀ u ∈ (prepare gp ptr s m).cpus, u.buf = [] := by
    intro u hu
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hu
    simp [cpu,liftQ,empty v hv]
  exact loads clear x seen j hx (by simpa [prepare] using hs) rd ra ld

/-- Actual addressing operand of a data access in the supported CFG image. -/
def operand : XInstr → Option Nat
  | .ld _ a | .st a _ => some a
  | _ => none

private theorem pointer {ptr : Mask} {p : List Control.Instr} {pc i a}
    (valid : p.all (allowed ptr)) (checked : p.all Homes.checked)
    (atPC : (place (p.map Homes.assign))[pc]? = some i)
    (use : operand (firstCode (place (p.map Homes.assign)) pc i) = some a) :
    ∃ r, ptr r = true ∧ homeO r = some a := by
  obtain ⟨j,hj,⟨rfl,eq⟩ | ⟨rfl,eq⟩⟩ := slots atPC
  · split at eq <;> cases eq <;> cases use
  · subst i
    rw [List.getElem_map] at use
    have h : j < p.length := by simpa using hj
    have ok := List.all_eq_true.mp valid _ (List.getElem_mem h)
    have home := List.all_eq_true.mp checked _ (List.getElem_mem h)
    have phys (r) (has : (homeO r).isSome) : homeO r = some (Homes.phys r) := by
      cases hr : homeO r <;> simp_all [Homes.phys]
    cases e : p[j] with
    | effect o =>
      rw [e] at use ok home
      cases o with
      | basic ins =>
        cases ins <;> simp [Homes.assign,relocate,firstCode,effectCode,operand] at use
        · subst a; exact ⟨_,(Bool.and_eq_true_iff.mp ok).1,phys _ (Bool.and_eq_true_iff.mp home).2⟩
        · subst a; exact ⟨_,(Bool.and_eq_true_iff.mp ok).1,phys _ (Bool.and_eq_true_iff.mp home).1⟩
      | _ => cases use
    | _ => rw [e] at use; cases use

private theorem address_reg {ptr : Mask} {p : List Control.Instr} {u v i a}
    (valid : p.all (allowed ptr)) (checked : p.all Homes.checked)
    (image : u.image = place (p.map Homes.assign)) (matchCPU : Match u v)
    (ld : fetch v = some i) (use : operand i = some a) : ∃ r, ptr r = true ∧ homeO r = some a := by
  cases matchCPU with
  | tested h => rw [fetch_tested h] at ld; cases ld; cases use
  | start =>
    rw [fetch_start] at ld
    obtain ⟨o,fetch,rfl⟩ := Option.map_eq_some_iff.mp ld
    dsimp only at image
    subst_vars
    exact pointer valid checked fetch use

/-- Both loads and stores use the source word's scaled address, with
alignment and space for all eight bytes, at every matched native sample. -/
theorem address {gp ptr s x} (aligned : gp % 8 = 0) (obs : Observes gp ptr s x)
    (j : Nat) (hs : j < s.cpus.length) (hx : j < x.cpus.length) {i a}
    (ld : fetch x.cpus[j] = some i) (use : operand i = some a) :
    ∃ r, ptr r = true ∧ homeO r = some a ∧
      x.cpus[j].regs a = gp + 8 * s.cpus[j].regs r ∧
      x.cpus[j].regs a % 8 = 0 ∧ x.cpus[j].regs a + 7 < W64 := by
  have regs := ((observations obs).2.2 j hs hx).1
  obtain ⟨p,link,b,alloc,g,proj,native⟩ := obs
  have hp : j < p.cpus.length := by simp [link.cpus,hs]
  have hb : j < b.cpus.length := alloc.length ▸ hp
  have hg : j < g.cpus.length := proj.length ▸ hb
  have cr := alloc.cpu j hp hb
  have img := (proj.cpu j hb hg).1
  rw [cr.code] at img
  have checked := cr.valid
  simp only [link.cpus,List.getElem_map,cpu] at checked img
  obtain ⟨r,addr,home⟩ := address_reg (link.valid _ (List.getElem_mem hs)) checked img
    (native.cpu j hg hx) ld use
  have eq := regs r a home
  simp only [file,addr,ite_true,va] at eq
  refine ⟨r,addr,home,eq.symm,?_,?_⟩
  · rw [← eq]; omega
  · rw [← eq]; exact link.fit _ (List.getElem_mem hs) _ addr

/-- Every sampled native memory operand decodes at the exact byte PC, not
just loads. Retirements after the end of code are excluded by `fetch`. -/
private theorem decode_access {gp ptr s m xs bytes} (images : Homes.Images s bytes)
    (tr : Prefix.Trace Step (compileMachine (transform (Homes.allocate (prepare gp ptr s m)))) xs)
    {x} (seen : x ∈ xs) (j : Nat) (hx : j < x.cpus.length) (hs : j < s.cpus.length)
    {i a} (atPC : fetch x.cpus[j] = some i) (access : operand i = some a) :
    dec (((bytes j).map UInt8.toNat).drop (bpos x.cpus[j].image x.cpus[j].pc.toNat)) =
      some (i,blen i) := by
  have eq := congrArg (fun codes => codes[j]?) (GuardTrace.image_at tr seen)
  simp [compileMachine,compileCpu,transform,instrument,Homes.allocate,Homes.allocateCpu,
    prepare,cpu,List.getElem?_eq_getElem hx,List.getElem?_eq_getElem hs] at eq
  have ok := images j hs
  rw [Homes.emit,ite_eq_left (images.admitted _ (List.getElem_mem hs))] at ok
  have decode := (GuardTrace.decoded (p := s.cpus[j].image.map Homes.assign)
    (bytes := bytes j) (decide_eq_true ok)).2
  rw [← eq] at decode
  unfold fetch fetchX at atPC
  split at atPC
  · obtain ⟨hk,hi⟩ := List.getElem?_eq_some_iff.mp atPC
    have d := (decode _ hk).2.1
    rw [hi] at d
    cases i <;> cases access <;> exact d
  · contradiction

/-- One coherent source trace supplies the actual address for each decoded
memory instruction. The same evidence also proves the ordinary-load FIFO
condition when the initial queues are empty. -/
theorem certified {gp ptr s m xs bytes} (h : Ready gp ptr s m)
    (images : Homes.Images s bytes) (empty : ∀ u ∈ s.cpus, u.buf = [])
    (tr : Prefix.Trace Step (compileMachine (transform (Homes.allocate (prepare gp ptr s m)))) xs) :
    ∃ ss, Prefix.Trace Sample s ss ∧ Prefix.Aligned (Observes gp ptr) ss xs ∧
      ∀ x ∈ xs, ∃ t ∈ ss, Observes gp ptr t x ∧
        ∀ j (hx : j < x.cpus.length) (ht : j < t.cpus.length) i a,
          fetch x.cpus[j] = some i → operand i = some a →
          dec (((bytes j).map UInt8.toNat).drop (bpos x.cpus[j].image x.cpus[j].pc.toNat)) =
            some (i,blen i) ∧
          (∃ r, ptr r = true ∧ homeO r = some a ∧
            x.cpus[j].regs a = gp + 8*t.cpus[j].regs r ∧
            x.cpus[j].regs a % 8 = 0 ∧ x.cpus[j].regs a + 7 < W64) ∧
          (∀ d, i = .ld d a → x.cpus[j].buf = []) := by
  obtain ⟨⟨ss,run,paired⟩,drained⟩ := checked_trace h images tr
  refine ⟨ss,run,paired,?_⟩
  intro x seen
  obtain ⟨t,member,obs⟩ := paired.right_mem x seen
  refine ⟨t,member,obs,?_⟩
  intro j hx ht i a fetchAt use
  have len := congrArg List.length (GuardTrace.image_at tr seen)
  simp [compileMachine,transform,Homes.allocate,prepare] at len
  have hs : j < s.cpus.length := len ▸ hx
  exact ⟨decode_access images tr seen j hx hs fetchAt use,
    address h.aligned obs j ht hx fetchAt use,
    fun d eq => (drained empty x seen j hx hs d a (fetchAt.trans (congrArg some eq))).1⟩

end FormLang.Backend.X64.TsoCfg.Base
