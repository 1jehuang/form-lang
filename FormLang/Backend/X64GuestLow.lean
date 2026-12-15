import FormLang.Backend.X64PairedService
import FormLang.Backend.X64GuestMeter

/-! Sequential guest body, from its first instruction to (but not including) RET.
RSI is a low word cursor. The shifted direct map is only a proof device: the
executing machine reads physical memory through the active user translation. -/
namespace FormLang.Backend.X64.Guest.Low
open Isa Sys KInvoke KService KBootPages Placement PairedService

/-- A single permitted cached mapping, not an assumption about a run. -/
def Hit (t : Tenant) (m : X86.MSt) : Prop :=
  m.cpl = 3 ∧ ∃ f, X86.look m.tlb (X86.pcid m) (X86.vpn (dataVA t)) = some f ∧
    X86.allowed m false (X86.wBit f) (X86.uBit f) (X86.pkOf f) = true ∧
    X86.fr f = dataPA t

/-- Paired jobs store three header words in the data page. The standalone
mailbox passes those values in registers and starts at word zero. -/
private def firstWord (t : Tenant) (skip : Nat) := (dataVA t + 8*skip) / 8
private def highWord (t : Tenant) (skip : Nat) := X86.KBASE / 8 + firstWord t skip

private theorem translateAt {t m skip} (small : skip ≤ 3) (hit : Hit t m) {j : Nat} (hj : j < 256) :
    8 * (firstWord t skip + j) < X86.KBASE ∧
    X86.xlate m (8 * (firstWord t skip + j)) false =
      (some (dataPA t + 8*skip + 8*j), m.tlb, 0, m.mem) := by
  obtain ⟨_,f,look,perm,addr⟩ := hit
  have facts : 8 * (firstWord t skip + j) < X86.KBASE ∧
      X86.vpn (8 * (firstWord t skip + j)) = X86.vpn (dataVA t) ∧
      8 * (firstWord t skip + j) % 4096 = 8*skip + 8*j := by
    cases t <;> simp [firstWord, dataVA, slot, X86.vpn, X86.KBASE] <;> omega
  refine ⟨facts.1, ?_⟩
  simp only [X86.xlate, Nat.not_le.mpr facts.1, ite_false, X86.hitOk, facts.2.1,
    look, Bool.not_false, Bool.true_or, ite_true, Option.getD_some, perm, addr,
    facts.2.2, Nat.add_assoc]

theorem translate {t m} (hit : Hit t m) {j : Nat} (hj : j < 256) :
    8 * (cursor t + j) < X86.KBASE ∧
    X86.xlate m (8 * (cursor t + j)) false =
      (some (dataPA t + 24 + 8*j), m.tlb, 0, m.mem) :=
  translateAt (skip := 3) (by decide) hit hj

/-- Ignore only GPRs and the two caches touched by a hit. -/
def fixed (x : XSt) : X86.MSt :=
  { x.m with reg := fun _ => 0, psc := fun _ _ _ => none, dc := fun _ => none }

/-- The shifted direct-map proof device. It runs in supervisor mode (`cpl := 0`)
because the direct map is supervisor-only; the executing machine stays at CPL 3. -/
private def rise (mem : Nat → Nat) (x : XSt) : XSt :=
  { x with m := { x.m with mem, cpl := 0, reg := fun q => if q = 6 then X86.KBASE / 8 + x.r q else x.r q } }

private theorem rise_set (mem : Nat → Nat) (x : XSt) (q v : Nat) :
    rise mem (x.set q v) = (rise mem x).set q (if q = 6 then X86.KBASE / 8 + v else v) := by
  simp only [rise, XSt.set, XSt.r, X86.upd]
  congr 2
  funext r
  by_cases h : r = q <;> simp [h,X86.upd]

private theorem rise_r (mem : Nat → Nat) (x : XSt) (q : Nat) :
    (rise mem x).r q = if q = 6 then X86.KBASE / 8 + x.r q else x.r q := rfl

-- Check the emitted arithmetic, including the one cursor increment. No other
-- instruction may inspect RSI, except the separately simulated load.
private def plain : XInstr → Bool
  | .movI d _ | .zero d => d != 6
  | .movR d a | .subR d a | .cmovb d a => d != 6 && a != 6
  | .lea d a b => (d == 6) == (a == 6) && b != 6
  | _ => false

private theorem commute (mem : Nat → Nat) (x : XSt) {i} (h : plain i) :
    rise mem (exec1 i x) = exec1 i (rise mem x) ∧ fixed (exec1 i x) = fixed x := by
  cases i <;> simp [plain] at h
  case lea d a b =>
    refine ⟨?_,rfl⟩
    have hd : d = 6 ↔ a = 6 := by rw [← beq_iff_eq, h.1, beq_iff_eq]
    by_cases ha : a = 6 <;> simp [exec1,x86_add,rise_set,rise_r,h.2,hd,ha,Nat.add_assoc]
  case cmovb d a =>
    cases e : x.cf <;> simp [exec1,show (rise mem x).cf = x.cf from rfl,e,rise_set,rise_r,h.1,h.2] <;> rfl
  case subR d a =>
    refine ⟨?_,rfl⟩
    simp only [exec1,rise_r,ite_eq_right h.1,ite_eq_right h.2]
    have eq := rise_set mem x d (wr ((x.r d : Int) - x.r a))
    rw [ite_eq_right h.1] at eq
    exact congrArg (fun z : XSt => {z with cf := decide (x.r d < x.r a), zf := decide (wr ((x.r d : Int) - x.r a) = 0)}) eq
  case zero d =>
    have eq := rise_set mem x d 0
    rw [ite_eq_right h] at eq
    exact ⟨congrArg (fun z : XSt => {z with cf := false, zf := true}) eq,rfl⟩
  case movI => exact ⟨by simp [exec1,x86_mov,rise_set,h],rfl⟩
  case movR => exact ⟨by simp [exec1,rise_set,rise_r,h.1,h.2],rfl⟩

private theorem block (mem : Nat → Nat) (x : XSt) {l : List XInstr} (h : l.all plain) :
    rise mem (execL l x) = execL l (rise mem x) ∧ fixed (execL l x) = fixed x := by
  induction l generalizing x with
  | nil => exact ⟨rfl,rfl⟩
  | cons i l ih =>
    simp only [List.all_cons,Bool.and_eq_true] at h
    obtain ⟨a,b⟩ := commute mem x h.1
    obtain ⟨c,d⟩ := ih (exec1 i x) h.2
    rw [a] at c
    exact ⟨c,d.trans b⟩

private def check : Instr → Bool
  | .basic (.ld 18 1) => true
  | .basic b => ((lowerB b).toOption.getD []).all plain
  | .bz r _ => homeO r != some 6
  | .jmp _ => true

private theorem shape {pc i} (h : fetch guestCode pc = some i) : check i :=
  List.all_eq_true.mp (show guestCode.all check = true by decide) i
    (List.mem_of_getElem? (fetch_some h).2.2)

private structure Data (t : Tenant) (skip n : Nat) (mem : Nat → Nat) (x : XSt) : Prop where
  hit : Hit t x.m
  small : skip ≤ 3
  words : ∀ j, j < n → x.m.mem (dataPA t + 8*skip + 8*j) = mem (0 + 8*(highWord t skip+j) - X86.KBASE)

private theorem Data.keep {t skip n mem x y} (h : Data t skip n mem x) (e : fixed y = fixed x) :
    Data t skip n mem y := by
  have a : Hit t (fixed x) := h.hit
  have b : ∀ j, j < n → (fixed x).mem (dataPA t + 8*skip + 8*j) =
      mem (0 + 8*(highWord t skip+j) - X86.KBASE) := h.words
  rw [← e] at a b
  exact ⟨a,h.small,b⟩

private def touch (x : XSt) (a p : Nat) : XSt :=
  {x with m := {x.m with psc := X86.fillPsc x.m a, dc := X86.dcAcc x.m a p}}

private theorem read {t x j skip} (small : skip ≤ 3) (hit : Hit t (XSt.m x)) (hj : j < 256) :
    let a := 8 * (firstWord t skip + j)
    let p := dataPA t + 8*skip + 8*j
    exec1 (.ld 11 T) (x.set T a) = (touch (x.set T a) a p).set 11 (x.m.mem p) := by
  intro a p
  have tr := (translateAt small (m := (x.set T a).m) (t := t) hit hj).2
  have eq : (x.set T a).m.reg T = 8 * (firstWord t skip + j) := by
    change (x.set T a).r T = a
    simp
  simp only [exec1,x86,X86.step,eq,tr]
  rfl

private theorem basic {t skip n mem x} {E : Env} {s pc b l} (dat : Data t skip n mem x) (hn : n ≤ 256)
    (gp : E.gp = 0) (rel : Rel E s (rise mem x))
    (hf : fetch guestCode pc = some (.basic b)) (hl : lowerB b = .ok l)
    (safe : Safe E (.basic b) s)
    (span : ∀ j, KAccess.Reads s (.basic b) j → ∃ k, k < n ∧ j = highWord t skip + k) :
    Rel E (execB b s) (rise mem (execL l x)) ∧ fixed (execL l x) = fixed x ∧
    ∀ i ∈ l, isSeq i = true := by
  obtain ⟨high,seq⟩ := sim_basic hl rel safe
  have casesB : b = .ld 18 1 ∨ l.all plain := by
    have sh := shape hf
    unfold check at sh
    split at sh <;> rename_i he <;> cases he
    · exact .inl rfl
    · rw [hl] at sh; exact .inr sh
  rcases casesB with rfl | ok
  · have eq : l = [.leaS T GP 6,.ld 11 T] := by
      change Except.ok _ = Except.ok l at hl
      exact (Except.ok.inj hl).symm
    subst l
    obtain ⟨j,hj,ptr⟩ := span (s.regs 1) rfl
    have rsi : x.r 6 = firstWord t skip + j := by
      have r : X86.KBASE / 8 + x.r 6 = s.regs 1 := rel.reg 1 6 rfl
      unfold highWord at ptr
      omega
    have r15 : x.r GP = 0 := rel.gpx.trans gp
    have value : x.m.mem (dataPA t + 8*skip + 8*j) = s.mem (s.regs 1) := by
      have e := rel.mem (s.regs 1) safe
      rw [gp,ptr] at e
      rw [ptr,dat.words j hj]; exact e
    simp only [execL,List.foldl_cons,List.foldl_nil,show exec1 (.leaS T GP 6) x =
      x.set T (8 * (firstWord t skip + j)) by simp [exec1,r15,rsi],read dat.small dat.hit (Nat.lt_of_lt_of_le hj hn),value]
    refine ⟨(rel.set (rd := 18) (q := 11) rfl (rel.mword _ safe)).congr ?_ rfl,rfl,seq⟩
    intro q _ hq
    by_cases e : q = 11 <;> simp [rise,touch,XSt.r,XSt.set,X86.upd,hq,e]
  · obtain ⟨a,b⟩ := block mem x ok
    rw [a]; exact ⟨high,b,seq⟩

private theorem one {t skip n mem x} {E : Env} {s pc i} (dat : Data t skip n mem x) (hn : n ≤ 256)
    (gp : E.gp = 0) (rel : Rel E s (rise mem x))
    (hf : fetch guestCode pc = some i) (safe : Safe E i s)
    (span : ∀ j, KAccess.Reads s i j → ∃ k, k < n ∧ j = highWord t skip + k) :
    ∃ y, XSteps guestProgram (start guestCode pc.toNat) x
      (start guestCode (stepI i pc s).1.toNat) y (xLen i) ∧
      Rel E (stepI i pc s).2.1 (rise mem y) ∧ fixed y = fixed x := by
  obtain ⟨h0,hk,hi⟩ := fetch_some hf
  rw [List.getElem?_eq_getElem hk,Option.some.injEq] at hi
  obtain ⟨l,pre,post,hl,prog,len⟩ :=
    (lowerFrom_layout guestCode [.ret] guestCode 0 guestProgram guest_lower).1 pc.toNat hk
  rw [Nat.zero_add,hi] at hl
  change pre.length = start guestCode pc.toNat at len
  have fall := start_succ guestCode hk
  rw [hi, ← len] at fall
  rw [← len]
  cases i with
  | basic b =>
    obtain ⟨rep,keep,seq⟩ := basic dat hn gp rel hf hl safe span
    have run := run_seq guestProgram post l pre x (by simp [prog]) seq
    have size := lowerI_len hl
    rw [size] at run
    refine ⟨_,?_,rep,keep⟩
    simp only [stepI,show (pc+1).toNat = pc.toNat+1 by omega,fall,Int.natCast_add]
    exact run
  | jmp d =>
    obtain ⟨o,ho,rfl⟩ := lowerI_jmp hl
    have off := (tgt_ok ho).2.2
    rw [Int.toNat_of_nonneg h0,← len] at off
    refine ⟨x,.step (i := .jmp o) (by rw [prog]; simp [fetchX]) ?_ .refl,rel,rfl⟩
    simp [next,stepI,off]; omega
  | bz r d =>
    obtain ⟨q,o,hq,ho,rfl⟩ := lowerI_bz hl
    have off := (tgt_ok ho).2.2
    rw [Int.toNat_of_nonneg h0,← len] at off
    have ne : q ≠ 6 := by
      have a := shape hf
      simpa [check,hq] using a
    have reg := rel.reg r q hq
    rw [rise_r,ite_eq_right ne] at reg
    have second : fetchX guestProgram (pre.length + 1) = some (.jz (o-1)) := by
      rw [prog]; unfold fetchX
      rw [ite_eq_left (by omega), show ((pre.length : Int) + 1).toNat = pre.length + 1 by omega]
      simp [List.append_assoc]
    refine ⟨exec1 (.test q) x,.step (i := .test q) (pc' := pre.length+1)
      (by rw [prog]; simp [fetchX]) rfl (.step second ?_ .refl),?_,rfl⟩
    · by_cases h : s.regs r = 0
      · simp [next,exec1,reg,h,stepI,off]; omega
      · simp only [next,exec1,reg,h,stepI,decide_false,ite_false,
          show (pc+1).toNat = pc.toNat+1 by omega,fall]
        simp [xLen]; omega
    · exact rel.congr (fun _ _ _ => rfl) rfl

private theorem follow {q t skip mem E s₀ pc s pc' s' c n d x}
    (load : Loaded q (highWord t skip) s₀) (gp : Env.gp E = 0)
    (path : Steps guestCode 0 s₀ pc s d) (run : SRun guestCode E pc s pc' s' c n)
    (dat : Data t skip q.code.length mem x) (rel : Rel E s (rise mem x)) :
    ∃ y, XSteps guestProgram (start guestCode pc.toNat) x (start guestCode pc'.toNat) y n ∧
      Rel E s' (rise mem y) ∧ fixed y = fixed x := by
  induction run generalizing d x with
  | refl => exact ⟨x,.refl,rel,rfl⟩
  | step hf he safe _ ih =>
    have first := one dat load.capacity gp rel hf safe (by
      intro j read
      obtain ⟨eq,lt⟩ := (KAccess.guest_prefix path hf j).1 read
      rw [load.base] at eq
      rw [load.len,load.gas,Nat.min_self] at lt
      exact ⟨_,lt,eq⟩)
    rw [he] at first
    obtain ⟨y,a,r,k⟩ := first
    obtain ⟨z,b,r',k'⟩ := ih (path.trans (.step hf he .refl)) (dat.keep k) r
    exact ⟨z,a.trans b,r',k'.trans k⟩

/-- Actual body entry. Only the payload must agree with the image in physical
memory. Header words have already been passed in registers. -/
structure Entry (b : ByteArray) (t : Tenant) (q : Request) (x : XSt) : Prop where
  hit : Hit t x.m
  zero : x.r GP = 0
  arg : x.r 7 = q.input.toNat
  ptr : x.r 6 = cursor t
  len : x.r 2 = q.code.length
  gas : x.r 1 = q.code.length
  fit : ∀ u, x.r u < W
  payload : ∀ j, j < q.code.length → x.m.mem (dataPA t + 24 + 8*j) = entry b (root t+4) (3+j)

private def env (p x : XSt) : Env :=
  {wEnv 0 p with sp := x.r RSP, m0 := p.m.mem}

private theorem enter {b t q x} (h : Input b t q) (e : Entry b t q x) :
    let p := project b t x
    Rel (env p x) (source b t x) (rise p.m.mem x) := by
  intro p
  have a := start_ok h x 0
  refine ⟨e.zero,rfl,?_,a.words,a.mem,a.fits,fun _ _ => rfl,by simp [rise]⟩
  intro r u hu
  rw [← a.regs r u hu, rise_r]
  have ne := (homeO_ne hu).2.1
  change _ = (if u = 7 then entry b (root t+4) 0 else if u = 6 then base t else
    if u = 2 then entry b (root t+4) 1 else if u = 1 then entry b (root t+4) 2 else
    if u = RSP then sp else x.r u % W)
  simp only [h.input,h.count,h.gas,Nat.mod_eq_of_lt (e.fit u),ite_eq_right ne]
  by_cases h6 : u = 6
  · subst u; simp [e.ptr,base]
  · rw [ite_eq_right h6,ite_eq_right h6]
    repeat' first | exact rfl | (split; subst u; first | exact e.arg | exact e.len | exact e.gas)

/-- Shifted comparison run starts with the projected register file and zero GP. -/
def shifted (b : ByteArray) (t : Tenant) (x : XSt) := (project b t x).set GP 0

def stop : Int := start guestCode guestCode.length

def reply (y : XSt) : Response :=
  if y.r 8 = 1 then .result (UInt8.ofNat (y.r 9)) else .invalid

/-- Same retirement count and home registers (modulo the cursor shift),
including rejection. All physical cells and translation context survive. -/
structure Post (b : ByteArray) (t : Tenant) (q : Request) (x y : XSt) (n : Nat) : Prop where
  atRet : fetchX guestProgram stop = some .ret
  mem : y.m.mem = x.m.mem
  context : fixed y = fixed x
  hit : Hit t y.m
  stack : y.r RSP = x.r RSP
  baseZero : y.r GP = 0
  canonical : (y.r 8 = 0 ∧ y.r 9 = 0) ∨ (y.r 8 = 1 ∧ y.r 9 < 256)
  answer : reply y = (engine q.input q.code).elim .invalid Response.result
  predicted : predict b t = some (reply y)
  bound : n ≤ 95 * q.code.length + 60
  compare : ∃ z, XSteps guestProgram 0 (shifted b t x) stop z n ∧
    ∀ r u, homeO r = some u → z.r u = if u = 6 then X86.KBASE / 8 + y.r u else y.r u

-- The frame contents and RSP are not part of Safe. Both views use the same
-- window, but their stack values need not even be related for this body.
private theorem rebase {p x y pc s pc' s' c n}
    (run : SRun guestCode (env p x) pc s pc' s' c n) :
    SRun guestCode (env p y) pc s pc' s' c n := by
  induction run with
  | refl => exact .refl
  | @step _ _ i _ _ _ _ _ _ _ hf he safe _ ih =>
    refine .step hf he ?_ ih
    cases i with
    | basic b => cases b <;> exact safe
    | _ => exact safe

private theorem byte_result {m a p n g v} (small : a < 256)
    (e : KGuest.interpret m a p n g = some v) : v < 256 := by
  induction n generalizing a p g with
  | zero => simp [KGuest.interpret] at e; exact e ▸ small
  | succ n ih =>
    cases g with
    | zero => simp [KGuest.interpret] at e
    | succ g =>
      rw [KGuest.interpret] at e
      cases op : KGuest.step a (m p) with
      | none => simp [op] at e
      | some k =>
        rw [op] at e
        apply ih (a := k) (p := p+1) (g := g) _ e
        unfold KGuest.step at op
        split at op <;> simp at op <;> omega

private theorem measured {b t q x} (h : Input b t q) (e : Entry b t q x) :
    ∃ y n, XSteps guestProgram 0 x stop y n ∧ Post b t q x y n ∧
      n = 7 + meter q.input.toNat q.code := by
  let p := project b t x
  have a := start_ok h x 0
  have high : Rel (env p p) (source b t x) (shifted b t x) := by
    refine ⟨by simp [shifted,env,wEnv],by simp [shifted,env,p,RSP,GP],?_,a.words,a.mem,a.fits,
      fun _ _ => rfl,a.supervisor⟩
    intro r u hu
    simp [shifted,(homeO_ne hu).2.2.2.2,a.regs r u hu]
  have dat : Data t 3 q.code.length p.m.mem x := by
    refine ⟨e.hit,by decide,?_⟩
    intro j hj
    rw [e.payload j hj]
    exact (payload_word b t (fun j => x.m.mem j % W) (Nat.lt_of_lt_of_le hj h.len)).symm
  obtain ⟨s,c,n,z,run,contract,steps,rep,ret,ok,val,answer,_,bound⟩ := guest_loaded (E := env p p) a.load a.span high
  have lowRun : SRun guestCode (env p x) 0 (source b t x) guestCode.length s c n := rebase run
  obtain ⟨y,path,low,keep⟩ := follow a.load rfl .refl lowRun dat (enter h e)
  have same : ∀ r u, homeO r = some u → z.r u = if u = 6 then X86.KBASE / 8 + y.r u else y.r u := by
    intro r u hu
    exact (rep.reg r u hu).trans (low.reg r u hu).symm
  have result : reply y = (engine q.input q.code).elim .invalid Response.result := by
    unfold reply
    rw [← show z.r 8 = y.r 8 from same 4 8 rfl, ← show z.r 9 = y.r 9 from same 5 9 rfl,ok,val]
    exact answer
  have canon : (y.r 8 = 0 ∧ y.r 9 = 0) ∨ (y.r 8 = 1 ∧ y.r 9 < 256) := by
    rw [← show z.r 8 = y.r 8 from same 4 8 rfl, ← show z.r 9 = y.r 9 from same 5 9 rfl,ok,val,
      contract.output.status,contract.output.result,a.load.arg]
    cases eq : KGuest.interpret _ _ _ _ _ with
    | none => exact .inl ⟨rfl,rfl⟩
    | some v => exact .inr ⟨rfl,byte_result q.input.toNat_lt eq⟩
  have frame := congrArg X86.MSt.mem keep
  exact ⟨y,n,by simpa [stop,start] using path,
    ⟨ret,frame,keep,(dat.keep keep).hit,low.rsp,low.gpx,canon,result,by rw [prediction h,result],
      bound,z,steps,same⟩,meter_srun a.load run⟩

theorem execute {b t q x} (h : Input b t q) (e : Entry b t q x) :
    ∃ y n, XSteps guestProgram 0 x stop y n ∧ Post b t q x y n := by
  obtain ⟨y,n,steps,post,_⟩ := measured h e
  exact ⟨y,n,steps,post⟩

/-- Exact count on every paired guest body return, including rejection
paths. The source run already used for refinement supplies the meter. -/
theorem paired_price {b t q x y n} (h : Input b t q) (e : Entry b t q x)
    (path : XSteps guestProgram 0 x stop y n) : n = 7 + meter q.input.toNat q.code := by
  obtain ⟨_,_,run,post,price⟩ := measured h e
  exact (ret_det post.atRet path run).2.trans price

theorem every_return {b t q x y n} (h : Input b t q) (e : Entry b t q x)
    (path : XSteps guestProgram 0 x stop y n) : Post b t q x y n := by
  obtain ⟨z,m,run,post⟩ := execute h e
  obtain ⟨rfl,rfl⟩ := ret_det post.atRet path run
  exact post

/-- Concrete body state with the private physical page populated from the ELF.
The cached read mapping is supplied here, not derived from a boot execution. -/
def input (b : ByteArray) (t : Tenant) (rest : Nat → Nat) : XSt :=
  let word := entry b (root t + 4)
  { m := {
      reg := fun r => match r with
        | 7 => word 0 | 6 => cursor t | 2 => word 1 | 1 => word 2
        | 4 => sp - X86.KBASE - 48 | _ => 0
      mem := fun p => if dataPA t ≤ p ∧ p < dataPA t + 4096 then
        word ((p - dataPA t) / 8) else rest p
      cr3 := root t * 4096
      tlb := fun q v => if q = 0 ∧ v = X86.vpn (dataVA t) then some (2^63 + dataPA t + 6) else none
      btb := fun _ => none
      specCtrl := 0
      cpl := 3 } }

theorem cached (b t rest) : Hit t (input b t rest).m := by
  refine ⟨rfl,2^63 + dataPA t + 6,?_,?_,?_⟩
  · simp [input,X86.look,X86.pcid]
  · simp only [input,X86.allowed]; cases t <;> decide
  · cases t <;> decide

theorem ready {b t q} (h : Input b t q) (rest : Nat → Nat) : Entry b t q (input b t rest) := by
  refine ⟨cached ..,rfl,h.input,rfl,h.count,h.gas,?_,?_⟩
  · intro u
    have small : 256 < W := by decide
    simp only [input,XSt.r]
    split
    · rw [h.input]; exact Nat.lt_trans q.input.toNat_lt small
    · cases t <;> decide
    · rw [h.count]; exact Nat.lt_of_le_of_lt h.len small
    · rw [h.gas]; exact Nat.lt_of_le_of_lt h.len small
    · decide
    · decide
  · intro j hj
    have := h.len
    simp only [input,ite_eq_left (show dataPA t ≤ dataPA t + 24 + 8*j ∧
      dataPA t + 24 + 8*j < dataPA t + 4096 by omega)]
    rw [show (dataPA t + 24 + 8*j - dataPA t) / 8 = 3+j by omega]

/-- For either tenant the active user hit agrees with the accepted job's
four-level read mapping, and execution needs no extra entry assumptions. -/
theorem paired {b t q} (h : Input b t q) (rest : Nat → Nat) :
    let x := input b t rest
    x.m.cr3 = jobCR3 b t ∧
    (∀ j, j < q.code.length →
      Walk b (x.m.cr3 / 4096) .read (8 * (cursor t + j)) (dataPA t + 24 + 8*j) ∧
      X86.xlate x.m (8 * (cursor t + j)) false =
        (some (dataPA t + 24 + 8*j),x.m.tlb,0,x.m.mem)) ∧
    ∃ y n, XSteps guestProgram 0 x stop y n ∧ Post b t q x y n := by
  intro x
  have pages : KBootPages.accept b := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h.image).1).1
  have cr : x.m.cr3 = jobCR3 b t := by
    simp only [KBootPages.accept,Bool.and_eq_true,List.all_eq_true,beq_iff_eq] at pages
    exact (pages.2 t (by cases t <;> simp)).symm
  have e := ready h rest
  refine ⟨cr,?_,execute h e⟩
  intro j hj
  have lt := Nat.lt_of_lt_of_le hj h.len
  refine ⟨?_,(translate e.hit lt).2⟩
  have off : 8 * (cursor t + j) = dataVA t + (24 + 8*j) := by
    cases t <;> simp [cursor,dataVA,slot] <;> omega
  rw [cr,off,data_walk pages t .read (by omega)]
  exact ⟨by decide,Nat.add_assoc ..⟩

/-! ## Requests staged in RAM instead of a paired ELF record

The pilot passes the three header words in registers. It does not reserve
space for them at the start of its page. In particular, no paired-image
acceptance or prediction premise belongs in this contract. -/

structure Staged (t : Tenant) (q : Request) (x : XSt) : Prop where
  hit : Hit t x.m
  small : q.code.length ≤ 256
  arg : x.r 7 = q.input.toNat
  ptr : x.r 6 = dataVA t / 8
  len : x.r 2 = q.code.length
  gas : x.r 1 = q.code.length
  fit : ∀ u, x.r u < W
  payload : ∀ j, j < q.code.length → x.m.mem (dataPA t + 8*j) = loadCode q.code j

/-- A comparison memory for the ISA proof. Only the payload interval is ever
read; this is not the memory of the executing guest. -/
private def compareMem (t : Tenant) (q : Request) (p : Nat) :=
  loadCode q.code ((p - dataVA t) / 8)

private theorem compare_word (t : Tenant) (q : Request) (j : Nat) :
    compareMem t q (0 + 8*(highWord t 0 + j) - X86.KBASE) = loadCode q.code j := by
  unfold compareMem
  congr 1
  cases t <;> simp [highWord, firstWord, dataVA, slot, X86.KBASE] <;> omega

private theorem staged_span (t : Tenant) (j : Nat) (lt : j < 256) (n : Nat) (m : Nat → Nat) :
    Win ⟨0, n, frame sp, m⟩ (highWord t 0+j) := by
  simp only [Win, frame_bytes]
  cases t <;> simp [highWord, firstWord, dataVA, slot, X86.KBASE] <;> omega

private theorem staged_reg {x t q} (e : Staged t q x) (r : Nat) :
    (rise (compareMem t q) x).r r < W := by
  rw [rise_r]
  split
  · next h => rw [h, e.ptr]; cases t <;> decide
  · exact e.fit r

/-- No assumed run: the bounded, register-supplied payload reaches the return
sequence using the same guest program as the paired ABI. -/
theorem staged_meter {t q x} (e : Staged t q x) (zero : x.r GP = 0) :
    ∃ y n, XSteps guestProgram 0 x stop y n ∧ fixed y = fixed x ∧
      y.r RSP = x.r RSP ∧ reply y = (engine q.input q.code).elim .invalid Response.result ∧
      ((y.r 8 = 0 ∧ y.r 9 = 0) ∨ (y.r 8 = 1 ∧ y.r 9 < 256)) ∧
      n = 7 + meter q.input.toNat q.code := by
  let mem := compareMem t q
  let E : Env := ⟨0, x.r RSP, frame sp, mem⟩
  let s : MSt := ⟨fun i => (rise mem x).r ((homeO i).getD 0), fun a => mem (0+8*a-X86.KBASE)⟩
  have load : Loaded q (highWord t 0) s := by
    refine ⟨e.small, e.arg, ?_, e.len, e.gas, fun j _ => compare_word t q j⟩
    change X86.KBASE / 8 + x.r 6 = highWord t 0
    rw [e.ptr]; rfl
  have rel : Rel E s (rise mem x) := by
    refine ⟨zero, rfl, ?_, fun r _ _ => staged_reg e ((homeO r).getD 0),
      fun _ _ => rfl, ?_, fun _ _ => rfl, by simp [rise]⟩
    · intro r u h
      change (rise mem x).r u = (rise mem x).r ((homeO r).getD 0)
      rw [h]; rfl
    · intro a _
      exact Nat.lt_trans (UInt8.toNat_lt _) (by decide : 256 < W)
  have dat : Data t 0 q.code.length mem x := by
    refine ⟨e.hit, by decide, fun j hj => ?_⟩
    simp only [mem, Nat.mul_zero, Nat.add_zero, e.payload j hj, compare_word]
  obtain ⟨v,c,n,z,run,contract,_,_,_,_,_,answer,_,_⟩ :=
    guest_loaded (E := E) load (fun j hj => staged_span t j (Nat.lt_of_lt_of_le hj e.small) (x.r RSP) mem) rel
  obtain ⟨y,path,low,keep⟩ := follow load rfl .refl run dat rel
  have ok : y.r 8 = v.regs 4 := low.reg 4 8 rfl
  have value : y.r 9 = v.regs 5 := low.reg 5 9 rfl
  refine ⟨y,n,by simpa [stop,start] using path,keep,low.rsp,?_,?_,meter_srun load run⟩
  · unfold reply; rw [ok, value]; exact answer
  · rw [ok,value,contract.output.status,contract.output.result,load.arg]
    cases eq : KGuest.interpret _ _ _ _ _ with
    | none => exact .inl ⟨rfl,rfl⟩
    | some v => exact .inr ⟨rfl,byte_result q.input.toNat_lt eq⟩

/-- Retain the original length-only interface for callers not inspecting the program. -/
theorem staged_execute {t q x} (e : Staged t q x) (zero : x.r GP = 0) :
    ∃ y n, XSteps guestProgram 0 x stop y n ∧ fixed y = fixed x ∧
      y.r RSP = x.r RSP ∧ reply y = (engine q.input q.code).elim .invalid Response.result ∧
      ((y.r 8 = 0 ∧ y.r 9 = 0) ∨ (y.r 8 = 1 ∧ y.r 9 < 256)) ∧
      n ≤ 95*q.code.length + 60 := by
  obtain ⟨y,n,path,ctx,rsp,answer,canon,eq⟩ := staged_meter e zero
  have := meter_bound q.input.toNat q.code
  exact ⟨y,n,path,ctx,rsp,answer,canon,by omega⟩

end FormLang.Backend.X64.Guest.Low
