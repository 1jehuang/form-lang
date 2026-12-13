import FormLang.Backend.X64PairedService
import FormLang.Sys.KScrub
import FormLang.Architecture.BootExecution

/-! SERVICE quota at the supervisor call boundary. Physical memory is indexed
by words. Reset uses absolute indices, admission sees ACCOUNT-relative indices.
The wrapper stores, guards and call order model the linked sites, not x86 Eval. -/
namespace FormLang.Sys.KBootQuota
open Isa KAdmission Architecture

def base := 0x400000 / 8
def idOf (i : Bool) : Tenant := if i then 1 else 0
def addr (i : Bool) := base + row (idOf i)
def saved (i : Bool) := 0x101000 / 8 + i.toNat
def data (i : Bool) := (if i then 0x111000 else 0x107000) / 8
def arena (m : Mem) : Mem := fun j => m (base + j)
def args (r m : Mem) (a b : Nat) : MSt := ⟨upd (upd r 0 a) 1 b, m⟩

theorem layout : base * 8 = 0x400000 ∧ (base + Kernel.CUR)*8 = 0x4001e0 ∧
    addr false * 8 = 0x600200 ∧ addr true * 8 = 0x600238 ∧
    addr false = 0xc0040 ∧ addr true + 7 = addr false + 14 ∧
    Kernel.rec (idOf false).val = 64 ∧ Kernel.rec (idOf true).val = 68 := by decide

structure Row (m : Mem) (i : Bool) (cap p e q : Nat) : Prop where
  capacity : m (addr i) = cap
  phase : m (addr i + 1) = p
  epoch : m (addr i + 2) = e
  charge : m (addr i + 3) = q
  spare : m (addr i + 4) = 0 ∧ m (addr i + 5) = 0 ∧ m (addr i + 6) = 0

def Held (m : Mem) (i : Bool) (fuel : Nat) (done : Bool) :=
  m (saved i) = fuel + 1 ∧ fuel ≤ 256 ∧
  Row m i 257 (if done then 0 else 2) done.toNat (if done then 0 else fuel+1)

def select (m : Mem) (i : Bool) := upd m (base + Kernel.CUR) (Kernel.rec (idOf i).val)
def setup (m : Mem) (i : Bool) :=
  upd (upd (select m i) (addr i) 257) (saved i) (m (data i + 2) + 1)

def Call (r : Mem) (i : Bool) (op : Op) (m n : Mem) (bit : Nat) :=
  ∃ u c, Eval (gen (transition (idOf i) false op)) (args r (arena m) 0 (m (saved i))) u c ∧
    u.regs 16 = bit ∧ arena n = u.mem ∧ ∀ j < base, n j = m j

/-- The witnesses are not favorable choices of scratch or execution. -/
theorem Call.exact {r i op m n bit} (h : Call r i op m n bit) (scratch : Mem)
    {v c} (ev : Eval (gen (transition (idOf i) false op))
      (args scratch (arena m) 0 (m (saved i))) v c) : v.regs 16 = bit ∧ v.mem = arena n := by
  obtain ⟨u,_,e,b,view,_⟩ := h
  obtain ⟨_,_,a,x⟩ := transition_spec (idOf i) false op (args r (arena m) 0 (m (saved i)))
  obtain ⟨_,_,d,y⟩ := transition_spec (idOf i) false op (args scratch (arena m) 0 (m (saved i)))
  obtain rfl := (Eval.det e a).1
  obtain rfl := (Eval.det ev d).1
  rw [view,← b]
  rcases x with ⟨p,bx,mx⟩ | ⟨p,bx,mx⟩ <;> rcases y with ⟨q,by',my⟩ | ⟨q,by',my⟩
  · rw [bx,by',mx,my]; exact ⟨rfl,rfl⟩
  · exact False.elim (q p)
  · exact False.elim (p q)
  · rw [bx,by',mx,my]; exact ⟨rfl,rfl⟩

-- Exact physical frame for each successful admission.
def Frame (i : Bool) (m n : Mem) := ∀ j, j ≤ addr i ∨ addr i + 3 < j → n j = m j

private theorem step (r m : Mem) (i : Bool) (op : Op) (q : Nat)
    (cur : m (base + Kernel.CUR) = Kernel.rec (idOf i).val)
    (charge : m (saved i) = q) (lo : 0 < q) (hi : q ≤ 257)
    (h : Row m i 257 op.before 0 (if op = .reserve then 0 else q)) :
    ∃ n, Call r i op m n 1 ∧ Frame i m n ∧
      Row n i 257 op.after (if op = .finish then 1 else 0) (if op = .finish then 0 else q) := by
  let s := args r (arena m) 0 (m (saved i))
  have ok : Allowed (idOf i) false op s := by
    refine ⟨cur,h.phase,h.epoch,by change 0 < maxWord; decide,?_,?_,?_,?_⟩
    · change 0 < m (saved i); omega
    · change m (addr i) ≤ maxWord; rw [h.capacity]; decide
    · change m (saved i) + m (addr i + 6) ≤ m (addr i)
      rw [h.spare.2.2, h.capacity]; omega
    · change m (addr i + 3) = (if op = .reserve then 0 else m (saved i))
      rw [charge]; exact h.charge
  obtain ⟨u,c,ev,res⟩ := transition_spec (idOf i) false op s
  obtain ⟨_,bit,mem⟩ := res.resolve_right (fun bad => bad.1 ok)
  let n : Mem := fun j => if j < base then m j else u.mem (j-base)
  have view : arena n = u.mem := by funext j; simp [arena,n]; omega
  have below : ∀ j < base, n j = m j := fun j hj => ite_eq_left hj
  have frame : Frame i m n := by
    intro j hj
    by_cases lt : j < base
    · exact below j lt
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt lt)
    change arena n k = arena m k
    rw [view,mem]
    unfold addr at hj
    simp [commit,slot,upd,show k ≠ row (idOf i) + 1 by omega,
      show k ≠ row (idOf i) + 2 by omega,show k ≠ row (idOf i) + 3 by omega,s,args]
  refine ⟨n,⟨u,c,ev,bit,view,below⟩,frame,⟨(frame _ (by omega)).trans h.capacity,?_,?_,?_,?_⟩⟩
  · change arena n (slot (idOf i) false) = _; rw [view,mem]; simp [commit,upd]
  · change arena n (slot (idOf i) false + 1) = _; rw [view,mem]; simp [commit,upd,s,args]
  · change arena n (slot (idOf i) false + 2) = _; rw [view,mem]; simp [commit,upd,s,args,charge]
  · rw [frame _ (by omega), frame (addr i + 5) (by omega), frame (addr i + 6) (by omega)]
    exact h.spare

private theorem bounds (i : Bool) : saved i < base ∧ base + Kernel.CUR < addr i ∧
    (addr i + 6 < addr (!i) ∨ addr (!i) + 6 < addr i) ∧
    saved i ≠ saved (!i) ∧ data i + 1024 < base ∧ saved (!i) < data i ∧ saved i < data i := by
  cases i <;> decide

def Same (i : Bool) (m n : Mem) := n (saved i) = m (saved i) ∧
  ∀ k, k ≤ 6 → n (addr i + k) = m (addr i + k)

theorem Held.move {i m n l d} (h : Held m i l d) (f : Same i m n) : Held n i l d := by
  obtain ⟨s,b,c,p,e,q,z⟩ := h
  have cap := f.2 0 (by decide)
  refine ⟨f.1.trans s,b,cap.trans c,(f.2 1 (by decide)).trans p,(f.2 2 (by decide)).trans e,
    (f.2 3 (by decide)).trans q,?_⟩
  rw [f.2 4 (by decide),f.2 5 (by decide),f.2 6 (by decide)]; exact z

private theorem Frame.peer {i m n} (f : Frame i m n) : Same (!i) m n := by
  have := bounds i
  have := bounds (!i)
  exact ⟨f _ (by omega),fun k _ => f _ (by omega)⟩

private theorem Same.trans {i m n o} (f : Same i m n) (g : Same i n o) : Same i m o :=
  ⟨g.1.trans f.1, fun k h => (g.2 k h).trans (f.2 k h)⟩

def Launch (r m : Mem) (i : Bool) (n : Mem) :=
  m (data i + 2) ≤ 256 ∧ ∃ u, Call r i .reserve (setup m i) u 1 ∧
    Row u i 257 1 0 (m (data i + 2) + 1) ∧ Call r i .dispatch u n 1

theorem launch (r m : Mem) (i : Bool) (empty : Row m i 0 0 0 0)
    (valid : m (data i + 2) ≤ 256) :
    ∃ n, Launch r m i n ∧ Held n i (m (data i + 2)) false ∧ Same (!i) m n ∧
      n (data (!i) + 2) = m (data (!i) + 2) := by
  have b := bounds i
  have d := bounds (!i)
  have outside (j : Nat) (hj : j ≠ saved i) (hc : j ≠ base + Kernel.CUR) (ha : j ≠ addr i) :
      setup m i j = m j := by simp [setup,select,upd,hj,hc,ha]
  have cur : setup m i (base + Kernel.CUR) = Kernel.rec (idOf i).val := by
    simp [setup,select,upd,show base + Kernel.CUR ≠ saved i by omega,
      show base + Kernel.CUR ≠ addr i by omega]
  have save : setup m i (saved i) = m (data i + 2) + 1 := by simp [setup,upd]
  have init : Row (setup m i) i 257 0 0 0 := by
    have off (k : Nat) (h : 0 < k) := outside (addr i + k) (by omega) (by omega) (by omega)
    refine ⟨?_,(off 1 (by decide)).trans empty.phase,(off 2 (by decide)).trans empty.epoch,
      (off 3 (by decide)).trans empty.charge,?_⟩
    · simp [setup,upd,show addr i ≠ saved i by omega]
    · rw [off 4 (by decide),off 5 (by decide),off 6 (by decide)]; exact empty.spare
  obtain ⟨u,a,f,x⟩ := step r _ i .reserve _ cur save (by omega) (by omega) init
  obtain ⟨n,c,g,y⟩ := step r u i .dispatch _ ((f _ (by omega)).trans cur)
    ((f _ (by omega)).trans save) (by omega) (by omega) x
  refine ⟨n,⟨valid,u,a,x,c⟩,⟨(g _ (by omega)).trans ((f _ (by omega)).trans save),valid,y⟩,
    Same.trans ?_ (f.peer.trans g.peer),?_⟩
  · exact ⟨outside _ (by omega) (by omega) (by omega),
      fun k _ => outside _ (by omega) (by omega) (by omega)⟩
  · simp only [Bool.not_not] at d
    rw [g _ (by omega),f _ (by omega),outside _ (by omega) (by omega) (by omega)]

/-- The service retires epoch zero, not the slot. Even a different charge
or operation cannot revive this epoch. -/
theorem stale {m i fuel} (h : Held m i fuel true) (r : Mem) (q : Nat) (op : Op) :
    ∃ u c, Eval (gen (transition (idOf i) false op)) (args r (arena m) 0 q) u c ∧
      u.regs 16 = 0 ∧ u.mem = arena m := by
  obtain ⟨u,c,e,_⟩ := transition_spec (idOf i) false op (args r (arena m) 0 q)
  refine ⟨u,c,e,reject e (.inr (.inl ?_))⟩
  change 0 ≠ m (addr i + 2)
  rw [h.2.2.epoch]; decide

def Reset (r m : Mem) (start count : Nat) (n : Mem) :=
  ∃ u, Eval (gen KScrub.scrub) (args r m start count) u (KScrub.scrubCost count) ∧
    n = u.mem ∧ ∀ j, n j = if start ≤ j ∧ j < start + count then 0 else m j

private theorem reset (r m : Mem) (start count : Nat) : ∃ n, Reset r m start count n := by
  obtain ⟨u,e,h,_⟩ := KScrub.scrub_spec (args r m start count)
  exact ⟨u.mem,u,e,rfl,h⟩

def Retire (r m : Mem) (i : Bool) (n : Mem) :=
  ∃ w, Reset r m (data i) 1024 w ∧ Call r i .finish (select w i) n 1 ∧
    Row n i 257 0 1 0 ∧ Call r i .reserve n n 0

theorem retire (r : Mem) {m i fuel} (live : Held m i fuel false) :
    ∃ n, Retire r m i n ∧ Held n i fuel true ∧ Same (!i) m n ∧
      ∀ j, data i ≤ j → j < data i + 1024 → n j = 0 := by
  obtain ⟨w,z⟩ := reset r m (data i) 1024
  have ⟨_,_,_,clear⟩ := z
  have b := bounds i
  have d := bounds (!i)
  have off (j : Nat) (h : j < data i ∨ base + Kernel.CUR < j) : select w i j = m j := by
    simp [select,upd,show j ≠ base + Kernel.CUR by omega,clear,
      show ¬ (data i ≤ j ∧ j < data i + 1024) by omega]
  have own : Same i m (select w i) := ⟨off _ (by omega),fun _ _ => off _ (by omega)⟩
  obtain ⟨save,bound,row⟩ := live.move own
  have cur : select w i (base + Kernel.CUR) = Kernel.rec (idOf i).val := by simp [select,upd]
  obtain ⟨n,e,f,h⟩ := step r _ i .finish _ cur save (by omega) (by omega) row
  have done : Held n i fuel true := ⟨(f _ (by omega)).trans save,bound,h⟩
  obtain ⟨u,c,ev,bit,mem⟩ := stale done r (n (saved i)) .reserve
  refine ⟨n,⟨w,z,e,h,u,c,ev,bit,mem.symm,fun _ _ => rfl⟩,done,
    Same.trans ⟨off _ (by omega),fun _ _ => off _ (by omega)⟩ f.peer,?_⟩
  intro j lo hi
  rw [f _ (by omega)]
  simp [select,upd,show j ≠ base + Kernel.CUR by omega,clear,lo,hi]

def Start (r m n : Mem) := ∃ w u, Reset r m 0xc0040 14 w ∧
    Launch r w false u ∧ Held u false (m (data false + 2)) false ∧ Launch r u true n

theorem start (r m : Mem) (valid : ∀ i, m (data i + 2) ≤ 256) :
    ∃ n, Start r m n ∧ ∀ i, Held n i (m (data i + 2)) false := by
  obtain ⟨w,z⟩ := reset r m 0xc0040 14
  have ⟨_,_,_,clear⟩ := z
  have empty (i : Bool) : Row w i 0 0 0 0 := by
    have range : 0xc0040 ≤ addr i ∧ addr i + 6 < 0xc0040 + 14 := by cases i <;> decide
    have zero (k : Nat) (h : k ≤ 6) : w (addr i + k) = 0 := by
      rw [clear,ite_eq_left (by omega)]
    exact ⟨zero 0 (by decide),zero 1 (by decide),zero 2 (by decide),zero 3 (by decide),
      zero 4 (by decide),zero 5 (by decide),zero 6 (by decide)⟩
  have fuel (i : Bool) : w (data i + 2) = m (data i + 2) := by
    rw [clear]; split; · rename_i h; exact False.elim ((show ¬ (786496 ≤ data i + 2) by cases i <;> decide) h.1)
    rfl
  obtain ⟨u,a,ha,f,l⟩ := launch r w false (empty false) (by rw [fuel]; exact valid _)
  change Same true w u at f
  change u (data true + 2) = w (data true + 2) at l
  have eb : Row u true 0 0 0 0 := by
    have h := empty true
    refine ⟨(f.2 0 (by decide)).trans h.capacity,(f.2 1 (by decide)).trans h.phase,
      (f.2 2 (by decide)).trans h.epoch,(f.2 3 (by decide)).trans h.charge,?_⟩
    rw [f.2 4 (by decide),f.2 5 (by decide),f.2 6 (by decide)]; exact h.spare
  obtain ⟨n,b,hb,g,_⟩ := launch r u true eb (by rw [l,fuel]; exact valid _)
  rw [fuel] at ha
  rw [l,fuel] at hb
  exact ⟨n,⟨w,u,z,a,ha,b⟩,fun | false => ha.move g | true => hb⟩

private theorem Call.low {r i op m n bit} (h : Call r i op m n bit) : ∀ j < base, n j = m j := by
  obtain ⟨_,_,_,_,_,f⟩ := h
  exact f

/-- This is not an atomic two-job preflight: B is checked after A dispatch. -/
theorem start_iff (r m : Mem) : (∃ n, Start r m n) ↔ ∀ i, m (data i + 2) ≤ 256 := by
  constructor
  · rintro ⟨_,w,u,⟨_,_,_,clear⟩,⟨a,v,x,_,y⟩,_,b,_⟩ i
    cases i
    · rw [clear,ite_eq_right (by decide)] at a; exact a
    · rw [y.low _ (by decide),x.low _ (by decide)] at b
      have eq : setup w false (data true + 2) = w (data true + 2) := by
        simp [setup,select,upd,data,addr,base,saved,Kernel.CUR,idOf,row,Kernel.rec,Kernel.TT]
      rw [eq,clear,ite_eq_right (by decide)] at b; exact b
  · intro h
    obtain ⟨n,x,_⟩ := start r m h
    exact ⟨n,x⟩

def offset (i : Bool) (op : Op) := match i,op with
  | false,.reserve => 0x18310 | true,.reserve => 0x18930
  | false,.dispatch => 0x1690 | true,.dispatch => 0x19a0
  | false,.finish => 0x18000 | true,.finish => 0x18620

def Linked (b : ByteArray) (off : Nat) (src : Except String ByteArray) :=
  ∃ bytes, src = .ok bytes ∧ bytes.size ≠ 0 ∧ b.extract off (off + bytes.size) = bytes

theorem linked {b : ByteArray} (gate : PairedImage.accept b = true) :
    Linked b 0x1cb0 (Backend.X64.encodeAll Backend.X64.Scrub.reset) ∧
    ∀ i op, Linked b (offset i op) (admissionBytes (idOf i) false op) := by
  constructor
  · apply PairedImage.linked gate; unfold PairedImage.blocks
    exact .tail _ (.tail _ (.head _))
  intro i op
  apply PairedImage.linked gate
  cases i <;> cases op <;> unfold PairedImage.blocks <;>
    repeat first | exact .head _ | apply List.Mem.tail

/-- The only loaded input needed by the accounting proof is word two of
 each data page. The remaining physical memory may be dirty. -/
def gas (b : ByteArray) (i : Bool) := BootPair.initialWord b (data i + 2)

/-- A keep dispatch cannot change either quota or saved reservation. On the
retirement branch the same dispatcher clears the token *after* end_service. -/
def Schedule (r m : Mem) (i keep : Bool) (n : Mem) :=
  let s := BootExecution.setup ⟨r,m⟩ i keep
  ∃ u c, Steps (compile (gen BootDispatch.dispatch)) 0 s
    (compile (gen BootDispatch.dispatch)).length u c ∧ n = u.mem ∧
    n (BootPair.slot i) = BootPair.resume i keep ∧
    n (BootPair.slot (!i)) = m (BootPair.slot (!i)) ∧
    n BootPair.result = BootDispatch.pick (BootPair.resume i keep) (m (BootPair.slot (!i)))

theorem schedule (r m : Mem) (i keep : Bool) :
    ∃ n, Schedule r m i keep n ∧ ∀ j, Same j m n := by
  let s := BootExecution.setup ⟨r,m⟩ i keep
  obtain ⟨u,c,run,h⟩ := BootDispatch.dispatch_isa s (BootPair.distinct i)
  have post := BootPair.post (BootExecution.setup_abi ⟨r,m⟩ i keep) h
  refine ⟨u.mem,⟨u,c,run,rfl,post.1,post.2.1,post.2.2.1⟩,?_⟩
  intro j
  have sep : saved j ≠ BootPair.slot i ∧ saved j ≠ BootPair.result ∧
      BootPair.slot i < addr j ∧ BootPair.result < addr j := by cases i <;> cases j <;> decide
  have f := post.2.2.2.1
  exact ⟨f _ sep.1 sep.2.1,fun k _ => f _ (by omega) (by omega)⟩

def EndService (r m : Mem) (i : Bool) (n : Mem) :=
  ∃ w, Retire r m i w ∧ Schedule r w i false n

theorem endService (r : Mem) {m i fuel} (live : Held m i fuel false) :
    ∃ n, EndService r m i n ∧ Held n i fuel true ∧ Same (!i) m n := by
  obtain ⟨w,a,h,f,_⟩ := retire r live
  obtain ⟨n,b,g⟩ := schedule r w i false
  exact ⟨n,⟨w,a,b⟩,h.move (g i),f.trans (g (!i))⟩

def Lifecycle (r m : Mem) (fuel : Bool → Nat) (first : Bool) :=
  ∃ n u v, Start r m n ∧ (∀ i, Held n i (fuel i) false) ∧
    EndService r n first u ∧ Held u first (fuel first) true ∧ Held u (!first) (fuel (!first)) false ∧
    EndService r u (!first) v ∧ ∀ i, Held v i (fuel i) true

theorem paired {b : ByteArray} (gate : PairedImage.accept b = true) (r m : Mem)
    (load : ∀ i, m (data i + 2) = gas b i) (first : Bool) :
    (∀ i op, Linked b (offset i op) (admissionBytes (idOf i) false op)) ∧
    (Lifecycle r m (gas b) first ↔ ∀ i, gas b i ≤ 256) := by
  refine ⟨(linked gate).2,?_,?_⟩
  · rintro ⟨n,_,_,s,_⟩ i
    rw [← load]; exact (start_iff r m).mp ⟨n,s⟩ i
  intro valid
  obtain ⟨n,s,h⟩ := start r m (fun i => (load i).symm ▸ valid i)
  simp only [load] at h
  obtain ⟨u,a,ha,f⟩ := endService r (h first)
  have peer := (h (!first)).move f
  obtain ⟨v,c,hc,g⟩ := endService r peer
  rw [Bool.not_not] at g
  refine ⟨n,u,v,s,h,a,ha,peer,c,?_⟩
  intro i
  by_cases eq : i = first
  · subst i; exact ha.move g
  · have ne : i = !first := by cases i <;> cases first <;> first | rfl | contradiction
    subst i; exact hc

def job (i : Bool) : KBootPages.Tenant := if i then .b else .a

theorem gas_word (b : ByteArray) (i : Bool) :
    gas b i = KBootPages.entry b (KBootPages.root (job i) + 4) 2 := by cases i <;> rfl

/-- Only the service ingress profile equates the charged gas with code length. -/
theorem ingress {b : ByteArray} {q : Bool → KService.Request}
    (h : ∀ i, Backend.X64.PairedService.Input b (job i) (q i)) (r m : Mem)
    (load : ∀ i, m (data i + 2) = gas b i) (first : Bool) :
    Lifecycle r m (fun i => (q i).code.length) first := by
  have eq : gas b = fun i => (q i).code.length := by
    funext i; rw [gas_word]; exact (h i).gas
  rw [← eq]
  apply (paired (h false).image r m load first).2.mpr
  rw [eq]; exact fun i => (h i).len

end FormLang.Sys.KBootQuota
