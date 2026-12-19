import FormLang.Machine.PrefixFlag
import FormLang.Machine.PrefixWindow
import FormLang.Machine.PcWindow

namespace FormLang.Machine.PrefixSites
open Proc PrefixFlag PcWindow

def pc (k : Kernel.Image) := Primitives.Op.pc (.memory .kPrefix) k.raw

structure Span where
  name : String
  limit : Nat
  pos : Nat
  count : Nat
  slot : Nat
  bits : Nat
  log : Word

def walk : Span := ⟨"spWalk",6,5,15,7,8,3⟩
def discard : Span := ⟨"vmDiscard",12,3,13,4,5,12⟩
def Span.sub (r : Span) : Stmt := .binary r.count .sub (.slot r.limit) (.slot r.pos)
def Span.shr (r : Span) := shift r.count r.log
def Span.call (r : Span) (k : Kernel.Image) := invoke (pc k) r.slot r.count r.bits

def atCall (k : Kernel.Image) (s : Site) : Bool := match s.stmt with
  | .call q _ => q == pc k
  | _ => false

private def matchesCall (k : Kernel.Image) (c : Site) (r : Span) : Bool :=
  c.owner == r.name && c.stmt == r.call k && NoTarget k.sites c.pc &&
    k.sites.any fun b => b.fall == c.pc && b.owner == r.name && b.stmt == r.shr &&
      NoTarget k.sites b.pc && k.sites.any fun a =>
        a.fall == b.pc && a.owner == r.name && a.stmt == r.sub

private def guarded (k : Kernel.Image) (c : Site) := match c.stmt with
  | .call _ [_,y,_] => NoTarget k.sites c.pc && k.sites.any fun b =>
      b.fall == c.pc && match b.stmt with
        | .branch .eq x (.lit 0) _ => x == y
        | _ => false
  | _ => false

/-- The only accepted predecessors are a checked shift into the count
slot or a comparison which branches away on zero. No transfer into the
call is allowed, and a CALL cannot be either recognized predecessor. -/
def accept (k : Kernel.Image) :=
  k.sites.all fun c => !atCall k c || [walk,discard].any (matchesCall k c) || guarded k c

variable {i : Inputs} {f : File} {k : Kernel.Image} {a b c : Site}

structure Pattern (k : Kernel.Image) (a b c : Site) (r : Span) : Prop where
  first : a ∈ k.sites
  middle : b ∈ k.sites
  same : a.owner = r.name ∧ b.owner = r.name ∧ c.owner = r.name
  initial : a.stmt = r.sub
  link : a.fall = b.pc
  shifted : b.stmt = r.shr
  next : b.fall = c.pc
  call : c.stmt = r.call k
  closed : NoTarget k.sites b.pc = true ∧ NoTarget k.sites c.pc = true

private theorem pattern (h : [walk,discard].any (matchesCall k c) = true) :
    ∃ a b r, (r = walk ∨ r = discard) ∧ Pattern k a b c r := by
  simp only [List.any_eq_true, List.mem_cons, List.not_mem_nil,
    or_false, matchesCall, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨r,t,⟨⟨o,e⟩,nc⟩,b,mb,⟨⟨⟨bc,ob⟩,eb⟩,nb⟩,a,ma,⟨ab,oa⟩,ea⟩ := h
  exact ⟨a,b,r,t,ma,mb,⟨oa,ob,o⟩,ea,ab,eb,bc,e,nb,nc⟩

def Origin (y : Val) (s : Stmt) : Prop :=
  (∃ n d, y = .slot n ∧ s = shift n d ∧ (d.toUInt8.toUInt64 &&& 63) ≠ 0) ∨
  ∃ q, s = .branch .eq y (.lit 0) q

theorem origin (ok : accept k = true) (m : c ∈ k.sites) (p : atCall k c = true) :
    ∃ x y z, c.stmt = .call (pc k) [x,y,z] ∧ NoTarget k.sites c.pc = true ∧
      ∃ s ∈ k.sites, s.fall = c.pc ∧ Origin y s.stmt := by
  have h := List.all_eq_true.mp ok c m
  simp only [p,Bool.not_true,Bool.false_or,Bool.or_eq_true] at h
  rcases h with h | h
  · obtain ⟨a,t,v,choice,w⟩ := pattern h
    exact ⟨_,_,_,w.call,w.closed.2,t,w.middle,w.next,.inl ⟨_,_,rfl,w.shifted,
      by rcases choice with rfl | rfl <;> decide⟩⟩
  unfold guarded at h
  split at h <;> try contradiction
  rename_i q x y z eq
  simp [atCall,eq] at p
  subst q
  obtain ⟨g,hh⟩ := Bool.and_eq_true _ _ |>.mp h
  obtain ⟨t,mt,hh⟩ := List.any_eq_true.mp hh
  obtain ⟨pe,b⟩ := Bool.and_eq_true _ _ |>.mp hh
  refine ⟨_,_,_,eq,g,t,mt,beq_iff_eq.mp pe,.inr ?_⟩
  split at b <;> try contradiction
  rw [← beq_iff_eq.mp b]; exact ⟨_,by assumption⟩

structure Live (k : Kernel.Image) (p : Nat × CPU) : Prop where
  armed : ∀ c ∈ k.sites, ∀ x y z : Val, c.pc = p.1 → c.stmt = .call (pc k) [x,y,z] →
    y.get p.2.f = 0 → p.2.zf = true
  zero : p.1 = pc k → Zero p.2

theorem arm (h : Kernel.Certified i f k) (ok : accept k = true)
    {s : Site} (m : s ∈ k.sites) {x y} (st : Observable.Step s x y)
    (d : ∀ v, s.stmt ≠ .leave v) {p u : Nat × CPU} (e : p.1 = s.pc)
    (run : Proc.run (text f) s.cost p.1 p.2 = some u) (endpc : u.1 = y.pc) :
    ∀ c ∈ k.sites, ∀ a b r : Val, c.pc = u.1 → c.stmt = .call (pc k) [a,b,r] →
      b.get u.2.f = 0 → u.2.zf = true := by
  intro z mz ai bi ci pz ez emp
  obtain ⟨_,_,_,call,n,t,mt,nx,what⟩ := origin ok mz (by simp [atCall,ez])
  rw [ez] at call
  cases call
  have pe := pz.trans endpc
  have eq := PcWindow.unique h m mt st d (by rw [← pe]; exact n) (nx.trans pe)
  subst s
  have ver := valid_of_chain h.translated mt
  rcases what with ⟨i,w,rfl,sh,pos⟩ | ⟨q,br⟩
  · rw [sh] at ver
    have r' : Proc.run (text f) (lower (shift i w)).cost t.pc p.2 = some (t.fall,u.2) := by
      rw [← sh,← e,nx,pz]; exact run
    have y' := shifted ver pos r'
    rw [y'.1] at emp
    rw [y'.2,emp]; rfl
  · have r' : Proc.run (text f) (lower t.stmt).cost t.pc p.2 = some (z.pc,u.2) := by
      rw [← e,pz]; exact run
    rw [check_sound ver,br] at r'
    simp only [lower, Block.run, sweep, ↓operand_exec, Option.bind_some, Option.map_some,
      Ctrl.exec, Ins.exec, CPU.flags, CPU.set, CPU.test, beq_iff_eq, show (Val.lit 0).get _ = 0 from rfl,
      eq_self, ite_true, reduceCtorEq, ite_false, Option.some.injEq, Prod.mk.injEq] at r'
    have ef := congrArg CPU.f r'.2
    change p.2.f = u.2.f at ef
    rw [← ef] at emp
    have hit := r'.1
    simp only [emp,eq_self,ite_true] at hit
    have bad := List.all_eq_true.mp n t mt
    simp [br,hit] at bad

theorem present (k : Kernel.Image) : (Primitives.Op.memory .kPrefix).present k.raw := by
  suffices ∀ r : Raw, (Primitives.Op.memory .kPrefix).present r from this _
  rintro ⟨_|_⟩ <;> unfold Primitives.Op.present <;> decide

private theorem site_ne (h : Kernel.Certified i f k) {s : Site} (m : s ∈ k.sites) :
    s.pc ≠ pc k := Nat.ne_of_gt (h.no_overlap m _ (present k))

theorem fresh (h : Kernel.Certified i f k) {s : Site} (m : s ∈ k.sites)
    {n l : Nat} (e : s.stmt = .enter n l) {p : Nat × CPU} (q : p.1 = s.pc) : Live k p := by
  refine ⟨?_,fun r => False.elim (site_ne h m (q.symm.trans r))⟩
  intro t mt _ _ _ eq call
  have := h.same m mt (eq.trans q)
  subst t; rw [e] at call; contradiction

theorem resumed (h : Kernel.Certified i f k) (ok : accept k = true) {s : Site}
    (m : s ∈ k.sites) {q vs} (call : s.stmt = .call q vs) {p : Nat × CPU}
    (e : p.1 = s.fall) : Live k p := by
  constructor
  · intro t mt a b c qt eq
    obtain ⟨_,_,_,_,_,v,mv,nx,orig⟩ := origin ok mt (by simp [atCall,eq])
    have : v = s := prev h mv m (nx.trans (qt.trans e))
    subst v
    rcases orig with ⟨_,_,_,br,_⟩ | ⟨_,br⟩ <;> rw [call] at br <;> contradiction
  · intro z
    have lo := h.no_overlap m _ (present k)
    have step := (h.bounds m).2.1
    exact False.elim (Nat.ne_of_lt (Nat.lt_trans lo step) (z.symm.trans e))

theorem advance (h : Kernel.Certified i f k) (ok : accept k = true)
    {s : Site} (m : s ∈ k.sites) {x y} (st : Observable.Step s x y)
    (d : ∀ v, s.stmt ≠ .leave v) {p u : Nat × CPU} (e : p.1 = s.pc)
    (run : Proc.run (text f) s.cost p.1 p.2 = some u) (endpc : u.1 = y.pc)
    (live : Live k p) : Live k u := by
  refine ⟨arm h ok m st d e run endpc,?_⟩
  intro g
  have ev := st.2.2
  have post := Edges.closed h.edges m ev
  have hit : atCall k s = true := by
    have bad (u : Edges.Within k.sites s.owner y.pc false) : False := by
      obtain ⟨t,mt,_,eq,_⟩ := u
      exact site_ne h mt (eq.trans (endpc.symm.trans g))
    cases a : s.stmt <;> simp only [Edges.Post,a] at post
    case leave => exact False.elim (d _ a)
    case call q vs => simp [atCall,a,← post.1,← endpc,g]
    all_goals exact False.elim (bad post)
  obtain ⟨a,b,r,eq,_⟩ := origin ok m hit
  have ver := valid_of_chain h.translated m
  rw [eq] at ver
  have v : Proc.run (text f) (lower (.call (pc k) [a,b,r])).cost s.pc p.2 = some (pc k,u.2) := by
    rw [← eq,← e,← g]; exact run
  obtain ⟨si,zf⟩ := moved ver v
  intro empty
  rw [zf]
  apply live.armed s m a b r e.symm eq
  rw [← si]; exact UInt64.toNat_inj.mp empty

theorem port {p : Nat × CPU} {x : Out} {o : Primitives.Op}
    (live : Live k p) (pc' : p.1 = o.pc k.raw) (a : Agrees p x)
    (v : Ports.Visible o x) (bank : Ports.Bank) (env : Ports.Input) :
    Ports.eval bank env p.2 o = Ports.eval bank env (Ports.canonical x) o := by
  apply Ports.coupled bank env (Ports.inputs a v)
  rintro rfl e
  exact live.zero pc' e

/-- The declared positive-count alternative follows from the arithmetic
loop invariant at the point of subtraction. All intermediate slot reads
and stores here are physical, not distinct symbolic variables. -/
theorem positive {r : Span} (w : Pattern k a b c r) (choice : r = walk ∨ r = discard)
    {x y z t : Out} (sa : Observable.Step a x y) (sb : Observable.Step b y z)
    (sc : Observable.Step c z t)
    (range : PrefixWindow.Window ((Val.slot r.limit).get x.frame)
      ((Val.slot r.pos).get x.frame) r.log) : 0 < (Observable.regs t .si).toNat := by
  have log : r.log = 3 ∨ r.log = 12 := by rcases choice with rfl | rfl; exact .inl rfl; exact .inr rfl
  have pos := PrefixWindow.positive range log
  have u := sa.2.2
  have v := sb.2.2
  have z' := sc.2.2
  simp only [Observable.eval,w.initial,Span.sub,Stmt.eval,Op.apply,Option.map_some,Option.some.injEq] at u
  subst y
  simp only [Observable.eval,w.shifted,Span.shr,shift,Stmt.eval,Op.apply,Frame.read_write_slot,
    Option.map_some,Option.some.injEq,show (Val.lit r.log).get _ = r.log from rfl] at v
  subst z
  simp only [Observable.eval,w.call,Span.call,invoke,Stmt.eval,Option.some.injEq] at z'
  subst t
  simp only [Observable.regs,args,List.map_cons,List.map_nil,List.zip_cons_cons,List.zip_nil_right,
    Frame.read_write_slot,List.lookup,beq_self_eq_true]
  exact pos

end FormLang.Machine.PrefixSites
