import FormLang.Machine.UserWriteAtomic

namespace FormLang.Machine.VirtualDelivery
open Proc Session EndToEnd SourceClock UserWalk UserWindow PagedUser

structure Result where
  log : Bytes
  denied : Option (Nat × Word)

def deliver (c : Word) (m : RAM) : Bytes → Result
  | [] => ⟨[], none⟩
  | (a,x)::xs => match walk m c a with
    | none => ⟨[], some (0,a)⟩
    | some p =>
      let t := deliver c (store (alias p,x) m) xs
      ⟨(p,x)::t.log, t.denied.map fun (i,v) => (i+1,v)⟩

def Exact (c : Word) (m : RAM) (v : Bytes) (r : Result) : Prop :=
  match r.denied with
  | none => route c m v = some r.log
  | some (i,a) => route c m v = none ∧ ∃ pre x post,
      v = pre ++ (a,x)::post ∧ i = pre.length ∧ route c m pre = some r.log ∧
      walk (update (high r.log) m) c a = none

theorem exact_delivery (c : Word) (m : RAM) (v : Bytes) : Exact c m v (deliver c m v) := by
  induction v generalizing m with
  | nil => exact show route c m [] = some [] from rfl
  | cons w xs ih =>
    obtain ⟨a,x⟩ := w
    rw [deliver]
    cases hit : walk m c a with
    | none => exact ⟨by simp [route,hit],[],x,xs,rfl,rfl,rfl,hit⟩
    | some p =>
      specialize ih (store (alias p,x) m)
      dsimp only
      generalize deliver c (store (alias p,x) m) xs = t at ih ⊢
      obtain ⟨l, _ | ⟨i,b⟩⟩ := t
      · simp only [Exact,Option.map_none] at ih ⊢
        simp [route,hit,ih]
      · obtain ⟨bad,pre,y,post,rfl,rfl,ok,miss⟩ := ih
        exact ⟨by simp [route,hit,bad],(a,x)::pre,y,post,rfl,rfl,
          by simp [route,hit,ok],miss⟩

structure Packet where
  virtual : Bytes
  arrival : UserEntry.Arrival
  fp : RawControl.FP
  fault : Word
  error : Int := 0
  ip : Int := 0
  flags : Int := 0
  sp : Int := 0

/-- Chosen miss policy, not an assertion about hardware exception delivery.
    The caller supplies the frame and the register state via arrival. -/
def request (p : Packet) (m : RAM) (b : Ports.Bank) : Request :=
  let t := deliver b.cr3 m p.virtual
  match t.denied with
  | none => ⟨high t.log,p.arrival,p.fp,p.fault⟩
  | some (_,a) => ⟨high t.log,.vector 14 p.error p.ip p.flags p.sp (regs p.arrival),p.fp,a⟩

theorem routed (m : RAM) (b : Ports.Bank) (p : Packet) :
    ∃ v ps, route b.cr3 m v = some ps ∧ (request p m b).writes = high ps := by
  have h := exact_delivery b.cr3 m p.virtual
  unfold request
  generalize deliver b.cr3 m p.virtual = t at h ⊢
  obtain ⟨l, _ | ⟨i,a⟩⟩ := t
  · exact ⟨p.virtual,l,h,rfl⟩
  · obtain ⟨_,pre,_,_,_,_,ok,_⟩ := h
    exact ⟨pre,l,ok,rfl⟩

theorem preimage (m : RAM) (b : Ports.Bank) (r : Request)
    (h : ∃ v ps, route b.cr3 m v = some ps ∧ r.writes = high ps) :
    ∃ p, request p m b = r := by
  obtain ⟨v,l,ok,eq⟩ := h
  refine ⟨{ virtual := v, arrival := r.arrival, fp := r.fp, fault := r.fault }, ?_⟩
  have d := exact_delivery b.cr3 m v
  dsimp only [request]
  generalize deliver b.cr3 m v = t at d ⊢
  obtain ⟨ps, _ | ⟨i,a⟩⟩ := t
  · have e : l = ps := Option.some.inj (ok.symm.trans d)
    rw [← e, ← eq]
  · obtain ⟨bad,_⟩ := d
    simp [ok] at bad

abbrev Responses := Nat → TrapReturn.User → RAM → Ports.Bank → Option Packet

def world (w : World) (e : Responses) : World :=
  { w with input := fun n =>
      { w.input n with user := fun u m b => (e n u m b).map (fun p => request p m b) } }

theorem users (f : File) (k : Kernel.Image) (w : World) (e : Responses) (j : Nat) :
    PagedUser.Users (spec f k (sampled f k (world w e)) j)
      ((sampled f k (world w e)).input j) := by
  intro u m _ r h
  simp only [sampled,world,Option.map_eq_some_iff] at h
  obtain ⟨p,_,rfl⟩ := h
  exact routed _ _ p

end FormLang.Machine.VirtualDelivery
