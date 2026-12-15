import FormLang.Architecture.ServiceResidentAt

/-! Resident domain transfers after startup, not scheduler probes or cycles.
Count pairs: the initial entry and final retirement balance, and each
interrupt in Invocation.run's Path adds one return and one reentry. -/
namespace FormLang.Architecture.ServiceResident.SwitchCount
open Backend.X64 Sys.KResident ServiceResidentWitnessElf
open Controller (Inputs Delivery Sweep Loop)
open ServiceResidentCalls (work)
open ServicePilotRecurring (counter)

variable {ram : BootByteWalk.Bytes} {f : Inputs} {nonce p q : Nat}
  {es ds : List Entry} {x y : XSt} {input output : Bytes} {h : Header}
  {bs : List Batch} {u : State} {rs : List Sys.KReady.Progress.Round} {k : Nat}

/-- Keep the actual staging and reset endpoints. The device index is the
prior serial number, but its plan argument is the guest instruction count. -/
def Row (ram : BootByteWalk.Bytes) (f : Inputs) (nonce : Nat) (e : Entry) (pairs : Nat) : Prop :=
  ∃ n s t fs x y k, Delivery ram f nonce n s t fs x e y k ∧
    match work e with
    | none => pairs = 0 ∧ y = Admission.issue x e.frame.owner ∧ k = 0
    | some job => ∃ c a v out m w,
      ServiceResidentStage.Handoff job (Admission.issue x e.frame.owner) c ∧
      Preemption.Invocation ram job c (f n) a v out m ∧
      ServiceResidentReset.Complete job (Admission.issue x e.frame.owner) c out w ∧
      y = ServicePilotRestoreRaw.raw w c.m.mem ∧ e.response = Guest.Low.Wrapper.response w ∧
      k = ServiceResidentStage.cost job.code.length + (m+3) + 4126 ∧
      pairs = 1 + ((f n).plan m).count

inductive Trace (ram : BootByteWalk.Bytes) (f : Inputs) (nonce : Nat) : List Entry → Nat → Prop
  | nil : Trace ram f nonce [] 0
  | cons {e es p q} : Row ram f nonce e p → Trace ram f nonce es q →
      Trace ram f nonce (e::es) (p+q)

theorem Trace.append (a : Trace ram f nonce es p) (b : Trace ram f nonce ds q) :
    Trace ram f nonce (es ++ ds) (p+q) := by
  induction a with
  | nil => simpa using b
  | cons r _ ih => rw [List.cons_append,Nat.add_assoc]; exact .cons r ih

theorem Trace.split (a : Trace ram f nonce (es ++ ds) p) :
    ∃ i j, p = i+j ∧ Trace ram f nonce es i ∧ Trace ram f nonce ds j := by
  induction es generalizing p with
  | nil => exact ⟨0,p,(Nat.zero_add _).symm,.nil,a⟩
  | cons e es ih =>
    cases a with
    | cons r tail =>
      obtain ⟨i,j,rfl,l,t⟩ := ih tail
      exact ⟨_,j,(Nat.add_assoc _ _ _).symm,.cons r l,t⟩

theorem sweep {last cs ops a} (run : Sweep ram f nonce last x cs es y ops a k) :
    ∃ p, Trace ram f nonce es p := by
  induction run with
  | stop => exact ⟨_,.nil⟩
  | @step _ _ _ _ _ _ _ e _ n _ _ _ _ _ _ _ _ _ d _ ih =>
    obtain ⟨_,tail⟩ := ih
    cases hw : work e with
    | none =>
      obtain ⟨eq,cost,_⟩ := d.skipped hw
      exact ⟨_,.cons (p := 0) ⟨_,_,_,_,_,_,_,d,by rw [hw]; exact ⟨rfl,eq,cost⟩⟩ tail⟩
    | some job =>
      obtain ⟨_,_,_,c,a,v,out,m,w,hand,inv,reset,eq,res,cost⟩ := d.paid hw
      refine ⟨_,.cons (p := 1 + ((f n).plan m).count) ⟨_,_,_,_,_,_,_,d,?_⟩ tail⟩
      rw [hw]
      exact ⟨c,a,v,out,m,w,hand,inv,reset,eq,res,cost,rfl⟩

theorem loop {s ops a} (run : Loop ram f h s x bs rs es y ops a k) :
    ∃ p, Trace ram f h.nonce es p := by
  induction run with
  | stop => exact ⟨_,.nil⟩
  | turn t _ ih =>
    obtain ⟨_,front⟩ := sweep t.path.steps
    obtain ⟨_,rest⟩ := ih
    exact ⟨_,front.append rest⟩

/-- Applies also to either side of a prefix split. -/
theorem Trace.bounds (tr : Trace ram f nonce es p) {lo hi : Nat}
    (plans : ∀ n m, lo ≤ 2*(1 + ((f n).plan m).count) ∧ 2*(1 + ((f n).plan m).count) ≤ hi) :
    lo*(es.filterMap work).length ≤ 2*p ∧ 2*p ≤ hi*(es.filterMap work).length := by
  induction tr with
  | nil => simp
  | @cons e es i j row _ ih =>
    obtain ⟨n,_,_,_,_,_,_,_,path⟩ := row
    cases hw : work e with
    | none =>
      rw [hw] at path
      simpa [hw,path.1] using ih
    | some job =>
      rw [hw] at path
      obtain ⟨_,_,_,_,m,_,_,_,_,_,_,_,rfl⟩ := path
      have := plans n m
      simp only [List.filterMap_cons,hw,List.length_cons,Nat.mul_add,Nat.mul_one]
      omega

theorem crossings (run : Execution ram x f input output h bs es u rs y k) :
    ∃ p, Trace ram f h.nonce es p ∧ 2*counter y ≤ 2*p ∧ 2*p ≤ 6*counter y := by
  obtain ⟨p,tr⟩ := loop run.run.steps
  rw [run.invoked]
  exact ⟨p,tr,tr.bounds (fun n m => by have := ((f n).plan m).bound; omega)⟩

/-- Preserve the supplied scratch and guest frame at every serial. -/
def planned (f : Inputs) (r : ServicePilotTickRound.Plan) : Inputs :=
  fun n => { f n with plan := r }

def Attains (ram : BootByteWalk.Bytes) (initial : XSt) (boot : ServicePilotProbeBoot.Plan)
    (f : Inputs) (input output : Bytes) (h : Header) (bs : List Batch) (es : List Entry)
    (u : State) (rate : Nat) : Prop :=
  ∃ x rs y k p, Startup.Run ram initial boot x ∧ Execution ram x f input output h bs es u rs y k ∧
    Trace ram f h.nonce es p ∧ 2*p = rate*counter y

theorem sharp (wire : Session input output h bs es u) (ram : BootByteWalk.Bytes)
    (initial : XSt) (boot : ServicePilotProbeBoot.Plan) (f : Inputs) (a b : ServicePilotTickSwitch.Tick) :
    Attains ram initial boot (planned f fun _ => .quiet) input output h bs es u 2 ∧
    Attains ram initial boot (planned f fun _ => .twice a b 0 0 (Nat.zero_le _)) input output h bs es u 6 := by
  have fixed (r : ServicePilotTickRound.Plan) (rate : Nat) (eq : ∀ m, 2*(1+(r m).count) = rate) :
      Attains ram initial boot (planned f r) input output h bs es u rate := by
    obtain ⟨x,rs,y,k,start,run⟩ := execute wire ram initial boot (planned f r)
    obtain ⟨p,tr⟩ := loop run.run.steps
    have bounds := tr.bounds (lo := rate) (hi := rate) (fun _ m => ⟨Nat.le_of_eq (eq m).symm,Nat.le_of_eq (eq m)⟩)
    exact ⟨x,rs,y,k,p,start,run,tr,by rw [run.invoked]; exact Nat.le_antisymm bounds.2 bounds.1⟩
  exact ⟨fixed _ _ (fun _ => rfl),fixed _ _ (fun _ => rfl)⟩

#print axioms Trace.split
#print axioms crossings
#print axioms sharp
end FormLang.Architecture.ServiceResident.SwitchCount
