import FormLang.Architecture.ServicePlatformDmaStep

/-! Arbitrary finite batches at every instruction boundary, including the
initial and final boundaries. Controllers can vary between requests. Each
instruction is atomic only with respect to this sequential interleaving.
There are no extra writes or unchecked reads between boundaries. -/
namespace FormLang.Architecture.ServicePlatformDma
open Backend.X64 BootByteWalk Hardware ServicePlatformStep
open Sys.KBootPages (Tenant)

abbrev Schedule := List (Tenant × Batch)
abbrev Result := Nat × XSt × Bytes × List ServiceDma.Reply

def roots (s : Schedule) := s.map Prod.fst

def requests (last : Batch) : Schedule → Batch
  | [] => last
  | (_,rs) :: s => rs ++ requests last s

/-- Use the actual RAM left by DMA for the next fetch, and the actual RAM
left by the instruction for the next DMA batch. Keep replies in issue order. -/
def run (last : Batch) : Schedule → Nat → XSt → Bytes → Option Result
  | [], pc, x, m => some (pc,x,ServiceDma.run last m)
  | (t,rs) :: s, pc, x, m => do
    let (n,replies) := ServiceDma.run rs m
    let (q,y,a) ← ServicePlatformStepWalk.advance t pc x n
    let (u,z,b,rest) ← run last s q y a
    return (u,z,b,replies ++ rest)

/-- Normal form for a successful cut: only the exterior and DMA replies
come from the device run. This is a specification, not the runner. -/
def combine (d : Bytes × List ServiceDma.Reply) (v : Nat × XSt × Bytes) : Result :=
  (v.1,v.2.1,merge v.2.2 d.1,d.2)

theorem run_append (rs bs : Batch) (n : Bytes) : ServiceDma.run (rs ++ bs) n =
    let d := ServiceDma.run rs n
    let e := ServiceDma.run bs d.1
    (e.1,d.2 ++ e.2) := by
  induction rs generalizing n with
  | nil => rfl
  | cons r rs ih => simp only [List.cons_append,ServiceDma.run,ih]

variable {ram m : Bytes} {pc q k : Nat} {x y z : XSt}

private theorem head (f : Local pc x 0x10011b z (k+1)) (op : step pc x = some (q,y)) :
    Framed x y ∧ Local q y 0x10011b z k := by
  cases f with
  | cons keep h tail =>
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (op.symm.trans h))
    exact ⟨keep h,tail⟩

/-- Coverage of the uninterrupted physical runner, discharged for the
actual CALL-store seed by `ServicePlatformUserWalk.prefix_run`. -/
def Realizes (pc : Nat) (x : XSt) (m : Bytes) : Prop :=
  ∀ ts q y, ServicePlatformStep.Trace pc x q y (List.length ts) → ∃ b,
    ServicePlatformStepWalk.run ts pc x m = some (q,y,b) ∧ ServicePlatformAccess.Valid b

private theorem Realizes.valid (r : Realizes pc x m) : ServicePlatformAccess.Valid m := by
  obtain ⟨b,e,ok⟩ := r [] pc x .refl
  have eq : m = b := (Prod.mk.inj (Prod.mk.inj (Option.some.inj e)).2).2
  exact eq.symm ▸ ok

private theorem Realizes.next (r : Realizes pc x m) (op : step pc x = some (q,y)) (t : Tenant) :
    ∃ b, ServicePlatformStepWalk.advance t pc x m = some (q,y,b) ∧ Realizes q y b := by
  obtain ⟨b,e,_⟩ := r [t] q y (.cons trivial op .refl)
  have adv : ServicePlatformStepWalk.advance t pc x m = some (q,y,b) := by
    cases h : ServicePlatformStepWalk.advance t pc x m with
    | none => simp [ServicePlatformStepWalk.run,h] at e
    | some v =>
      obtain ⟨u,z,n⟩ := v
      simpa [ServicePlatformStepWalk.run,h] using e
  refine ⟨b,adv,?_⟩
  intro ts u z path
  obtain ⟨n,done,ok⟩ := r (t :: ts) u z (.cons trivial op path)
  exact ⟨n,by simpa [ServicePlatformStepWalk.run,adv] using done,ok⟩

/-- Factor the complete option-valued run, not just successful schedules.
The induction retains the accumulated walk marks and the evolving exterior. -/
theorem follow (p : Path ram pc x 0x10011b z k) (f : Local pc x 0x10011b z k)
    (ok : Realizes pc x m) (s : Schedule) (last : Batch) (n : Bytes) :
    run last s pc x (merge m n) =
      (ServicePlatformStepWalk.run (roots s) pc x m).map
        (combine (ServiceDma.run (requests last s) n)) := by
  induction s generalizing pc x k m n with
  | nil => simp only [run,requests,roots,List.map_nil,ServicePlatformStepWalk.run,traffic,
      Option.map_some,combine]
  | cons item s ih =>
    obtain ⟨t,rs⟩ := item
    cases p with
    | refl => simp [run,roots,ServicePlatformStepWalk.run,ServicePlatformStepWalk.stop]
    | @cons pc x q y _ _ k safe op tail =>
      obtain ⟨fr,rest⟩ := head f op
      obtain ⟨u,b,real⟩ := ok.next op t
      have a := one safe fr ok.valid b (ServiceDma.run rs n).1
      have next := ih tail rest real (ServiceDma.run rs n).1
      rw [show roots ((t,rs) :: s) = t :: roots s from rfl]
      simp only [run,traffic,a,Option.bind_eq_bind,Option.bind_some,next,
        ServicePlatformStepWalk.run,b,requests,run_append]
      cases ServicePlatformStepWalk.run (roots s) q y u <;> rfl

#print axioms follow
end FormLang.Architecture.ServicePlatformDma
