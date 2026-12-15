import FormLang.Architecture.ServiceKernelRun
import FormLang.Architecture.ServiceCapstone

/-! The paired image supplies the requests and the generated procedures.
The Form ISA witness is staged in logical memory, not the x86 physical image.
It is separate from the capstone's interrupt and receipt projections. -/
namespace FormLang.Architecture.ServiceKernel
open Sys KAdmission ServiceLane
variable {n : Nat} (cap : n ≤ 65536)

structure State where
  mem : Mem
  response : KService.Response

/-- Native lifecycle contract, independent of intermediate machine states. -/
def lifecycle : Spec State (Job n) where
  init s := Valid s.mem
  safe s := Valid s.mem
  enabled s j := Ready cap j s.mem
  next s j u c := Valid u.mem ∧ c.get .instr ≤ 19*j.q.code.length + 1459 ∧
    u.response = (KInvoke.engine j.q.input j.q.code).elim .invalid KService.Response.result ∧
    (∀ k, k < 256 → u.mem (j.base+k) = 0) ∧
    (let p := slot (index cap j.lane) false
     u.mem p = 0 ∧ u.mem (p+1) = j.q.epoch+1 ∧ u.mem (p+2) = 0) ∧
    ∀ i, i ≠ j.lane → ∀ k, k < 7 → u.mem (row (index cap i)+k) = s.mem (row (index cap i)+k)
  initial _ h := h
  preserve _ _ _ _ _ _ h := h.1

def Execution.state {j : Job n} {m : Mem} (e : Execution cap j m) : State :=
  ⟨e.final.mem,KInvoke.receipt e.result⟩

theorem lifecycle_refines (s : State) (j : Job n) (h : (lifecycle cap).enabled s j) :
    Nonempty (Execution cap j s.mem) ∧ ∀ e : Execution cap j s.mem,
      (lifecycle cap).next s j (e.state cap) e.cost := by
  refine ⟨total h,fun e => ?_⟩
  have r := retire h e
  exact ⟨r.valid,r.bounded,r.output,r.erased,r.released,r.isolated⟩

/-- Logical staging for the first job of any lane. The one-unit reservation
is independent of program length. Other tenants have empty zero-capacity rows. -/
def stage (i : Fin n) (q : KService.Request) : Mem := fun a =>
  if a = Kernel.CUR then Kernel.rec i.val
  else if a = row (index cap i) then 1
  else if 1000000 ≤ a then KInvoke.loadCode q.code (a-1000000) else 0

private theorem small (t : Tenant) : Kernel.CUR < row t ∧ row t + 7 < 1000000 := by
  unfold row Kernel.rec Kernel.TT Kernel.CUR; omega

private theorem empty (i : Fin n) (q : KService.Request) (t : Tenant) (k : Nat)
    (lo : 0 < k) (hi : k < 7) : stage cap i q (row t+k) = 0 := by
  obtain ⟨a,b⟩ := small t
  have ne : row t+k ≠ row (index cap i) := by unfold row; omega
  simp [stage,ne,show row t+k ≠ Kernel.CUR by omega,show ¬ 1000000 ≤ row t+k by omega]

theorem staged (i : Fin n) (q : KService.Request) (owner : q.owner = i.val + 1)
    (epoch : q.epoch = 0) (live : q.cancel = false) (len : q.code.length ≤ 256) :
    Ready cap ⟨i,q,1000000,1⟩ (stage cap i q) := by
  let t := index cap i
  have base : stage cap i q (row t) = 1 := by
    simp [stage,Ne.symm (Nat.ne_of_lt (small t).1),t]
  have cur : stage cap i q Kernel.CUR = Kernel.rec t.val := by simp [stage,t,index]
  refine ⟨valid_empty _ ?_ ?_,owner,live,?_,⟨len,rfl,rfl,rfl,rfl,?_⟩,?_⟩
  · intro v
    obtain ⟨lo,hi⟩ := small v
    simp [stage,show row v ≠ Kernel.CUR by omega,show ¬ 1000000 ≤ row v by omega,maxWord]
    split <;> decide
  · intro v b
    cases b <;> simp [slot,Nat.add_assoc,empty cap i q v 1 (by decide) (by decide),
      empty cap i q v 2 (by decide) (by decide),empty cap i q v 3 (by decide) (by decide),
      empty cap i q v 4 (by decide) (by decide),empty cap i q v 5 (by decide) (by decide),
      empty cap i q v 6 (by decide) (by decide)]
  · change Allowed t false .reserve _
    simp [Allowed,Job.args,cur,base,epoch,Op.before,slot,Nat.add_assoc,maxWord,
      empty cap i q t 1 (by decide) (by decide),empty cap i q t 2 (by decide) (by decide),
      empty cap i q t 3 (by decide) (by decide),empty cap i q t 6 (by decide) (by decide)]
  · intro k _
    have b := small (index cap i)
    change stage cap i q (1000000+k) = _
    simp [stage,show 1000000+k ≠ Kernel.CUR by omega,show 1000000+k ≠ row (index cap i) by omega]
  · intro a lo _
    change 1000000 ≤ a at lo
    refine ⟨fun v k hk => ?_,?_⟩
    · have := small v; omega
    · unfold Kernel.CUR; omega


def lane : KBootPages.Tenant → Fin 2 | .a => 0 | .b => 1

def request (b : ByteArray) (t : KBootPages.Tenant) : Job 2 :=
  ⟨lane t,ServiceCertificate.job b t,1000000,1⟩

def initial (b : ByteArray) (t : KBootPages.Tenant) :=
  stage (by decide) (lane t) (ServiceCertificate.job b t)

/-- Every admitted request has both a byte binding for every action and a
nonempty Form execution with the same response as the image-level oracle. -/
theorem admitted {b uart} (ok : ServiceCapstone.check b = some uart) :
    (∀ a, Bound b a) ∧ ∀ t, Ready (by decide) (request b t) (initial b t) ∧
      Nonempty (Execution (by decide) (request b t) (initial b t)) ∧
      ∀ e : Execution (by decide) (request b t) (initial b t), Retired e ∧
        KInvoke.receipt e.result = (ServiceCertificate.answer b t).elim .invalid KService.Response.result := by
  have cert := (ServicePolicy.admission_iff.mp (ServiceCapstone.accepted ok).1).1
  refine ⟨linked (ServiceCertificate.gate cert).1,fun t => ?_⟩
  have ready : Ready (by decide) (request b t) (initial b t) :=
    staged (by decide) (lane t) (ServiceCertificate.job b t) (by cases t <;> rfl)
      rfl rfl (ServiceCertificate.inputs cert t).len
  exact ⟨ready,total ready,fun e => ⟨retire ready e,(retire ready e).output⟩⟩

end FormLang.Architecture.ServiceKernel
