import FormLang.Stage2.ProofObserved
import FormLang.Stage2.HostPortContract

/-!
# Slot 21 only issues reset, print and six guest commands

Derive the port checks for an arbitrary ordered execution. In particular,
the caller is not asked to prove word bounds on an abstract parser or
checker output: this follows from decoding its real native return.
-/
namespace FormLang.Stage2.HostedProof
open ProofDriver ProofJobs
open Artifact (Bytes)
open LinuxExec (Entry Steps view returnIP)
open LinuxSeed (address imageBase)

variable {h : RAM} {io : Ports} {j : Job} {e : Event} {es : List Event} {a : Nat}
  {js : List Job} {seed : Bytes} {r : Invocation} {s : St}

/-- Shape of any event, including those leading to an error exit. -/
inductive Op (e : Event) : Prop where
  | reset (ok : Reset e)
  | print {a w} (ok : Print a w e)
  | invoke (cmd : GuestCommand e) (kept : ∀ i, i < 16777216 → e.after i = e.before i)

private theorem Printed.ops {k : Nat} {names : List Cells} (p : Printed k a names es) :
    ∀ e ∈ es, Op e := by
  induction p with
  | nil => simp
  | cons x y z _ ih =>
    intro e hit
    simp only [List.mem_cons] at hit
    rcases hit with rfl|rfl|rfl|hit
    · exact .print x
    · exact .print y
    · exact .print z
    exact ih _ hit

private theorem Reports.ops (p : Reports h j a es) : ∀ e ∈ es, Op e := by
  unfold Reports at p
  split at p
  · simp [p]
  exact p.ops

private theorem Dispatch.op {c : Nat} {m g : RAM} (call : Dispatch c m g e)
    (ok : 10 ≤ c ∧ c ≤ 15) : Op e := by
  refine .invoke (by rwa [GuestCommand,call.command]) ?_
  intro i hi
  rw [call.after,overlay,ite_eq_right (by omega)]

private theorem pair {p c : Event} (valid : j.valid (large (h 12012)) = true)
    (parserCall : ParseCall h io j p) (checkerCall : CheckCall h io j c) : Op p ∧ Op c := by
  simp only [Job.valid,Bool.and_eq_true,decide_eq_true_eq] at valid
  have lo := valid.1.1.1
  have hi := valid.1.1.2.1
  exact ⟨parserCall.op (by unfold parser; omega),checkerCall.op (by unfold parser; omega)⟩

theorem Ordered.ops (ord : Ordered h io a js es) : ∀ e ∈ es, Op e := by
  induction ord with
  | nil => simp
  | reject ok _ reset call =>
    simp only [Job.valid,Bool.and_eq_true,decide_eq_true_eq] at ok
    have lo := ok.1.1.1
    have hi := ok.1.1.2.1
    intro e hit
    rcases List.mem_cons.mp hit with rfl|hit
    · exact .reset reset
    cases List.mem_singleton.mp hit
    exact call.op (by unfold parser; omega)
  | decline ok _ _ reset parsed restore checked =>
    obtain ⟨left,right⟩ := pair ok parsed checked
    intro e hit
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
    rcases hit with rfl|rfl|rfl|rfl
    · exact .reset reset
    · exact left
    · exact .reset restore
    exact right
  | cons ok _ reset parsed restore checked logs _ ih =>
    obtain ⟨left,right⟩ := pair ok parsed checked
    intro e hit
    simp only [List.mem_cons,List.mem_append] at hit
    rcases hit with rfl|rfl|rfl|rfl|log|hit
    · exact .reset reset
    · exact left
    · exact .reset restore
    · exact right
    · exact logs.ops _ log
    exact ih _ hit


variable {extra : Nat → Invocation → Prop}

theorem Op.command (op : Op e) : HostPort.Command e := by
  have range : e.command = 1 ∨ e.command = 2 ∨ GuestCommand e := by
    cases op with
    | reset p => exact .inl p.command
    | print p => exact .inr (.inl p.command)
    | invoke p => exact .inr (.inr p)
  unfold GuestCommand at range
  exact ⟨by omega,by omega,fun bad => False.elim (by omega)⟩

private theorem Nested.bounded (call : Nested seed e r) {i : Nat}
    (lo : 16777216 ≤ i) (hi : i < 33554432) : e.after i < 2^64 := by
  obtain ⟨k,hk,rfl⟩ : ∃ k, k < 16777216 ∧ i = 16777216 + k := ⟨i-16777216,by omega,by omega⟩
  rw [call.output k hk]
  exact r.window.word_lt (.ram hk) _

theorem Op.reply (op : Op e) (mem : e ∈ es) (calls : Calls seed es extra)
    (before : HostPort.Bounded e.before) : HostPort.Bounded e.after := by
  cases op with
  | print p => rwa [p.after]
  | reset p =>
    intro i hi
    rw [p.after,overlay]
    split
    · decide
    exact before _ hi
  | invoke cmd kept =>
    intro i hi
    by_cases lo : i < 16777216
    · rw [kept _ lo]; exact before _ hi
    obtain ⟨_,call,_⟩ := calls e mem cmd
    exact call.bounded (by omega) hi

/-- Stateless projection. An actual service may additionally constrain
history, delivery, credentials or file descriptors. -/
def ports (seed : Bytes) (extra : Nat → Invocation → Prop) : HostPort.Service := fun _ e =>
  Op e ∧ (GuestCommand e → ∃ r, Nested seed e r ∧ extra e.command r)

private theorem dialogue {service : HostPort.Service} (history : List Event)
    (ok : ∀ e ∈ es, ∀ previous, service previous e) : HostPort.Dialogue service history es := by
  induction es generalizing history with
  | nil => exact .nil
  | cons x xs ih => exact .cons (ok x (.head _) _) (ih _ fun y hit => ok y (.tail _ hit))

theorem Ordered.contractWith {service : HostPort.Service} (ord : Ordered h io a js es)
    (calls : Calls seed es extra) (served : HostPort.Dialogue service [] es) : HostPort.Contract service es :=
  ⟨served,fun e hit => (ord.ops e hit).command,fun e hit => (ord.ops e hit).reply hit calls⟩

theorem Ordered.contract (ord : Ordered h io a js es) (calls : Calls seed es extra) :
    HostPort.Contract (ports seed extra) es :=
  ord.contractWith calls (dialogue [] fun e hit _ => ⟨ord.ops e hit,calls e hit⟩)

end FormLang.Stage2.HostedProof
