import FormLang.Sys.KPacket

/-!
Two receive partitions. Trusted dispatch binds the lane, installed write capability,
channel and live credits. Source pages are ingress only, never either receive page.
Parallelism here means arbitrary shuffles of whole calls with private registers.
DMA is a permission model for KPacket's byte writes, not a hardware operation.
-/
namespace FormLang.Sys.KPartition
open Isa ByteMem KPacket

structure Layout where
  tenant : Bool → Tenant
  distinct : ∀ {i j}, i ≠ j → tenant i ≠ tenant j

structure DMAWrite where
  window : Grant
  enabled : Bool

structure Call (l : Layout) where
  lane : Bool
  dma : DMAWrite
  channel : Channel
  ingress : ∀ i, channel.src.owner ≠ l.tenant i
  declared : Nat
  actual : Nat
  readCredit : Nat
  writeCredit : Nat

variable {l : Layout}

def Call.authorized (a : Call l) : Prop :=
  a.dma.enabled = true ∧ a.dma.window.owner = l.tenant a.lane ∧
  a.channel.dst.owner = l.tenant a.lane ∧
  a.dma.window.base ≤ a.channel.dst.base ∧
  a.channel.dst.base + a.declared ≤ a.dma.window.base + a.dma.window.size

instance (a : Call l) : Decidable a.authorized := by unfold Call.authorized; infer_instance

/-- Fail closed by revoking r3 before the packet program runs. -/
def start (a : Call l) (m : Bytes) : MSt :=
  ⟨fun | 0 => a.declared | 1 => a.actual | 2 => a.readCredit
       | 3 => if a.authorized then a.writeCredit else 0 | _ => 0, wordView m⟩

def length (a : Call l) := count a.channel (start a (fun _ => 0))

private theorem same_count (p : Channel) (r m n : Bytes) :
    count p ⟨r,m⟩ = count p ⟨r,n⟩ := by
  simp only [count, Valid]

theorem count_eq (a : Call l) (m : Bytes) : count a.channel (start a m) = length a :=
  same_count a.channel (start a m).regs (wordView m) (wordView (fun _ => 0))

def Writes (a : Call l) (x : Nat) :=
  a.channel.dst.base ≤ x ∧ x < a.channel.dst.base + length a

def applyCall (a : Call l) (m : Bytes) := copied a.channel m (length a)

theorem authorized_of_valid {a : Call l} {m} (v : Valid a.channel (start a m)) :
    a.authorized := by
  by_cases h : a.authorized
  · exact h
  simp [Valid, start, h] at v
  omega

theorem denied {a : Call l} (h : ¬ a.authorized) (m : Bytes) :
    length a = 0 ∧ applyCall a m = m := by
  have bad : ¬ Valid a.channel (start a (fun _ => 0)) := mt authorized_of_valid h
  have zero : length a = 0 := ite_eq_right bad
  refine ⟨zero, ?_⟩
  funext x
  simp [applyCall, zero, copied]; intros; omega

theorem checked {a : Call l} {x} (w : Writes a x) :
    a.authorized ∧ a.dma.window.allows x ∧ a.channel.dst.allows x ∧
    Own (l.tenant a.lane) x ∧ x < a.channel.dst.base + a.writeCredit := by
  unfold Writes length count at w
  split at w
  · rename_i v
    have auth := authorized_of_valid v
    have ⟨_,owner,_,lo,hi⟩ := auth
    have fits := v.2.2.2.2.1
    have credit := v.2.2.2.2.2.2
    simp only [start, auth, ite_true] at w fits credit
    have g : a.dma.window.allows x := by unfold Grant.allows; omega
    exact ⟨auth, g, by unfold Grant.allows; omega, owner ▸ Grant.owned g, by omega⟩
  · omega

theorem disjoint {a b : Call l} (ne : a.lane ≠ b.lane) {x} (w : Writes a x) :
    ¬ Writes b x := fun z =>
  exclusive (l.distinct ne) (checked w).2.2.2.1 (checked z).2.2.2.1

theorem frame (a : Call l) (m : Bytes) {x} (out : ¬ Writes a x) :
    applyCall a m x = m x := ite_eq_right out

theorem preserves (a : Call l) {m} (wf : WF m) : WF (applyCall a m) := by
  intro x
  unfold applyCall copied
  split <;> apply wf

abbrev Runs (a : Call l) (m : Bytes) (t : MSt) (c : Cost Res) :=
  Steps (code a.channel) 0 (start a m) (code a.channel).length t c

theorem outcome {a : Call l} {m t c} (run : Runs a m t c) (wf : WF m) :
    t.regs 16 = length a ∧ t.mem = wordView (applyCall a m) := by
  unfold applyCall
  rw [← count_eq a m]
  exact (contract run wf rfl).2

theorem wrong_tenant {a : Call l} {m t c} (run : Runs a m t c) (wf : WF m)
    (wrong : a.dma.window.owner ≠ l.tenant a.lane ∨ a.channel.dst.owner ≠ l.tenant a.lane) :
    t.regs 16 = 0 ∧ t.mem = wordView m := by
  apply no_partial run wf rfl
  intro v
  have h := authorized_of_valid v
  exact wrong.elim (· h.2.1) (· h.2.2.1)

/-- Check every executed store, not only bytes that differ on return. -/
def Guard (a : Call l) : Basic → MSt → Prop
  | .stw .b1 r _, u => Writes a (u.regs r)
  | .ldw .b1 _ r, u => a.authorized ∧ a.channel.src.allows (u.regs r)
  | .ld .., _ | .st .., _ | .ldw .., _ | .stw .., _ => False
  | _, _ => True

theorem guarded {a : Call l} {m t c} (run : Runs a m t c) (wf : WF m) :
    GEval (Guard a) (gen (transfer a.channel)) (start a m) t c := by
  apply GEval.mono _ (contract run wf rfl).1
  intro b u h
  cases b <;> try exact h
  all_goals
    rename_i k _ _
    cases k <;> try exact h
    obtain ⟨v,g,lt⟩ := h
  · exact ⟨authorized_of_valid v,g⟩
  · have eq : length a = (start a m).regs 0 := by
      rw [← count_eq a m, count, ite_eq_left v]
    exact ⟨g.1, by rw [eq]; exact lt⟩

/-- Read back the actual returned packed memory between dispatches. -/
def unpack (t : MSt) : Bytes := fun x => getB (t.mem (x/8)) (x%8) 1

inductive Trace : List (Call l) → Bytes → Bytes → Prop where
  | nil (m) : Trace [] m m
  | cons {a : Call l} {as m t c n} : Runs a m t c → Trace as (unpack t) n → Trace (a :: as) m n

theorem unpack_eq {a : Call l} {m t c} (run : Runs a m t c) (wf : WF m) :
    unpack t = applyCall a m := by
  funext x
  unfold unpack applyCall
  rw [byte_result run wf rfl, count_eq]

theorem total (as : List (Call l)) {m} (wf : WF m) : ∃ n, Trace as m n := by
  induction as generalizing m with
  | nil => exact ⟨_, .nil m⟩
  | cons a as ih =>
    obtain ⟨t,c,run⟩ := terminates a.channel (start a m) wf rfl
    have good : WF (unpack t) := by rw [unpack_eq run wf]; exact preserves a wf
    obtain ⟨n,tail⟩ := ih good
    exact ⟨n, .cons run tail⟩

/-- Compare all bytes outside the other partition, including immutable ingress. -/
def Agree (l : Layout) (i : Bool) (m n : Bytes) :=
  ∀ x, ¬ Own (l.tenant (!i)) x → m x = n x

private theorem local_step {i m n} (h : Agree l i m n) (a : Call l) :
    Agree l i (applyCall a m) (applyCall a n) := by
  intro x out
  unfold applyCall copied
  split
  · rename_i w
    have src : a.channel.src.allows (a.channel.src.base + (x - a.channel.dst.base)) := by
      unfold Grant.allows
      unfold length count at w
      split at w
      · rename_i v
        have := v.2.2.2.1
        omega
      · omega
    exact h _ (exclusive (a.ingress _) (Grant.owned src))
  · exact h _ out

def solo (i : Bool) (as : List (Call l)) := as.filter (fun a => a.lane == i)

def replay (as : List (Call l)) (m : Bytes) := as.foldl (fun s a => applyCall a s) m

private theorem project {as : List (Call l)} {m n} (tr : Trace as m n) (wf : WF m)
    {i s} (h : Agree l i m s) : Agree l i n (replay (solo i as) s) := by
  induction tr generalizing s with
  | nil => exact h
  | @cons a as m t c n run tail ih =>
    have e := unpack_eq run wf
    have good : WF (unpack t) := e.symm ▸ preserves a wf
    by_cases eq : a.lane = i
    · simp [solo, eq, replay]
      apply ih good
      rw [e]
      exact local_step h a
    · simp [solo, eq]
      apply ih good
      rw [e]
      intro x out
      have other : a.lane = !i := by cases i <;> cases ha : a.lane <;> simp_all
      have skip : ¬ Writes a x := fun w => out (other ▸ (checked w).2.2.2.1)
      exact (frame a m skip).trans (h x out)

/-- Any two completed compiled schedules agreeing on only this lane's calls
and initial visible bytes agree on its whole partition. The other lane may
change its initial data, reorder, insert or remove calls, or be absent. -/
theorem separation {as bs : List (Call l)} {m n m' n'} (i : Bool)
    (left : Trace as m n) (right : Trace bs m' n') (wf : WF m) (wf' : WF m')
    (same : solo i as = solo i bs) (init : Agree l i m m') : Agree l i n n' := by
  have a := project left wf init
  have b := project right wf' (i := i) (s := m') (fun _ _ => rfl)
  rw [same] at a
  exact fun x out => (a x out).trans (b x out).symm

local instance (j : Tenant) (x : Nat) : Decidable (Own j x) := by unfold Own; infer_instance

/-- Snapshot merge of independent executions equals any order-preserving shuffle. -/
theorem parallel {as : List (Call l)} {m n left right} (wf : WF m) (tr : Trace as m n)
    (a : Trace (solo false as) m left) (b : Trace (solo true as) m right) :
    n = fun x => if Own (l.tenant false) x then left x else right x := by
  have idem (i : Bool) : solo i as = solo i (solo i as) := by
    simp [solo, List.filter_filter]
  have localEq (i : Bool) : Agree l i m m := fun _ _ => rfl
  funext x
  split
  · rename_i own
    exact separation false tr a wf wf (idem false) (localEq false) x
      (exclusive (l.distinct (by decide : false ≠ true)) own)
  · rename_i out
    exact separation true tr b wf wf (idem true) (localEq true) x out

end FormLang.Sys.KPartition
