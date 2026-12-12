import FormLang.Sys.TsoPaging

/-!
# Deferred user leaf reclamation (HAL paging::retire_stale)

Project on an arbitrary retired mapping (root, virtual word, old frame) and
an arbitrary CPU. Start at the clear drain, *not* at IPI delivery. Earlier
TLB fills, walks, pins and ACKs may still exist. The initial generation is
`base`. Other writers can keep changing even this PTE. Ownership must exclude
reinstallation of the old frame, including buffered writes. This is not a
proof of ownership. See docs/M4-RECLAIM.md for the projection boundary.
-/
namespace FormLang.Sys.TsoReclaim
open Isa Tso TsoPaging Tlb

structure Leaf where
  root : Nat
  va : Nat
  old : Nat
  seq : Nat

structure Receipt where
  root : Nat
  seq : Nat
  ok : Bool

def mayRetire (l : Leaf) (a : Receipt) : Prop :=
  a.ok = true ∧ l.root = a.root ∧ l.seq < a.seq

abbrev Buffer := List (Nat × Nat)
def CleanBuf (l : Leaf) (b : Buffer) := (l.root + l.va, l.old) ∉ b

private theorem forwarded {l : Leaf} {b : Buffer} {m : Mem}
    (hb : CleanBuf l b) (hm : m (l.root + l.va) ≠ l.old) :
    readB b m (l.root + l.va) ≠ l.old := by
  unfold readB
  generalize h : (none : Option Nat) = acc
  have ha : acc.getD (m (l.root + l.va)) ≠ l.old := h ▸ hm
  clear h
  induction b generalizing acc with
  | nil => exact ha
  | cons w ws ih =>
    simp only [CleanBuf, List.mem_cons, not_or] at hb
    apply ih hb.2
    dsimp only
    split
    · intro bad
      exact hb.1 (Prod.ext (by symm; assumption) (Eq.symm bad))
    · exact ha

/-- The TSO drain cut. A pending store or own-buffer forwarding alone cannot
supply this premise. Competing stores below may supersede `x` immediately. -/
theorem drainCut {l : Leaf} {x t m cs ack} (h : TsoPaging.Run true l.root l.va x t m cs ack)
    (done : t.prog = []) (hx : x ≠ l.old) : m (l.root + l.va) ≠ l.old ∧ t.buf = [] := by
  obtain ⟨e,b⟩ := retired_visible (ordered_invariant h).1 done
  exact ⟨e ▸ hx, b⟩

/-- A kernel PCID and its user partner are distinct slots sharing a reuse epoch. -/
abbrev Tag := Nat × Bool
structure Walk where
  tag : Tag
  epoch : Nat
  value : Nat

structure Local where
  cache : Tag → Option Nat
  epoch : Nat → Nat
  flying : Walk → Prop
  pin : Option Nat

def Local.live (c : Local) (w : Walk) := c.flying w ∧ w.epoch = c.epoch w.tag.1

def Local.safe (c : Local) (old : Nat) :=
  (∀ p, c.cache p ≠ some old) ∧ (∀ w, c.live w → w.value ≠ old) ∧ c.pin ≠ some old

/-- Full invalidation or reuse_flush(p). Old completions can arrive but
cannot commit across invalidation. The pin is NOT canceled by invalidation. -/
def invalidate (c : Local) (hit : Nat → Bool) : Local :=
  { c with cache := fun p => if hit p.1 then none else c.cache p
           epoch := fun p => if hit p then c.epoch p + 1 else c.epoch p }

theorem canceled {c : Local} {w : Walk} {hit : Nat → Bool}
    (h : c.live w) (e : hit w.tag.1 = true) : ¬ (invalidate c hit).live w := by
  intro k
  simpa [invalidate, e, h.2] using k.2

private theorem invalidated {c : Local} {old : Nat} {hit : Nat → Bool}
    (bound : ∀ w, c.flying w → w.epoch ≤ c.epoch w.tag.1)
    (pin : c.pin ≠ some old) (prev : ∀ p, hit p = false → c.safe old) :
    (invalidate c hit).safe old := by
  refine ⟨fun p => ?_, fun w hw => ?_, pin⟩
  · cases e : hit p.1 with
    | true => simp [invalidate, e]
    | false => simpa [invalidate, e] using (prev _ e).1 p
  · have he := hw.2
    cases e : hit w.tag.1 with
    | true =>
      have le := bound w hw.1
      simp [invalidate, e] at he
      omega
    | false => exact (prev _ e).2.1 w ⟨hw.1, by simpa [invalidate, e] using he⟩

structure State where
  mem : Mem
  buf : Nat → Buffer
  cpu : Local
  req : Nat
  ack : Nat
  sampled : Nat → Prop
  flushed : Nat → Prop
  checked : Prop
  published : Nat → Prop
  holds : Bool

/-- Project one CPU's scan. `checked` records a past successful observation,
not the final ACK value (nested responders may overwrite it with a smaller one).
`flushed`/`sampled` are persistent sets, allowing arbitrary delays and replay.
The initiator lock gives one serialized generation stream, not a PTE lock. -/
inductive Step (l : Leaf) (base i : Nat) (s : State) : State → Prop where
  | store (j a x : Nat) : (a,x) ≠ (l.root+l.va,l.old) →
      Step l base i s {s with buf := fun k => if k = j then s.buf j ++ [(a,x)] else s.buf k}
  | drain (j a x : Nat) (b : Buffer) : s.buf j = (a,x)::b →
      Step l base i s {s with buf := fun k => if k = j then b else s.buf k, mem := upd s.mem a x}
  | start (p : Tag) : s.cpu.cache p = none →
      Step l base i s {s with holds := true, cpu.flying := fun v => v = ⟨p, s.cpu.epoch p.1, (xl l.root (view (s.buf i) s.mem
        (fun _ => s.cpu.cache p)) l.va).1⟩ ∨ s.cpu.flying v}
  | finish (w : Walk) : s.cpu.live w →
      Step l base i s {s with cpu.cache := fun p => if p = w.tag then some w.value else s.cpu.cache p}
  | pin (p : Tag) : s.cpu.pin = none →
      Step l base i s {s with cpu.pin := s.cpu.cache p}
  | unpin : Step l base i s {s with cpu.pin := none}
  | reuse (p : Nat) : Step l base i s {s with cpu := invalidate s.cpu (· == p)}
  | publish : Step l base i s {s with req := s.req + 1, published := fun g => g = s.req + 1 ∨ s.published g}
  | readGen : Step l base i s {s with sampled := fun g => g = s.req ∨ s.sampled g}
  | respond (g : Nat) (keep : Bool) : s.sampled g → s.cpu.pin = none →
      Step l base i s {s with cpu := invalidate s.cpu (fun _ => true), holds := keep,
                              flushed := fun v => v = g ∨ s.flushed v}
  | ack (g : Nat) : s.flushed g → Step l base i s {s with ack := g}
  | localFlush : s.cpu.pin = none →
      Step l base i s {s with cpu := invalidate s.cpu (fun _ => true), checked := True}
  | scan (g : Nat) : s.published g → g ≤ s.ack → Step l base i s {s with checked := True}
  | skip : s.holds = false →
      Step l base i s {s with checked := True}

/-- Each writer transition is the concrete Sys.Tso FIFO operation. -/
theorem issue_tso (s : State) (j : Nat) (r : Mem) :
    TStep ⟨[.basic (.st 0 1)], r, s.buf j⟩ s.mem
      ⟨[], r, s.buf j ++ [(r 0,r 1)]⟩ s.mem := .exec rfl

theorem drain_tso {s : State} {j a x : Nat} {b : Buffer} (e : s.buf j = (a,x)::b) (r : Mem) :
    TStep ⟨[], r, s.buf j⟩ s.mem ⟨[], r, b⟩ (upd s.mem a x) := by rw [e]; exact .flush

structure Inv (l : Leaf) (base : Nat) (s : State) : Prop where
  mem : s.mem (l.root+l.va) ≠ l.old
  buf : ∀ j, CleanBuf l (s.buf j)
  bound : ∀ w, s.cpu.flying w → w.epoch ≤ s.cpu.epoch w.tag.1
  gen : base ≤ s.req
  fresh : ∀ g, s.published g → base < g
  safe : (s.holds = false ∨ s.checked ∨ base < s.ack ∨ ∃ g, s.flushed g ∧ base < g) → s.cpu.safe l.old

private theorem invBound {l base s} (h : Inv l base s) (f : Nat → Bool) :
    ∀ w, (invalidate s.cpu f).flying w → w.epoch ≤ (invalidate s.cpu f).epoch w.tag.1 := by
  intro w hw
  have le := h.bound w hw
  simp only [invalidate]; split <;> omega

theorem preserve {l base i s t} (h : Inv l base s) (e : Step l base i s t) : Inv l base t := by
  cases e with
  | store j a x hx =>
    refine ⟨h.mem, fun k => ?_, h.bound, h.gen, h.fresh, h.safe⟩
    by_cases eq : k = j
    · subst k; simpa [CleanBuf, Ne.symm hx] using h.buf j
    · simpa [eq] using h.buf k
  | drain j a x b he =>
    have hb := h.buf j
    simp only [CleanBuf, he, List.mem_cons, not_or] at hb
    refine ⟨?_, fun k => ?_, h.bound, h.gen, h.fresh, h.safe⟩
    · simp only [upd]; split
      · intro bad; exact hb.1 (Prod.ext (by assumption) (Eq.symm bad))
      · exact h.mem
    · by_cases eq : k = j
      · simpa [eq, CleanBuf] using hb.2
      · simpa [eq] using h.buf k
  | start p miss =>
    refine ⟨h.mem,h.buf,?_,h.gen,h.fresh,?_⟩
    · rintro w (rfl | hw)
      · exact Nat.le_refl _
      · exact h.bound w hw
    · rintro (bad|ok)
      · contradiction
      have prev := h.safe (.inr ok)
      refine ⟨prev.1,fun w hw => ?_,prev.2.2⟩
      rcases hw.1 with rfl | old
      · dsimp only
        rw [miss_reads_buffer _ _ _ _ _ miss]
        exact forwarded (h.buf i) h.mem
      · exact prev.2.1 w ⟨old,hw.2⟩
  | finish w live =>
    refine ⟨h.mem,h.buf,h.bound,h.gen,h.fresh,fun ok => ?_⟩
    have prev := h.safe ok
    refine ⟨fun p => ?_,prev.2⟩
    dsimp only; split
    · exact fun e => prev.2.1 w live (Option.some.inj e)
    · exact prev.1 p
  | pin p _ =>
    refine ⟨h.mem,h.buf,h.bound,h.gen,h.fresh,fun ok => ?_⟩
    have prev := h.safe ok
    exact ⟨prev.1,prev.2.1,prev.1 p⟩
  | unpin => exact ⟨h.mem,h.buf,h.bound,h.gen,h.fresh,fun ok =>
      ⟨(h.safe ok).1,(h.safe ok).2.1,by simp⟩⟩
  | reuse p => exact ⟨h.mem,h.buf,invBound h (· == p),h.gen,h.fresh,fun ok =>
      invalidated (hit := (· == p)) h.bound (h.safe ok).2.2 (fun _ _ => h.safe ok)⟩
  | publish =>
    refine ⟨h.mem,h.buf,h.bound,Nat.le_succ_of_le h.gen,?_,h.safe⟩
    rintro g (rfl | old)
    · exact Nat.lt_succ_of_le h.gen
    · exact h.fresh g old
  | readGen => exact ⟨h.mem,h.buf,h.bound,h.gen,h.fresh,h.safe⟩
  | respond g _ _ pin | localFlush pin =>
    exact ⟨h.mem,h.buf,invBound h (fun _ => true),h.gen,h.fresh,fun _ =>
      invalidated (hit := fun _ => true) h.bound (by simp [pin]) (by simp)⟩
  | ack g fl =>
    refine ⟨h.mem,h.buf,h.bound,h.gen,h.fresh,?_⟩
    rintro (a | b | c | d)
    · exact h.safe (.inl a)
    · exact h.safe (.inr (.inl b))
    · exact h.safe (.inr (.inr (.inr ⟨g,fl,c⟩)))
    · exact h.safe (.inr (.inr (.inr d)))
  | scan g pub le => exact ⟨h.mem,h.buf,h.bound,h.gen,h.fresh,fun _ =>
      h.safe (.inr (.inr (.inl (Nat.lt_of_lt_of_le (h.fresh g pub) le))))⟩
  | skip no => exact ⟨h.mem,h.buf,h.bound,h.gen,h.fresh,fun _ => h.safe (.inl no)⟩

/-- The projection can begin at the clear's drain. The writer has no buffered
stores there. All pre-existing responder tokens and ACKs are at most `base`.
No initial coherence is assumed for a CPU that may hold the root. -/
inductive Run (l : Leaf) (base i : Nat) : State → Prop where
  | cut {s : State} {x t cs ack} (writer : Nat) :
      TsoPaging.Run true l.root l.va x t s.mem cs ack → t.prog = [] → x ≠ l.old →
      s.buf writer = t.buf → (∀ j, j ≠ writer → CleanBuf l (s.buf j)) →
      (∀ w, s.cpu.flying w → w.epoch ≤ s.cpu.epoch w.tag.1) →
      s.req = base → s.ack ≤ base → (∀ g, s.flushed g → g ≤ base) →
      (∀ g, ¬ s.published g) → ¬ s.checked → (s.holds = false → s.cpu.safe l.old) →
      Run l base i s
  | next {s t} : Run l base i s → Step l base i s t → Run l base i t

theorem invariant {l base i s} (h : Run l base i s) : Inv l base s := by
  induction h with
  | cut writer pre done hx buf other bound req ack fl pub check scope =>
    obtain ⟨mem,empty⟩ := drainCut (l := l) pre done hx
    refine ⟨mem, fun j => ?_, bound, Nat.le_of_eq req.symm, fun g hg => (pub g hg).elim, ?_⟩
    · by_cases e : j = writer
      · simp [e, buf, empty, CleanBuf]
      · exact other j e
    · rintro (no|bad|bad|⟨g,hg,lt⟩)
      · exact scope no
      · contradiction
      · exact (Nat.not_lt_of_ge ack bad).elim
      · exact (Nat.not_lt_of_ge (fl g hg) lt).elim
  | next _ e ih => exact preserve ih e

/-- The old value of paging::stale_tick_from, indexed by linearization
position, starting at 1. MAX is repeated forever. -/
def ticket (n : Nat) := min (n+1) (2^64-1)

/-- `tlb_ack::blocks`, including self exclusion. None models the fast
path without any remote generation, which must have no remote targets. -/
def blocks (me i : Nat) (request : Option Nat) (s : State) : Bool :=
  i != me && s.holds && (match request with
    | none => true
    | some g => decide (s.ack < g))

def scan (me n : Nat) (request : Option Nat) (obs : Nat → State) : Bool :=
  (List.range n).all fun i => !(blocks me i request (obs i))

/-- The initiator performs its full local invalidation before scanning. On
the remote projections marking a successful observation changes no hardware. -/
def mark (me i : Nat) (s : State) : State :=
  if i = me then {s with cpu := invalidate s.cpu (fun _ => true), checked := True}
  else {s with checked := True}

inductive Suffix (l : Leaf) (base i : Nat) (s : State) : State → Prop where
  | refl : Suffix l base i s s
  | more {t u} : Suffix l base i s t → Step l base i t u → Suffix l base i s u

theorem Suffix.keeps {l base i s t} (h : Suffix l base i s t)
    (pre : Run l base i s) (seen : s.checked) : Run l base i t ∧ t.checked := by
  induction h with
  | refl => exact ⟨pre,seen⟩
  | more _ e ih =>
    refine ⟨ih.1.next e,?_⟩
    cases e <;> first | exact ih.2 | trivial

structure Round (l : Leaf) (base n : Nat) (states : Nat → State) where
  me : Nat
  obs : Nat → State
  request : Option Nat
  pre : ∀ i, i < n → Run l base i (obs i)
  unpinned : (obs me).cpu.pin = none
  sent : ∀ g, request = some g → ∀ i, i < n → i ≠ me → (obs i).published g
  result : scan me n request obs = true
  later : ∀ i, i < n → Suffix l base i (mark me i (obs i)) (states i)

theorem Round.coverage {l base n states} (r : Round l base n states) {i} (hi : i < n) :
    Run l base i (states i) ∧ (states i).checked := by
  apply (r.later i hi).keeps
  · apply (r.pre i hi).next
    by_cases eq : i = r.me
    · subst i; simp only [mark, ite_true]; exact .localFlush r.unpinned
    simp only [mark, ite_eq_right eq]
    by_cases absent : (r.obs i).holds = false
    · exact .skip absent
    · have h : (r.obs i).holds = true := by simpa using absent
      have passed := List.all_eq_true.mp r.result i (List.mem_range.mpr hi)
      cases req : r.request with
      | none => simp [blocks,eq,h,req] at passed
      | some g =>
        apply Step.scan g (r.sent g req i hi eq)
        simpa [blocks,eq,h,req] using passed
  · simp [mark]; split <;> trivial

/-- A returned receipt and projections of its scan. If a flush started too
early or for another root its result tells us NOTHING about this leaf. -/
structure History (l : Leaf) (a : Receipt) (n : Nat) (endState : Nat → State) where
  clearAt : Nat
  flushAt : Nat
  base : Nat
  clearSeq : l.seq = ticket clearAt
  flushSeq : a.seq = ticket flushAt
  success : a.ok = true → l.root = a.root → clearAt < flushAt → Round l base n endState

/-- `retire_stale` may return the old frame only when no CPU can reach it
through this mapping, including an outstanding walk or pinned copy. -/
theorem retire_safe {l a n states} (hist : History l a n states) (free : mayRetire l a) :
    ∀ i, i < n → (states i).cpu.safe l.old ∧
      readB ((states i).buf i) (states i).mem (l.root+l.va) ≠ l.old := by
  obtain ⟨ok,root,lt⟩ := free
  rw [hist.clearSeq,hist.flushSeq] at lt
  have earlier : hist.clearAt < hist.flushAt := by unfold ticket at lt; omega
  intro i hi
  obtain ⟨run,seen⟩ := (hist.success ok root earlier).coverage hi
  have h := invariant run
  exact ⟨h.safe (.inr (.inl seen)), forwarded (h.buf i) h.mem⟩

/-- Nonvacuity: two writers, old partner hit and outstanding walk, then ACK,
then another delayed ACK overwrites it. The pending old completion is dead. -/
private def victim : Leaf := ⟨8,0,1,1⟩
private def stale : Walk := ⟨(7,true),0,1⟩
private def initState : State :=
  { mem := upd (fun _ => 1) 8 0, buf := fun _ => [], req := 5, ack := 5,
    sampled := fun _ => False, flushed := (· = 5), checked := False,
    published := fun _ => False, holds := true,
    cpu := ⟨fun _ => some 1, fun _ => 0, (· = stale), none⟩ }

private theorem before (i : Nat) : Run victim 5 i initState := by
  let r : Mem := fun k => if k = 0 then 8 else 0
  have a : TsoPaging.Run true 8 0 0 ⟨[.basic (.st 0 1),.mfence],r,[]⟩
      (fun _ => 1) (fun _ _ => none) (fun _ => False) := .init rfl rfl
  have b := TsoPaging.Run.writer a (TStep.exec (r' := r) (b' := [(8,0)])
    (m' := fun _ => 1) rfl)
  have c := TsoPaging.Run.writer b .flush
  have d := TsoPaging.Run.writer c (TStep.exec (r' := r) (b' := [])
    (m' := initState.mem) rfl)
  exact .cut 0 d rfl (by decide) rfl (by simp [initState,CleanBuf])
    (by simp [initState,stale]) rfl (by decide) (by simp [initState])
    (by simp [initState]) (by simp [initState]) (by simp [initState])

theorem late_ack : ∃ s, Run victim 5 1 s ∧ s.checked ∧ s.ack = 5 ∧
    s.mem 8 = 3 ∧ s.cpu.flying stale ∧ ¬s.cpu.live stale := by
  have a := (before 1).next (.store 1 8 3 (by decide))
  have b := (a.next .publish).next .readGen
  have c := b.next (.respond 6 true (.inl rfl) rfl)
  have d := (c.next (.drain 1 8 3 [] rfl)).next (.ack 6 (.inl rfl))
  have e := (d.next (.scan 6 (.inl rfl) (by decide))).next (.ack 5 (.inr rfl))
  exact ⟨_,e, trivial,rfl,rfl,rfl,fun live => Nat.noConfusion live.2⟩

private def remote : State :=
  { initState with
    req := 6
    ack := 6
    published := fun g => g = 6 ∨ False
    sampled := fun g => g = 6 ∨ False
    flushed := fun g => g = 6 ∨ g = 5
    cpu := invalidate initState.cpu (fun _ => true) }

/-- The complete `History` premise is inhabited with two holders and a
successful request. Scanning the prior generation's ACK cells fails. -/
theorem release_example :
    (∃ states, Nonempty (History victim ⟨8,2,true⟩ 2 states)) ∧
    mayRetire victim ⟨8,2,true⟩ ∧ scan 0 2 (some 6) (fun _ => initState) = false := by
  let obs := fun i : Nat => if i = 0 then initState else remote
  have pre : ∀ i, i < 2 → Run victim 5 i (obs i) := by
    intro i _
    unfold obs; split
    · exact before i
    · have read := ((before i).next .publish).next .readGen
      have f := (read.next (.respond 6 true (.inl rfl) rfl)).next (.ack 6 (.inl rfl))
      exact f
  have r : Round victim 5 2 (fun i => mark 0 i (obs i)) :=
    ⟨0,obs,some 6,pre,rfl,by
      intro g eq i _ ne
      simp [obs,ne,remote,Option.some.inj eq],rfl,fun _ _ => .refl⟩
  exact ⟨⟨_,⟨⟨0,1,5,rfl,rfl,fun _ _ _ => r⟩⟩⟩,⟨rfl,rfl,by decide⟩,rfl⟩

/-- Controls: invalidating only the kernel tag leaves the partner, and a
cache-only flush leaves a walk eligible to refill the old frame. -/
theorem partial_flush_stale :
    (if stale.tag.2 then initState.cpu.cache stale.tag else none) = some victim.old ∧
    ({initState.cpu with cache := fun _ => none} : Local).live stale ∧
    stale.value = victim.old := ⟨rfl,⟨rfl,rfl⟩,rfl⟩

end FormLang.Sys.TsoReclaim
