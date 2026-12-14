import FormLang.Architecture.ServiceOutcome

/-! Reuse of a retired SERVICE lane's two private pages. The next request
is supplied by trusted ingress. Restaging and publication are physical RAM
updates, not an allocator execution, an authorization check or a CPU restart.
No claim is made about supervisor records, registers or microarchitectural state. -/
namespace FormLang.Architecture.ServiceReuse
open Backend.X64 BootPair ServiceRun ServiceCertificate ServiceHandoff
open Sys.KBootPages (Tenant privateByte)
open Sys.KService (Request)

variable {b : Image} {uart : Receipt.Bytes} {B : Nat} {lsr : Nat → Nat}
  {p : Pair b B lsr}

private theorem cell_private {t a} (ha : privateByte t a) : privateByte t (cell a) := by
  unfold privateByte cell at *; omega

private theorem reset_word {t x y a} (r : Scrub.Low.Result t x y) (ha : privateByte t a) :
    y.m.mem (cell a) = 0 := by
  have bounds : 8*Scrub.Low.first t ≤ a ∧ a < 8*(Scrub.Low.first t+1024) := by
    unfold privateByte at ha; unfold Scrub.Low.first; omega
  have h := r.clear (a/8-Scrub.Low.first t) (by omega)
  rwa [show 8*(Scrub.Low.first t+(a/8-Scrub.Low.first t)) = cell a by unfold cell; omega] at h

/-- The eight zero bytes alone would not rule out high bits in a Nat.
Use the actual reset stores and B's frame to avoid any RAM-width premise. -/
theorem cleared_word (ok : ServiceCapstone.check b = some uart) (exit : Guest.Exit.check b)
    (p : Pair b B lsr) (t : Tenant) (a : Nat) (ha : privateByte t a) :
    p.d.out.m.mem (cell a) = 0 := by
  have hc := cell_private ha
  rw [Lane.out,p.d.branch.payload _ _ hc]
  cases t with
  | b => exact reset_word p.d.effect ha
  | a =>
    have frame := p.d.effect.frame (cell a)
      (.inl (Nat.lt_trans hc.2 (by decide)))
      (by
        intro k _
        exact Nat.ne_of_lt (Nat.lt_of_lt_of_le hc.2 (Nat.le_trans (by decide)
          (Nat.mul_le_mul_left 8 (Nat.le_add_right _ k)))))
    have eq : p.d.guest.x.m.mem = p.a.out.m.mem := by rw [p.inherited]; rfl
    rw [frame,(p.d.ready.payload _ _ hc).1,ServiceContinuity.peer_preserved ok exit p.d.guest _ hc,
      eq,Lane.out,p.a.branch.payload _ _ hc]
    exact reset_word p.a.effect ha

/-- Three launcher words (input, length, gas), then one word per code byte. -/
def fresh (q : Request) (j : Nat) : Nat :=
  if j = 0 then q.input.toNat else if j < 3 then q.code.length
  else Sys.KInvoke.loadCode q.code (j-3)

abbrev base (i : Bool) := Placement.dataPA (jobId i)

abbrev Written (i : Bool) (q : Request) (a : Nat) :=
  a % 8 = 0 ∧ base i ≤ a ∧ a < base i + 8*(3+q.code.length)

/-- Only aligned keys are updated. In particular, slack is not initialized
by this operation: its cleanliness has to come from retirement. -/
def stage (x : XSt) (i : Bool) (q : Request) : XSt :=
  let m := fun a => if Written i q a then fresh q ((a-base i)/8) else x.m.mem a
  {x with m := {x.m with mem := m}}

def publish (x : XSt) (i : Bool) : XSt :=
  {x with m := {x.m with mem := X86.upd x.m.mem (8*slot i) (token i)}}

def reuse (x : XSt) (i : Bool) (q : Request) := publish (stage x i q) i

variable {q : Request} {i : Bool}

theorem within_data (small : q.code.length ≤ 256) {a} (h : Written i q a) :
    privateByte (jobId i) a ∧ a < base i + 4096 := by
  unfold Written base Placement.dataPA at h
  unfold privateByte base Placement.dataPA; omega

private theorem separate (t : Tenant) (j : Bool) {a} (ha : privateByte t a) :
    a ≠ 8*slot j := by
  cases t <;> cases j <;> simp [privateByte,Sys.KBootPages.root,slot,token] at ha ⊢ <;> omega

/-- Staging keeps *both* tokens dead. Only the selected slot is then published. -/
theorem slots (post : Outcome p uart) (small : q.code.length ≤ 256) (i j : Bool) :
    (stage p.d.out i q).m.mem (8*slot j) = 0 ∧
    (reuse p.d.out i q).m.mem (8*slot j) = if j = i then token i else 0 := by
  have away : ¬ Written i q (8*slot j) := fun h => separate _ j (within_data small h).1 rfl
  have dead : (stage p.d.out i q).m.mem (8*slot j) = 0 := by
    simp only [stage,ite_eq_right away,post.dead]
  refine ⟨dead,?_⟩
  change X86.upd (stage p.d.out i q).m.mem _ _ _ = _
  rw [X86.upd,dead]; cases i <;> cases j <;> rfl

theorem frame (x : XSt) (a : Nat) (outside : ¬ Written i q a) (away : a ≠ 8*slot i) :
    (reuse x i q).m.mem a = x.m.mem a := by
  simp only [reuse,publish,X86.upd,ite_eq_right away,stage,ite_eq_right outside]

theorem byte_frame (x : XSt) (a : Nat) (outside : ¬ Written i q (cell a))
    (away : cell a ≠ 8*slot i) : Scrub.Low.byte (reuse x i q) a = Scrub.Low.byte x a := by
  unfold Scrub.Low.byte; rw [frame x _ outside away]

/-- Every private cell, including the other lane and both stack pages, is
specified without reference to either old request. -/
def expected (i : Bool) (q : Request) (a : Nat) :=
  if Written i q (cell a) then fresh q ((cell a-base i)/8) else 0

private theorem written_word (x : XSt) (small : q.code.length ≤ 256) {a}
    (h : Written i q a) : (reuse x i q).m.mem a = fresh q ((a-base i)/8) := by
  have away := separate _ i (within_data small h).1
  simp only [reuse,publish,X86.upd,ite_eq_right away,stage,ite_eq_left h]

theorem word (ok : ServiceCapstone.check b = some uart) (exit : Guest.Exit.check b)
    (p : Pair b B lsr) (small : q.code.length ≤ 256) (i : Bool) (t : Tenant) (a : Nat)
    (ha : privateByte t a) : (reuse p.d.out i q).m.mem (cell a) = expected i q a := by
  unfold expected; split
  · exact written_word _ small ‹_›
  · rw [frame _ _ ‹_› (separate _ i (cell_private ha)),cleared_word ok exit p _ _ ha]

/-- Byte sanitation requires only the terminal postcondition, not an extra
width invariant or a second successful execution. -/
theorem byte (post : Outcome p uart) (small : q.code.length ≤ 256) (i : Bool)
    (t : Tenant) (a : Nat) (ha : privateByte t a) :
    Scrub.Low.byte (reuse p.d.out i q) a = Isa.getB (expected i q a) (a%8) 1 := by
  unfold expected; split
  · unfold Scrub.Low.byte; rw [written_word _ small ‹_›]
  · rw [byte_frame _ _ ‹_› (separate _ i (cell_private ha)),post.cleared _ _ ha]
    simp [Isa.getB]

/-- Equality even between unrelated images, UART responses and polling schedules. -/
theorem no_stale {b' B' lsr' uart'} {p' : Pair b' B' lsr'}
    (post : Outcome p uart) (post' : Outcome p' uart') (small : q.code.length ≤ 256)
    (i : Bool) (t : Tenant) (a : Nat) (ha : privateByte t a) :
    Scrub.Low.byte (reuse p.d.out i q) a = Scrub.Low.byte (reuse p'.d.out i q) a :=
  (byte post small i t a ha).trans (byte post' small i t a ha).symm

/-- No padding writes are needed, even for an empty replacement request.
The canonical `loadCode` returns zero beyond the new code length. -/
theorem layout (ok : ServiceCapstone.check b = some uart) (exit : Guest.Exit.check b)
    (p : Pair b B lsr) (small : q.code.length ≤ 256) (i : Bool) (j : Nat) (hj : j < 1024) :
    (reuse p.d.out i q).m.mem (base i + 8*j) = fresh q j := by
  have ha : privateByte (jobId i) (base i + 8*j) := by
    unfold privateByte base Placement.dataPA; omega
  have h := word ok exit p small i _ _ ha
  have aligned : (base i + 8*j) % 8 = 0 := by unfold base Placement.dataPA; omega
  rw [expected,cell,aligned,Nat.sub_zero,show (base i + 8*j - base i)/8 = j by omega] at h
  rw [h]; split
  · rfl
  · rename_i away
    unfold Written at away
    have tail : q.code.length ≤ j-3 := by omega
    simp [fresh,show j ≠ 0 by omega,show ¬ j < 3 by omega,Sys.KInvoke.loadCode,
      List.getElem?_eq_none tail]

/-- The entire payload window, not just the prefix read by the new guest. -/
theorem payload (ok : ServiceCapstone.check b = some uart) (exit : Guest.Exit.check b)
    (p : Pair b B lsr) (small : q.code.length ≤ 256) (i : Bool) (j : Nat) (hj : j < 256) :
    (reuse p.d.out i q).m.mem (base i + 24 + 8*j) = Sys.KInvoke.loadCode q.code j := by
  rw [show base i + 24 + 8*j = base i + 8*(3+j) by omega,
    layout ok exit p small i _ (by omega)]
  simp [fresh,show ¬ 3+j < 3 by omega]

/-- Warm entry with the actual reused RAM. The next image supplies registers
and translation state. Besides matching the request, its unused input words
must be zero because `Shim.Ready` compares all 259 words, even for short code. -/
theorem start (ok : ServiceCapstone.check b = some uart) (exit : Guest.Exit.check b)
    (p : Pair b B lsr) {nextImage : Image} (input : PairedService.Input nextImage (jobId i) q)
    (padding : ∀ j, q.code.length ≤ j → j < 256 →
      ServiceCertificate.word nextImage (jobId i) (3+j) = 0) :
    let x := BootExitContext.user nextImage i
    Guest.Call.Start nextImage (jobId i)
      {x with m := {x.m with mem := (reuse p.d.out i q).m.mem}} := by
  apply BootSecondEntry.rebase (BootExitContext.start nextImage i)
  intro j hj
  rw [(BootExitContext.start nextImage i).ready.data _ hj]
  change (reuse p.d.out i q).m.mem (base i + 8*j) = ServiceCertificate.word _ _ j
  rw [layout ok exit p input.len i j (by omega)]
  match j with
  | 0 => exact input.input.symm
  | 1 => exact input.count.symm
  | 2 => exact input.gas.symm
  | j+3 =>
    rw [Nat.add_comm j 3]
    simp only [fresh,ite_eq_right (show 3+j ≠ 0 by omega),ite_eq_right (show ¬ 3+j < 3 by omega),
      Nat.add_sub_cancel_left]
    by_cases h : j < q.code.length
    · exact (input.payload j h).symm
    · have tail : q.code.length ≤ j := by omega
      rw [padding j tail (by omega)]
      simp [Sys.KInvoke.loadCode,List.getElem?_eq_none tail]

end FormLang.Architecture.ServiceReuse
