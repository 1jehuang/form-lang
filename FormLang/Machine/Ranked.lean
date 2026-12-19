import FormLang.Machine.Access

/-! On an admitted, ranked kernel the first unmet dynamic obligation has
    a witness in the source: a requested overlapping byte or a deep chain
    of charged, unreturned calls. No successful execution premise. -/
namespace FormLang.Machine.Ranked
open Proc GateOrigins Spine Supervisor Session StackRank StackBound Access EndToEnd

variable {i : Inputs} {f : File} {k : Kernel.Image} {w : World}
  {s : State Out} {e : Session.Input}

inductive Reason (f : File) (k : Kernel.Image) (s : State Out) (e : Session.Input) : Prop where
  | pointer {x : Out} {p : Span} {j : Nat} :
      s.out.next = .inside x → span x s.top (locate k x.pc) = some p → j < p.count →
      Window.area f p.lo p.hi (p.base + UInt64.ofNat j) → Reason f k s e
  | user {u m r} {d : Word × UInt8} :
      s.out.next = .outside (.user u) m → e.user u m s.out.bank = some r → d ∈ r.writes →
      (Guard.desc d.1 ∨ (0x100000 ≤ d.1.toNat ∧ d.1.toNat < (text f).limit)) → Reason f k s e
  | recursion {x : Out} {n} : s.out.next = .inside x → 774 ≤ n →
      Live k s.top x.frame n → CutSlots.Slots k s.top x.frame n → Reason f k s e

private theorem conflict (h : ¬Separated f k s e) : Reason f k s e := by
  unfold Separated at h
  cases eq : s.out.next with
  | inside x =>
    rw [eq] at h
    cases wr : span x s.top (locate k x.pc) with
    | none => simp [wr,safe] at h
    | some p =>
      simp only [wr,safe,Window.clear_iff,PhysicalFetch.away] at h
      obtain ⟨a,bad⟩ := Classical.not_forall.mp h
      by_cases prot : Window.area f p.lo p.hi a
      · obtain ⟨j,bad'⟩ := Classical.not_forall.mp (mt (fun r _ => r) bad)
        by_cases short : j < p.count
        · have eq' : p.base + UInt64.ofNat j = a := Classical.byContradiction fun n => bad' fun _ => n
          exact .pointer eq wr short (eq'.symm ▸ prot)
        exact (bad' fun lt => (short lt).elim).elim
      exact (bad fun ha => (prot ha).elim).elim
  | outside endp m =>
    rw [eq] at h
    cases endp with
    | user u =>
      simp only [Apart] at h
      obtain ⟨r,no⟩ := Classical.not_forall.mp h
      by_cases came : e.user u m s.out.bank = some r
      · obtain ⟨d,no'⟩ := Classical.not_forall.mp (mt (fun a _ => a) no)
        by_cases present : d ∈ r.writes
        · refine .user eq came present ?_
          by_cases desc : Guard.desc d.1
          · exact .inl desc
          have below : ¬(d.1.toNat < 0x100000 ∨ (text f).limit ≤ d.1.toNat) :=
            fun ex => no' fun _ => ⟨desc,ex⟩
          exact .inr (by omega)
        exact (no' fun a => (present a).elim).elim
      exact (no fun a => (came a).elim).elim
    | _ => exact (h trivial).elim

/-- This is a bound on *outstanding* recursion, not a fuel or time bound. -/
theorem first (file : Kernel.admit i f = .ok k)
    (w : World) (n : Nat) :
    let z := Preflight.first f k w n
    z.index < n → Reason f k z.state (w.input z.index) := by
  intro z short
  have interval := (Preflight.frontier file w n).1
  have bad := interval.bad short
  have h := Kernel.admitted file
  obtain ⟨sz,size⟩ := SlotFit.valid h.slots
  obtain ⟨t,_,link⟩ := linked h (sz := sz) size (w := w) (n := z.index)
    (fun j lo => interval.all j (Nat.zero_le _) lo)
  have l : Link f k sz w.ram z.state t := by rw [show z.state = _ from interval.atStop]; exact link
  by_cases sep : Separated f k z.state (w.input z.index)
  · have deep : ¬Limited k z.state := fun lim => bad (allowed h (sound h.stack) size l lim sep)
    unfold Limited at deep
    cases eq : z.state.out.next with
    | outside => rw [eq] at deep; exact (deep trivial).elim
    | inside x =>
      simp only [eq,Shallow] at deep
      obtain ⟨d,no⟩ := Classical.not_forall.mp deep
      have live : Live k z.state.top x.frame d := Classical.byContradiction fun a =>
        no fun c => (a c).elim
      have big : ¬d ≤ 773 := fun le => no fun _ => le
      exact .recursion eq (by omega : 774 ≤ d) live (CutSlots.slots l.ceiling live)
  exact conflict sep

theorem guarded (file : Kernel.admit i f = .ok k)
    {n : Nat} (depth : ∀ j < n, Limited k (spec f k w j) ∨ Data k (spec f k w j))
    (addresses : ∀ j < n, Separated f k (spec f k w j) (w.input j)) :
    EndToEnd.Defined f k w n := by
  have h := Kernel.admitted file
  obtain ⟨sz,size⟩ := SlotFit.valid h.slots
  induction n with
  | zero => intro j hj; omega
  | succ n ih =>
    have before := ih (fun j l => depth j (by omega)) (fun j l => addresses j (by omega))
    intro j lt
    by_cases earlier : j < n
    · exact before j earlier
    obtain ⟨t,_,link⟩ := linked h (sz := sz) size before
    have eq : j = n := by omega
    subst j
    exact sufficient h (sound h.stack) size link (depth n lt) (addresses n lt)

theorem safe (file : Kernel.admit i f = .ok k)
    {n : Nat} (depth : ∀ j < n, Limited k (spec f k w j))
    (addresses : ∀ j < n, Separated f k (spec f k w j) (w.input j)) :
    EndToEnd.Defined f k w n :=
  guarded file (fun j hj => .inl (depth j hj)) addresses

/-- On every admitted world with separated source accesses and bounded
    simultaneous recursion, execution agrees forever, including on faults,
    waits and user reentry. There is no dynamic target-side hypothesis. -/
theorem execution (file : Kernel.admit i f = .ok k)
    (depth : ∀ j, Limited k (spec f k w j))
    (addresses : ∀ j, Separated f k (spec f k w j) (w.input j)) :
    (fun n => (machine f k w n).map readCPU) = (fun n => some (readSpec (spec f k w n))) := by
  funext n
  exact (execute file (safe file (w := w) (n := n) (fun j _ => depth j)
    (fun j _ => addresses j))).1

end FormLang.Machine.Ranked
