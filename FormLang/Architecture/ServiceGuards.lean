import FormLang.Architecture.ServiceRun

/-! Execute the decoded trace comparisons on the post-CALL state. RSI is
loaded only after both vector tests fell through. Comparisons read 64-bit
words with unsigned JA. Jcc consumes the comparison immediately, so flags
are not exported (the row overwrites them before any subsequent use).
Memory accesses here use the same supervisor identity view as the row. -/
namespace FormLang.Architecture.ServiceGuards
open Backend.X64 BootSerialAccess BootSerialReturn BootPair ServiceCertificate
open Receipt (Word Test Dest Frame)

def load (s : XSt) (base disp : Nat) : Word :=
  BitVec.ofNat 64 (s.m.mem (s.r base + disp))

def run (s : XSt) : List (Test × Dest) → Dest × XSt
  | [] => (.valid,s)
  | (t,d)::ts =>
    let a := match t with
      | .okAbove => s.set 6 (s.m.mem (s.r 3 + 24))
      | _ => s
    let taken := match t with
      | .yieldEq => load a RSP 128 == 128
      | .exitNe => load a RSP 128 != 129
      | .okAbove => decide (load a 6 0 > 1)
      | .valueAbove => decide (load a 6 8 > 255)
      | .okNe => load a 6 0 != 0
      | .valueNe => load a 6 8 != 0
    if taken then (d,a) else run a ts

def frame (s : XSt) : Frame :=
  let p := s.m.mem (s.r 3 + 24)
  ⟨load s RSP 128,load s 3 32,BitVec.ofNat 64 (s.m.mem p),BitVec.ofNat 64 (s.m.mem (p+8))⟩

private theorem pairIf (P : Prop) [Decidable P] (a b : Dest) (x : XSt) :
    (if P then (a,x) else (b,x)) = ((if P then a else b),x) := by split <;> rfl

/-- Even on malformed frames there is no result-pointer load before the
vector guards pass. This is an architectural, not speculative, statement. -/
theorem guards (s : XSt) : run s Receipt.branches =
    (Receipt.route (frame s) Receipt.branches,
      if load s RSP 128 = 129 then s.set 6 (s.m.mem (s.r 3 + 24)) else s) := by
  by_cases good : load s RSP 128 = 129
  · simp only [Receipt.branches,run,Receipt.route,Receipt.Test.taken,frame,good,
      show ((129 : Word) == 128) = false by decide,bne_self_eq_false,
      Bool.false_eq_true,ite_false,ite_true]
    simp only [load,XSt.set,XSt.r,X86.upd,ite_true,Nat.add_zero]
    simp only [pairIf]
    rfl
  · by_cases yields : load s RSP 128 = 128
    · simp only [Receipt.branches,run,Receipt.route,Receipt.Test.taken,frame,
        ite_eq_right (show (128 : Word) ≠ 129 by decide),yields,beq_self_eq_true,ite_true]
    · have miss : (load s RSP 128 != 129) = true := by exact bne_iff_ne.mpr good
      have skip : (load s RSP 128 == 128) = false := by exact beq_eq_false_iff_ne.mpr yields
      simp only [Receipt.branches,run,Receipt.route,Receipt.Test.taken,frame,
        ite_eq_right good,skip,miss,Bool.false_eq_true,ite_false,ite_true]

private theorem sample (x : XSt) : frame (BootTraceSample.entry x outer.ra) =
    BootTraceSample.sample x outer.ra := by
  unfold BootTraceSample.sample
  generalize BootTraceSample.entry x outer.ra = s
  rfl

def row : Dest × XSt → Option S
  | (.valid,s) => some ⟨s,0x1003cc,0,[]⟩
  | _ => none

def enter (b : ByteArray) (x : XSt) : Option S :=
  (Receipt.program b).bind fun p => row (run (BootTraceSample.entry x outer.ra) p.guards)

theorem linked {b uart i B lsr} (ok : ServiceCapstone.check b = some uart)
    (l : ServiceRun.Lane b i B lsr) :
    enter b l.irq = some (start l.irq (l.irq.m.mem (token i + 24))) := by
  have cert := (gate (ServicePolicy.admission_iff.mp (ServiceCapstone.accepted ok).1).1).2
  let s := BootTraceSample.entry l.irq outer.ra
  have h := BootTraceSample.layout l.incoming outer.ra
  have vector : load s RSP 128 = 129 := by
    unfold load s; rw [h.vector,l.vector]; rfl
  have ptr : s.m.mem (s.r 3 + 24) = l.irq.m.mem (token i + 24) := by
    unfold s; rw [h.job,h.below _ (by cases i <;> decide)]
  have valid : Receipt.route (frame s) Receipt.branches = .valid := by
    rw [sample]; exact l.route
  rw [enter,Receipt.decoded cert,Option.bind_some]
  change row (run s Receipt.branches) = _
  rw [guards,valid,ite_eq_left vector,ptr]
  rfl

end FormLang.Architecture.ServiceGuards
