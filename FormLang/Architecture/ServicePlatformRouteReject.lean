import FormLang.Architecture.ServicePlatformRouteStep

namespace FormLang.Architecture.ServicePlatformRouteReject
open Backend.X64 BootByteWalk ServicePlatformRouteDecode ServicePlatformRouteStep
open BootSerialReturn (S jump)
open ServicePlatformRouteSample (called)

variable {m : Bytes} {x : XSt} {s : S}

private theorem next {op len n} (f : fetch m s.pc = some (op,len)) :
    run m (n+1) s = run m n (act op len s) := by rw [run, ServicePlatformControl.run, f]; rfl

private theorem outside {n} (p : 0x1003cc ≤ s.pc) : run m (n+1) s = none := by
  have f : fetch m s.pc = none := ite_eq_right (fun h => Nat.not_lt.mpr p h.2)
  rw [run, ServicePlatformControl.run, f]; rfl

theorem yieldVector (h : ServicePlatformYieldText.Text m)
    (v : (called x).m.mem ((called x).r 4 + 128) % 2^64 = 128) : enter m x = none := by
  obtain ⟨a,b,_⟩ := sites h
  have r : run m 11 (beginAt x) = none := by
    refine (next a).trans ((next b).trans (outside ?_))
    simp [act, beginAt, v, jump]
  simp [enter, guardAt, r]

theorem wrongVector (h : ServicePlatformYieldText.Text m)
    (v128 : (called x).m.mem ((called x).r 4 + 128) % 2^64 ≠ 128)
    (v129 : (called x).m.mem ((called x).r 4 + 128) % 2^64 ≠ 129) : enter m x = none := by
  obtain ⟨a,b,c,d,_⟩ := sites h
  have r : run m 11 (beginAt x) = none := by
    refine (next a).trans ((next b).trans ?_)
    simp [act, beginAt, v128]
    refine (next c).trans ((next d).trans (outside ?_))
    unfold XSt.r at v129
    simp [act, XSt.r, v129, jump]
  simp [enter, guardAt, r]

/-- Neither instruction budget from the status comparison reaches the receipt. -/
def Cannot (m : Bytes) (s : S) : Prop :=
  ∀ n, n = 6 ∨ n = 8 → ∀ t, run m n s = some t → t.pc ≠ 0x1003cc

private theorem highStatus (h : ServicePlatformYieldText.Text m) (pc : s.pc = 0x1003a3)
    (hs : 1 < s.x.m.mem (s.x.r 6) % 2^64) (n : Nat) : run m (n+3) s = none := by
  obtain ⟨_,_,_,_,_,a,b,_⟩ := sites h
  refine (next (by rw [pc]; exact a : fetch m s.pc = some (.cmp 6 0 1,4))).trans
    ((next (by simp [act, pc, b] : fetch m _ = some (.ja 0xca3,6))).trans (outside ?_))
  simp [act, pc, Nat.ne_of_gt (Nat.zero_lt_of_lt hs), Nat.ne_of_gt hs, jump]

theorem badStatus (h : ServicePlatformYieldText.Text m) (pc : s.pc = 0x1003a3)
    (hs : 1 < s.x.m.mem (s.x.r 6) % 2^64) : Cannot m s := by
  intro n hn t r
  rcases hn with rfl | rfl
  · rw [highStatus h pc hs 3] at r; contradiction
  · rw [highStatus h pc hs 5] at r; contradiction

private theorem fall {p d i len off n} (pc : s.pc = p)
    (a : fetch m p = some (.cmp 6 d i,len)) (b : fetch m (p+len) = some (.ja off,6))
    (lo : s.x.m.mem (s.x.r 6 + d) % 2^64 ≤ i) :
    ∃ u : S, u.pc = p+len+6 ∧ u.x.m = s.x.m ∧ run m (n+2) s = run m n u := by
  subst p
  refine ⟨act (.ja off) 6 (act (.cmp 6 d i) len s), ?_, rfl, (next a).trans (next b)⟩
  rcases Nat.lt_or_eq_of_le lo with lt | eq
  · simp [act, lt]
  · simp [act, eq]

private theorem highValue (h : ServicePlatformYieldText.Text m) (pc : s.pc = 0x1003a3)
    (hs : s.x.m.mem (s.x.r 6) % 2^64 ≤ 1)
    (hv : 255 < s.x.m.mem (s.x.r 6+8) % 2^64) (n : Nat) : run m (n+5) s = none := by
  obtain ⟨_,_,_,_,_,a,b,c,d,_⟩ := sites h
  obtain ⟨u,p,e,r⟩ := fall (n := n+3) pc a b hs
  rw [r]
  refine (next (by rw [p]; exact c : fetch m u.pc = some (.cmp 6 8 255,8))).trans
    ((next (by simp [act, p, d] : fetch m _ = some (.ja 0xc95,6))).trans (outside ?_))
  unfold XSt.r at hv
  simp [act, p, XSt.r, e, Nat.not_lt.mpr (Nat.le_of_lt hv), Nat.ne_of_gt hv, jump]

theorem badValue (h : ServicePlatformYieldText.Text m) (pc : s.pc = 0x1003a3)
    (hv : 255 < s.x.m.mem (s.x.r 6+8) % 2^64) : Cannot m s := by
  by_cases hs : 1 < s.x.m.mem (s.x.r 6) % 2^64
  · exact badStatus h pc hs
  intro n hn t r
  rcases hn with rfl | rfl
  · rw [highValue h pc (Nat.le_of_not_lt hs) hv 1] at r; contradiction
  · rw [highValue h pc (Nat.le_of_not_lt hs) hv 3] at r; contradiction

private theorem testZero {p d len off k n} (pc : s.pc = p)
    (a : fetch m p = some (.cmp 6 d 0,len)) (b : fetch m (p+len) = some (.jne off,k)) :
    ∃ u : S, u.pc = (if s.x.m.mem (s.x.r 6+d) % 2^64 = 0 then p+len+k else jump (p+len+k) off) ∧
      u.x.m = s.x.m ∧ run m (n+2) s = run m n u := by
  subst p
  refine ⟨act (.jne off) k (act (.cmp 6 d 0) len s), ?_, rfl, (next a).trans (next b)⟩
  simp [act]

theorem zeroNonzero (h : ServicePlatformYieldText.Text m) (pc : s.pc = 0x1003a3)
    (hs : s.x.m.mem (s.x.r 6) % 2^64 = 0)
    (hv : s.x.m.mem (s.x.r 6+8) % 2^64 ≠ 0) : Cannot m s := by
  by_cases hi : 255 < s.x.m.mem (s.x.r 6+8) % 2^64
  · exact badValue h pc hi
  obtain ⟨_,_,_,_,_,a,b,c,d,e,f,g,j⟩ := sites h
  unfold XSt.r at hs hv hi
  have toCheck (n : Nat) : ∃ u : S, u.pc = 0x1003c1 ∧ u.x.m = s.x.m ∧
      run m (n+6) s = run m n u := by
    obtain ⟨u,p,l,r⟩ := fall (n := n+4) pc a b (by simp [XSt.r, hs])
    obtain ⟨v,q,k,t⟩ := fall (n := n+2) p c d (by simpa only [XSt.r,l] using Nat.le_of_not_lt hi)
    obtain ⟨w,z,o,y⟩ := testZero (n := n) q e f
    exact ⟨w, by simp [z,XSt.r,k,l,hs], o.trans (k.trans l), r.trans (t.trans y)⟩
  intro n hn t r
  rcases hn with rfl | rfl
  · obtain ⟨u,p,_,y⟩ := toCheck 0
    rw [y,run,ServicePlatformControl.run] at r
    cases Option.some.inj r
    simp [p]
  · obtain ⟨u,p,l,y⟩ := toCheck 2
    obtain ⟨v,q,_,z⟩ := testZero (n := 0) p g j
    rw [y,z,run,ServicePlatformControl.run] at r
    cases Option.some.inj r
    simp [q,XSt.r,l,hv,jump]

#print axioms yieldVector
#print axioms wrongVector
#print axioms badStatus
#print axioms badValue
#print axioms zeroNonzero
end FormLang.Architecture.ServicePlatformRouteReject
