import FormLang.Architecture.ServiceResidentSubmitLoaded

namespace FormLang.Architecture.ServiceResidentWitnessElf.Submit
open Backend.X64
open ServicePilotWirePoll (Status)
open Sys.KResident hiding store
open Enroll (S Core machine point)
open ServiceResidentPacked (store write base place)

open Traffic (Walk Poll receive)
open ServiceResident.Raw (Follows Oversize)

private theorem Cursor.seekBound {x : XSt} {b : Batch} {pos : Nat} {c : Core} {m i j : Nat}
    {h : Header} {lane : Nat} {bs : Bytes} {tail : List (Nat × Bytes)} {st d : Status}
    {ps : List (Nat × Bytes)} (a : Cursor x b pos c (ps ++ (lane,bs)::tail))
    (limit : pos+m = 16) (ok : b.Valid h h.start) (nil : Intake.Pending x [])
    (w : Walk st i (receive (packets ps)) j true (receive (packets ps)))
    (src : Follows d c.rx (receive (packets ps))) :
    pos ≤ lane ∧ ∃ u, At st d (7*(lane-pos)+work ps+8*(j-i-(packets ps).length)+2)
      c (siteAt pos) i 0 u 0x11e4d4 j 0 ∧ Cursor x b lane u ((lane,bs)::tail) ∧
      lane < 16 ∧ u.rx = c.rx+(packets ps).length ∧ u.sp = c.sp := by
  induction m generalizing pos c ps i with
  | zero =>
    have last : pos = 16 := by omega
    have ids := a.ids
    simp [last, Enroll.last] at ids
  | succ k ih =>
    have lt : pos < 16 := by omega
    cases bit : Enroll.testBit b.mask pos with
    | false =>
      obtain ⟨path,nxt⟩ := a.skip (st := st) (d := d) (i := i) ok.maskFits lt bit
      obtain ⟨le,v,rest,r⟩ := ih nxt (by omega) w src
      refine ⟨by omega,v,?_,r⟩
      rw [show 7*(lane-pos)+work ps+8*(j-i-(packets ps).length)+2 =
        7+(7*(lane-(pos+1))+work ps+8*(j-i-(packets ps).length)+2) by omega]
      exact path.join rest
    | true =>
      have ids := a.ids
      rw [Enroll.choose ok.maskFits lt,bit,ite_eq_left rfl] at ids
      cases ps with
      | nil =>
        have owner : lane = pos := (List.cons.inj ids).1
        subst lane
        obtain ⟨l,u⟩ := count w
        change i+0 ≤ j at l
        change j-i ≤ 0 at u
        have ij : j = i := by omega
        subst j
        refine ⟨Nat.le_refl _,c,?_,a,lt,rfl,rfl⟩
        have test := a.branch (st := st) (d := d) (i := i) lt
        rw [bit] at test
        rw [Nat.sub_self,Nat.sub_self]
        exact test
      | cons p ps =>
        obtain ⟨l,bs⟩ := p
        have owner : l = pos := (List.cons.inj ids).1
        subst l
        obtain ⟨m,im,mj,w₁,s₁,w₂,s₂⟩ := parts (a := putPacket bs) (b := packets ps) w src
        obtain ⟨v,path,nxt,rx,sp⟩ := a.take ok nil lt bit w₁ s₁
        rw [← rx] at s₂
        obtain ⟨le,u,rest,r,fit,e,g⟩ := ih nxt (by omega) w₂ s₂
        refine ⟨by omega,u,?_,r,fit,?_,g.trans sp⟩
        · have run := path.join rest
          rw [work,show packets ((pos,bs)::ps) = putPacket bs ++ packets ps from rfl,List.length_append]
          rw [show 7*(lane-pos)+(34+(if bs.length=0 then 0 else 2)+15*bs.length+work ps)+
            8*(j-i-((putPacket bs).length+(packets ps).length))+2 =
            (7+(34+(if bs.length=0 then 0 else 2)+15*bs.length)+8*(m-i-(putPacket bs).length))+
            (7*(lane-(pos+1))+work ps+8*(j-m-(packets ps).length)+2) by omega]
          exact run
        · rw [show packets ((pos,bs)::ps) = putPacket bs ++ packets ps from rfl,List.length_append,e,rx,
            Nat.add_assoc]

/-- Stop after the selected branch, before consuming the designated owner's packet. -/
theorem Cursor.seek {x : XSt} {b : Batch} {pos : Nat} {c : Core} {m i j : Nat}
    {h : Header} {lane : Nat} {bs : Bytes} {tail : List (Nat × Bytes)} {st d : Status}
    {ps : List (Nat × Bytes)} (a : Cursor x b pos c (ps ++ (lane,bs)::tail))
    (limit : pos+m = 16) (ok : b.Valid h h.start) (nil : Intake.Pending x [])
    (w : Walk st i (receive (packets ps)) j true (receive (packets ps)))
    (src : Follows d c.rx (receive (packets ps))) :
    ∃ u, At st d (7*(lane-pos)+work ps+8*(j-i-(packets ps).length)+2)
      c (siteAt pos) i 0 u 0x11e4d4 j 0 ∧ Cursor x b lane u ((lane,bs)::tail) ∧
      lane < 16 ∧ u.rx = c.rx+(packets ps).length ∧ u.sp = c.sp := by
  exact (a.seekBound limit ok nil w src).2

#print axioms Cursor.seek

end FormLang.Architecture.ServiceResidentWitnessElf.Submit
