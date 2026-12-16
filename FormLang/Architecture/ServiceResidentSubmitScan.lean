import FormLang.Architecture.ServiceResidentSubmitSelect

namespace FormLang.Architecture.ServiceResidentWitnessElf.Submit
open Backend.X64
open ServicePilotWirePoll (Status)
open Sys.KResident hiding store
open Enroll (S Core machine point)
open ServiceResidentPacked (store write base place)

open Traffic (Walk receive)
open ServiceResident.Raw (Follows)
variable {st d : Status} {m pos i j : Nat} {c u : Core} {x : XSt} {b : Batch}
  {ps : List (Nat × Bytes)}

/-- Every owner is examined once. In particular the last owner advances
to the scheduler setup, never to an extra test or to a sentinel input. -/
theorem Cursor.scan {h : Header} {k : Nat} (a : Cursor x b pos c ps) (limit : pos+k = 16)
    (ok : b.Valid h h.start) (nil : Intake.Pending x [])
    (w : Walk st i (receive (packets ps)) j true (receive (packets ps)))
    (src : Follows d c.rx (receive (packets ps))) :
    ∃ u, At st d (7*k+work ps+8*(j-i-(packets ps).length)) c (siteAt pos) i 0 u 0x11e53e j 0 ∧
      u.base = mark (Intake.receive x b) b.mask 16 ∧ u.rx = c.rx+(packets ps).length ∧
      u.sp = c.sp ∧ Text u.base.m.mem := by
  induction k generalizing pos c ps i with
  | zero =>
    have last : pos = 16 := by omega
    subst pos
    have eq := a.ids
    rw [Enroll.last,List.map_eq_nil_iff] at eq
    subst ps
    obtain ⟨l,u⟩ := count w
    change i+0 ≤ j at l
    change j-i ≤ 0 at u
    have ij : j = i := by omega
    subst j
    obtain ⟨fs,split,done⟩ := a.done
    change b.submitted = fs ++ [] at split
    rw [List.append_nil] at split
    subst fs
    refine ⟨c,?_,done,rfl,rfl,a.text⟩
    rw [Nat.sub_self]
    intro ax dx z f
    exact ⟨ax,dx,z,f,rfl⟩
  | succ k ih =>
    have lt : pos < 16 := by omega
    cases bit : Enroll.testBit b.mask pos with
    | false =>
      obtain ⟨path,nxt⟩ := a.skip (st := st) (d := d) (i := i) ok.maskFits lt bit
      obtain ⟨v,rest,r⟩ := ih nxt (by omega) w src
      refine ⟨v,?_,r⟩
      rw [show 7*(k+1)+work ps+8*(j-i-(packets ps).length) =
        7+(7*k+work ps+8*(j-i-(packets ps).length)) by omega]
      exact path.join rest
    | true =>
      have ids := a.ids
      rw [Enroll.choose ok.maskFits lt,bit,ite_eq_left rfl] at ids
      cases ps with
      | nil => contradiction
      | cons p ps =>
        obtain ⟨l,bs⟩ := p
        have owner : l = pos := (List.cons.inj ids).1
        subst l
        obtain ⟨m,im,mj,w₁,s₁,w₂,s₂⟩ := parts (a := putPacket bs) (b := packets ps) w src
        obtain ⟨v,path,nxt,rx,sp⟩ := a.take ok nil lt bit w₁ s₁
        rw [← rx] at s₂
        obtain ⟨u,rest,r,e,g,t⟩ := ih nxt (by omega) w₂ s₂
        refine ⟨u,?_,r,?_,g.trans sp,t⟩
        · have run := path.join rest
          rw [work,show packets ((pos,bs)::ps) = putPacket bs ++ packets ps from rfl,List.length_append]
          rw [show 7*(k+1)+(34+(if bs.length=0 then 0 else 2)+15*bs.length+work ps)+
            8*(j-i-((putPacket bs).length+(packets ps).length)) =
            (7+(34+(if bs.length=0 then 0 else 2)+15*bs.length)+8*(m-i-(putPacket bs).length))+
            (7*k+work ps+8*(j-m-(packets ps).length)) by omega]
          exact run
        · rw [show packets ((pos,bs)::ps) = putPacket bs ++ packets ps from rfl,List.length_append,e,rx,
            Nat.add_assoc]

#print axioms Cursor.scan

end FormLang.Architecture.ServiceResidentWitnessElf.Submit
