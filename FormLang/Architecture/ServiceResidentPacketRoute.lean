import FormLang.Architecture.ServiceResidentPacketResult
import FormLang.Architecture.ServiceResidentPacketSequence
import FormLang.Architecture.ServiceResidentPacketTag
import FormLang.Architecture.ServiceResidentPacketCount
import FormLang.Architecture.ServiceResidentPacketInner
import FormLang.Architecture.ServiceResidentPacketMode

namespace FormLang.Architecture.ServiceResidentWitnessElf.Packet
open Backend.X64
open Dispatch.Low (touch)
open Scrub.Low (byte)
open Admission (slotLayout outer inner start octet)
open Gate (S)
/-- No row invariant or successful decode is assumed here. A full sequence
counter exits before even the tag read. Every later branch uses live operands. -/
theorem route {x : XSt} {i} (t : Text x.m.mem) (hi : i < 16)
    (idx : x.r 5 = i) (fit : x.m.mem 0x11b400 < 2^64) : ∃ y, Result x y i := by
  obtain ⟨a,p,_⟩ := serial t i fit
  by_cases full : x.m.mem 0x11b400 = 2^64-1
  · rw [ite_eq_left full] at p
    refine ⟨a,?_,?_⟩
    · rw [ticks,target,ite_eq_left full,ite_eq_left full]; exact p
    · simp [target,full]
  rw [ite_eq_right full] at p
  have fa : Frame x a := p.frame
  obtain ⟨b,q,base,b2,b6⟩ := tagged (fa.text t) hi (fa.index.trans idx)
  rw [(fa.fields i).1] at q b6
  have u := p.join q
  by_cases g : tag x i = 1
  case neg => exact ⟨b,Result.reject (by simp [ticks,full,g])
    (by simp [target,valid,full,g]) (u.no g)⟩
  have ub := u.yes g
  have fb : Frame x b := ub.frame
  obtain ⟨c,r,len,c2,c6⟩ := outer_count (fb.text t) hi base
  rw [(fb.fields i).2.1] at r len
  have v := ub.join r
  by_cases sn : sized (count x i)
  case neg => exact ⟨c,Result.reject (by simp [ticks,full,g,sn])
    (by simp [target,valid,full,g,sn]) (v.no sn)⟩
  have vc := v.yes sn
  have fc : Frame x c := vc.frame
  have fields := fc.fields i
  obtain ⟨d,h,pointer,d10,d11,d2,d6⟩ := embedded (fc.text t) hi (fc.index.trans idx)
    (by rw [len,fields.2.1,reduced sn])
  rw [fields.2.2.1,fields.2.1] at h
  rw [fields.2.2.1] at d10 d11
  have w := vc.join h
  by_cases matched : size x i = count x i - 12
  case neg => exact ⟨d,Result.reject (by simp [ticks,full,g,sn,matched])
    (by simp [target,valid,full,g,sn,matched]) (w.no matched)⟩
  have wd := w.yes matched
  have fd : Frame x d := wd.frame
  obtain ⟨e,s,r8,rest⟩ := command (fd.text t) hi pointer
  rw [(fd.fields i).2.2.2] at s r8
  have both := wd.join s
  have tm : ticks x i = 27 := by simp [ticks,full,g,sn,matched]
  by_cases ok : mode x i ≤ 1
  case neg => exact ⟨e,Result.reject tm (by simp [target,valid,full,ok]) (both.no ok)⟩
  refine ⟨e,?_,fun _ => ⟨(rest 1 (by decide)).trans pointer,
    (rest 2 (by decide)).trans (d2.trans (c2.trans b2)),
    (rest 6 (by decide)).trans (d6.trans (c6.trans (b6.trans g))),r8,
    (rest 10 (by decide)).trans d10,(rest 11 (by decide)).trans d11⟩⟩
  rw [tm,target,ite_eq_right full,ite_eq_left (show valid x i from ⟨g,sn,matched,ok⟩)]
  exact both.yes ok

#print axioms route

end FormLang.Architecture.ServiceResidentWitnessElf.Packet