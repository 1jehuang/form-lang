import FormLang.Architecture.ServiceResidentEnrollFrame
import FormLang.Architecture.ServiceResidentEnrollWalk

namespace FormLang.Architecture.ServiceResidentWitnessElf.Enroll
open Backend.X64 Sys.KResident
open ServicePilotWirePoll (Status)

open Traffic hiding window

/-- Counts exclude the common eight instructions per LSR sample. The
additional price of a failed fragment may be smaller than its allowance. -/
structure Flow (st d : Status) (c : Core) (pc i : Nat) (v : Core) (target j : Nat)
    (ops : List Traffic.Op) (k : Nat) : Prop where
  path : Path st d (8*(j-i)+k) c pc i v target j
  monotone : i ≤ j
  read : v.rx = c.rx + (stream false ops).length
  out : v.sent = c.sent ++ stream true ops

structure Failed (x : XSt) (p : Prime.S) (st d : Status) (c : Core) (pc i j : Nat)
    (ops : List Traffic.Op) (k : Nat) : Prop where
  stop : ∃ n v, Path st d n c pc i v 0x11e293 j ∧ Back x p v ∧ i ≤ j ∧
    n ≤ 8*(j-i)+k ∧ v.rx = c.rx + (stream false ops).length ∧ v.sent = c.sent ++ stream true ops

variable {x : XSt} {p : Prime.S} {st d : Status} {c v w : Core} {pc a b i j l k m : Nat}
  {ops more : List Traffic.Op}

theorem Flow.hop (path : Path st d k c pc i v a i) (read : v.rx = c.rx)
    (sent : v.sent = c.sent) : Flow st d c pc i v a i [] k := by
  exact ⟨by simpa only [Nat.sub_self,Nat.mul_zero,Nat.zero_add] using path, Nat.le_refl _,
    read, sent.trans (List.append_nil _).symm⟩

theorem Flow.then (f : Flow st d c pc i v a j ops k) (g : Flow st d v a j w b l more m) :
    Flow st d c pc i w b l (ops ++ more) (k+m) := by
  have ij := f.monotone
  have jl := g.monotone
  refine ⟨?_,Nat.le_trans ij jl,?_,?_⟩
  · rw [show 8*(l-i)+(k+m) = 8*(j-i)+k+(8*(l-j)+m) by omega]
    exact f.path.then g.path
  · rw [g.read,f.read,stream_append,List.length_append,Nat.add_assoc]
  · rw [g.out,f.out,stream_append,List.append_assoc]

theorem Failed.pre (g : Failed x p st d v a j l more m) (f : Flow st d c pc i v a j ops k) :
    Failed x p st d c pc i l (ops ++ more) (k+m) := by
  obtain ⟨n,t,path,back,jl,cap,read,out⟩ := g.stop
  have ij := f.monotone
  refine ⟨_,t,f.path.then path,back,Nat.le_trans ij jl,by omega,?_,?_⟩
  · rw [read,f.read,stream_append,List.length_append,Nat.add_assoc]
  · rw [out,f.out,stream_append,List.append_assoc]

theorem Failed.raise (g : Failed x p st d c pc i j ops k) (le : k ≤ m) :
    Failed x p st d c pc i j ops m := by
  obtain ⟨n,t,path,back,ij,cap,read,out⟩ := g.stop
  exact ⟨n,t,path,back,ij,by omega,read,out⟩

#print axioms Flow.then
#print axioms Failed.pre
#print axioms Failed.raise

end FormLang.Architecture.ServiceResidentWitnessElf.Enroll
