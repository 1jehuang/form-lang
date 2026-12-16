import FormLang.Architecture.ServiceResidentScrubReport
import FormLang.Architecture.ServiceResidentScrubAgree

/-! Readback refinement for arbitrary readers. A missing operand never causes
a debug write. A nonzero operand reaches the mismatch path, not the
controller status path. -/
namespace FormLang.Architecture.ServiceResidentWipe.Scrub
open BootByteWalk (Bytes)

variable {code : Source} {rd : Reader} {s t : S} {k v : Nat} {b : ByteArray}

def Outputs (code : Source) (rd : Reader) (s : S) (v : Nat) : Prop :=
  ∃ n u, run code rd n s = some u ∧ u.out = some (0xf4,v)

private theorem sent (path : run code rd k s = some t) (out : t.out = some (0xf4,v)) :
    ∀ w, Outputs code rd s w ↔ some v = some w := by
  intro w
  constructor
  · rintro ⟨n,u,ran,write⟩
    obtain rfl := (first path (by rw [out]; simp) n).mp ⟨u,ran,by rw [write]; simp⟩
    obtain rfl := Option.some.inj (path.symm.trans ran)
    rw [out] at write
    exact congrArg (fun p => some p.2) (Option.some.inj write)
  · rintro eq
    obtain rfl := Option.some.inj eq
    exact ⟨_,_,path,out⟩

theorem Denied.exact {ws answer cut probes} (deny : Denied code rd s ws answer cut probes) :
    ∀ w, Outputs code rd s w ↔ answer.map (fun _ => 0x12) = some w := by
  cases answer with
  | none =>
    intro w
    refine iff_of_false ?_ (by simp)
    rintro ⟨n,u,ran,write⟩
    rw [(deny.2 n u ran).2] at write
    contradiction
  | some x =>
    obtain ⟨u,ran,_,write,_⟩ := deny
    exact sent ran write

theorem Last.outputs {ans : Option Nat} (endAt : Last code rd t ans)
    (path : run code rd k s = some t) : ∀ v, Outputs code rd s v ↔ ans = some v := by
  cases ans with
  | some _ => exact sent path endAt.out
  | none =>
    intro v
    refine iff_of_false ?_ (by simp)
    rintro ⟨n,u,ran,write⟩
    rw [((blocked path endAt.1 endAt.2).1 n u ran).2] at write
    contradiction

theorem outputs (h : check b) (valid : Intact code (writes b).reverse) {r c}
    (pre : Path rd s (scanStart b r c) k) :
    ∀ v, Outputs code rd s v ↔ observe b c (rd (writes b).reverse) = some v := by
  obtain ⟨_,_,post⟩ := report h valid rd r c
  intro v
  generalize eq : observe b c (rd (writes b).reverse) = ans
  exact Last.outputs (post.last ans eq)
    ((pre.trans post.path).execute (by rw [post.done]; exact valid)) v

#print axioms Last.outputs
#print axioms Denied.exact
#print axioms outputs
end FormLang.Architecture.ServiceResidentWipe.Scrub
