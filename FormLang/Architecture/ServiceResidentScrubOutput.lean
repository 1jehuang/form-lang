import FormLang.Architecture.ServiceResidentScrubRefuse
import FormLang.Architecture.ServiceResidentScrubDecision
import FormLang.Architecture.ServiceResidentScrubExact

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

private theorem ok (h : check b) (valid : Intact code (writes b).reverse) {r c}
    (pre : Path rd s (scanStart b r c) k) (good : ∀ a ∈ ranges, Matches rd (writes b).reverse a) :
    ∀ v, Outputs code rd s v ↔ observe b c (rd (writes b).reverse) = some v := by
  rw [equal_good h c good]
  have full := pre.trans (confirm h r c good)
  exact sent (full.execute (by simpa only [final,result] using valid)) (final_words h r c).2.1

private def A : Span := ⟨0x600000,512⟩
private def B : Span := ⟨0x107000,3072⟩
private def C : Span := ⟨0x111000,6656⟩

private theorem order (h : check b) : reads b = A.visits ++ (B.visits ++ C.visits) := by
  rw [reads,decoded h]
  change targets [A,B,C] = _
  simp only [targets,List.flatMap_cons,List.flatMap_nil,List.append_nil]

theorem outputs (h : check b) (valid : Intact code (writes b).reverse) {r c}
    (pre : Path rd s (scanStart b r c) k) :
    ∀ v, Outputs code rd s v ↔ observe b c (rd (writes b).reverse) = some v := by
  have eq := order h
  rcases classify rd (writes b).reverse A with a | ⟨i,fail⟩
  case inr =>
    rw [equal_miss (pre := []) (rest := B.visits ++ C.visits) h c (by rw [List.nil_append,eq]) (by simp) fail]
    exact (refused (pc := 0x11e04f) h valid pre rfl at_11e04f at_11e054 at_11e059 at_11e05c
      rfl (by decide) fail).exact
  have p := pre.trans (scanA (r := endRegs (stage r (codeFor c))) rfl a)
  rcases classify rd (writes b).reverse B with d | ⟨i,fail⟩
  case inr =>
    rw [equal_miss (pre := A.visits) (rest := C.visits) h c (by rw [List.append_assoc,eq]) a fail]
    exact (refused (pc := 0x11e05e) h valid p rfl at_11e05e at_11e063 at_11e068 at_11e06b
      rfl (by decide) fail).exact
  have q := p.trans (scanB (r := indexed (endRegs (stage r (codeFor c))) 0x601000 0) rfl d _)
  rcases classify rd (writes b).reverse C with e | ⟨i,fail⟩
  case inr =>
    have seen : ∀ j ∈ A.visits ++ B.visits, rd (writes b).reverse j = some 0 :=
      List.forall_mem_append.mpr ⟨a,d⟩
    rw [equal_miss (rest := []) h c (by rw [List.append_nil,List.append_assoc,eq]) seen fail]
    exact (refused (pc := 0x11e06d) h valid q rfl at_11e06d at_11e072 at_11e077 at_11e07a
      rfl (by decide) fail).exact
  apply ok h valid pre
  intro f hf
  change f ∈ [A,B,C] at hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact a
  · exact d
  · exact e

#print axioms Denied.exact
#print axioms outputs
end FormLang.Architecture.ServiceResidentWipe.Scrub
