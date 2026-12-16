import FormLang.Architecture.ServiceResidentScrubRefuse
import FormLang.Architecture.ServiceResidentScrubDecision
import FormLang.Architecture.ServiceResidentScrubExact
import FormLang.Architecture.ServiceResidentScrubOrder
import FormLang.Architecture.ServiceResidentScrubBeforeMiss

/-! One readback classification supplies the path, history, and bill for all readers. -/
namespace FormLang.Architecture.ServiceResidentWipe.Scrub
open BootByteWalk (Bytes)

variable {code : Source} {rd : Reader} {s t : S} {k : Nat} {b : ByteArray}

/-- The first nonzero or absent observation determines the maximal cut.
A missing read is attempted but never appended to the retired probe log. -/
def Bill (b : ByteArray) (rd : Reader) (q : Nat) (t : S) : Prop :=
  let f := rd (writes b).reverse
  ((∀ p ∈ reads b, f p = some 0) ∧ q = 10267 ∧ t.probes = (reads b).reverse) ∨
  ∃ j p, j < 10240 ∧ (reads b)[j]? = some p ∧
    (∀ a ∈ (reads b).take j, f a = some 0) ∧ f p ≠ some 0 ∧
    q = offset j + extra (f p) ∧ t.probes.length = j + seen (f p)

theorem Bill.bound {q} (bill : Bill b rd q t) : q ≤ 10267 := by
  rcases bill with ⟨_,rfl,_⟩ | ⟨j,p,lt,_,_,_,eq,_⟩
  · exact Nat.le_refl _
  · have := cost_bound lt
    rw [eq,extra]; split <;> omega

structure Report (b : ByteArray) (code : Source) (rd : Reader) (s : S)
    (c : Bool) (q : Nat) (t : S) : Prop where
  path : Path rd s t q
  done : t.stores = (writes b).reverse
  part : ∃ xs, (reads b).reverse = xs ++ t.probes
  bill : Bill b rd q t
  last : ∀ ans, observe b c (rd (writes b).reverse) = ans → Last code rd t ans

private theorem issue {pre rest ps : List Nat} {a n i : Nat}
    (h : check b) (c : Bool)
    (ord : reads b = pre ++ (Span.mk a n).visits ++ rest)
    (ok : ∀ p ∈ pre, rd (writes b).reverse p = some 0)
    (bad : Miss rd (writes b).reverse ⟨a,n⟩ i) (psEq : ps = pre.reverse)
    (bill : k + 2 + i = offset (pre.length+i))
    (run : let ans := rd (writes b).reverse (a+8*i)
           ∃ t, Path rd s t (k+2+i+extra ans) ∧ t.stores = (writes b).reverse ∧
             t.probes = spanRev a (i+seen ans) ps ∧ Last code rd t (ans.map fun _ => 0x12)) :
    ∃ q t, Report b code rd s c q t := by
  obtain ⟨u,path,done,log,endAt⟩ := run
  have idx := span_at ord bad.1
  have lt := List.getElem?_eq_some_iff.mp idx
  obtain ⟨len,_⟩ := lt
  rw [(lengths h).2] at len
  have inRange : i < n := bad.1
  refine ⟨_,u,path,done,?_,Or.inr ⟨_,_,len,idx,before_miss ord ok bad,bad.2.2,?_,?_⟩,?_⟩
  · rw [log,psEq]
    apply span_prefix ord
    unfold seen; split <;> omega
  · rw [bill]
  · rw [log,span_length,psEq,List.length_reverse,Nat.add_assoc]
  · rw [equal_miss h c ord ok bad]; rintro _ rfl; exact endAt

private def A : Span := ⟨0x600000,512⟩
private def B : Span := ⟨0x107000,3072⟩
private def C : Span := ⟨0x111000,6656⟩

private theorem order (h : check b) : reads b = A.visits ++ (B.visits ++ C.visits) := by
  rw [reads,decoded h]
  change targets [A,B,C] = _
  simp only [targets,List.flatMap_cons,List.flatMap_nil,List.append_nil]

private theorem good_report (h : check b) (r : Regs) (c : Bool)
    (good : ∀ a ∈ ranges, Matches rd (writes b).reverse a) :
    Report b code rd (scanStart b r c) c 10267 (final b r c) := by
  have fields (g : Regs) (ws ps : List Nat) :
      (result b g ws ps).stores = ws ∧ (result b g ws ps).probes = ps ∧
        (∃ xs, ps = xs ++ (result b g ws ps).probes) := ⟨rfl,rfl,[],rfl⟩
  have f := fields (endRegs (stage r (codeFor c))) (writes b).reverse (reads b).reverse
  refine ⟨confirm h r c good,f.1,f.2.2,.inl ⟨?_,rfl,f.2.1⟩,?_⟩
  · rw [reads,decoded h]
    intro p hp
    obtain ⟨a,ha,hin⟩ := List.mem_flatMap.mp hp
    exact good a ha p hin
  · rw [equal_good h c good]; rintro _ rfl; exact final_words h r c

theorem report (h : check b) (valid : Intact code (writes b).reverse)
    (rd : Reader) (r : Regs) (c : Bool) :
    ∃ q t, Report b code rd (scanStart b r c) c q t := by
  have eq := order h
  rcases classify rd (writes b).reverse A with a | ⟨i,fail⟩
  case inr =>
    have lt : i < 512 := fail.1
    exact issue (k := 0) (ps := []) (pre := []) (rest := B.visits ++ C.visits) h c
      (by rw [List.nil_append,eq]; rfl) (by simp) fail rfl
      (by simp [offset,lt]; omega)
      (refused_path (pc := 0x11e04f) h valid (.refl (scanStart b r c)) rfl
        at_11e04f at_11e054 at_11e059 at_11e05c rfl (by decide) fail)
  have p := scanA (r := endRegs (stage r (codeFor c))) rfl a
  rcases classify rd (writes b).reverse B with d | ⟨i,fail⟩
  case inr =>
    have lt : i < 3072 := fail.1
    exact issue (k := 515) (ps := spanRev 0x600000 512 []) (pre := A.visits) (rest := C.visits) h c
      (by rw [List.append_assoc,eq]; rfl) a fail (by rw [spanRev,List.append_nil]; rfl)
      (by simp only [A,Span.visits,List.length_map,List.length_range,offset]; split <;> first | omega | split <;> omega)
      (refused_path (pc := 0x11e05e) h valid p rfl
        at_11e05e at_11e063 at_11e068 at_11e06b rfl (by decide) fail)
  have q := p.trans (scanB (r := indexed (endRegs (stage r (codeFor c))) 0x601000 0) rfl d _)
  rcases classify rd (writes b).reverse C with e | ⟨i,fail⟩
  case inr =>
    have prior : ∀ j ∈ A.visits ++ B.visits, rd (writes b).reverse j = some 0 :=
      List.forall_mem_append.mpr ⟨a,d⟩
    exact issue (k := 515+3075) (ps := spanRev 0x107000 3072 (spanRev 0x600000 512 []))
      (pre := A.visits ++ B.visits) (rest := []) h c
      (by rw [List.append_nil,List.append_assoc,eq]; rfl) prior fail
      (by simp only [spanRev,List.append_nil,List.reverse_append,A,B])
      (by simp only [A,B,Span.visits,List.length_append,List.length_map,List.length_range,offset]; split <;> first | omega | split <;> omega)
      (refused_path (pc := 0x11e06d) h valid q rfl
        at_11e06d at_11e072 at_11e077 at_11e07a rfl (by decide) fail)
  refine ⟨_,_,good_report h r c ?_⟩
  intro f hf
  change f ∈ [A,B,C] at hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact a
  · exact d
  · exact e

#print axioms report
#print axioms Bill.bound
end FormLang.Architecture.ServiceResidentWipe.Scrub
