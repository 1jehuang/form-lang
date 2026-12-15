import FormLang.Architecture.ServicePlatformInitPC
import FormLang.Architecture.ServiceLoader

/-! A pending x86 instruction read directly from a byte map. This uses the
same instruction index as XSteps. Neither the length of the procedure nor
bytes beyond the instruction are supplied to the decoder as a delimiter. -/
namespace FormLang.Architecture.ServicePlatformInitDecode
open Backend.X64 BootByteWalk ServiceLoader ServicePlatformInitPC

/-- Convert a suffix of a full procedure read into a new read starting at
its byte PC. In particular, the read can cross an aligned word boundary. -/
private theorem read {m : Bytes} {a n j : Nat} {bs tail : List UInt8}
    (cut : (block m a n).drop j = bs ++ tail) : block m (a+j) bs.length = bs := by
  apply List.ext_getElem
  · simp [block]
  intro k _ hk
  have hd : k < ((block m a n).drop j).length := by rw [cut,List.length_append]; omega
  have eq := congrArg (fun l => l[k]?) cut
  rw [getElem?_pos _ k hd, List.getElem_drop, List.getElem?_append_left hk,
    getElem?_pos _ k hk] at eq
  simpa only [block,List.getElem_ofFn,Nat.add_assoc,Option.some.injEq] using eq

structure Instruction (m : Bytes) (base : Nat) (P : List XInstr) (p : Int) (i : XInstr) : Prop where
  fetch : fetchX P p = some i
  size : 0 < blen i
  bounds : base ≤ rip base P p ∧ rip base P p + blen i ≤ base + bpos P P.length
  encoded : enc (relAt P p.toNat i) i = .ok (block m (rip base P p) (blen i))
  decoded : ∀ tail, dec (bytesOf (block m (rip base P p) (blen i)) ++ tail) =
    some (withRel (relAt P p.toNat i) i, blen i)
  successor : ∀ {x q}, next i p x = some q →
    Guest.Fetch.byteNext ((rip base P p : Int) + blen i) x (withRel (relAt P p.toNat i) i) =
      some (rip base P q : Int)

theorem instruction {m : Bytes} {base n : Nat} {P p i}
    (body : encFrom P 0 P = .ok (block m base n)) (ok : ∀ x ∈ P, XOk x)
    (f : fetchX P p = some i) : Instruction m base P p i := by
  have atPC := f
  unfold fetchX at atPC
  split at atPC <;> try contradiction
  obtain ⟨lt,eq⟩ := List.getElem?_eq_some_iff.mp atPC
  obtain ⟨len,code⟩ := encFrom_spec _ _ _ _ body
  obtain ⟨_,bs,tail,cut,e⟩ := code p.toNat lt
  simp only [Nat.zero_add,eq] at e
  have d := enc_dec (ok _ (List.mem_of_getElem? atPC)) e
  have pos : 0 < bs.length := by
    cases bs with
    | nil => have bad := d []; contradiction
    | cons => simp
  have endp : bpos P p.toNat + bs.length ≤ n := by
    have size := congrArg List.length cut
    simp only [List.length_drop,block,List.length_ofFn,List.length_append] at size
    unfold bpos
    omega
  have bytes : block m (rip base P p) bs.length = bs := read cut
  have length : bpos P P.length = n := by
    simpa only [block,List.length_ofFn,bpos,List.take_length] using len.symm
  rw [← enc_len e] at pos endp bytes
  refine ⟨f,pos,by unfold rip; omega,by rw [bytes]; exact e,?_,fun h => successor base f h⟩
  intro suffix
  rw [bytes,enc_len e]
  exact d suffix

#print axioms instruction
end FormLang.Architecture.ServicePlatformInitDecode
