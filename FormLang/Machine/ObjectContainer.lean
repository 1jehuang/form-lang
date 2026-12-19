import FormLang.Machine.ObjectElf

namespace FormLang.Machine.ObjectContainer
open Backend.X64 ObjectElf

private theorem field (p q : List UInt8) (n : Nat) (h : n < 256^8) :
    word64 (p ++ (le n 8 ++ q)).toArray p.length = n := by
  let f := fun i => ((p ++ (le n 8 ++ q)).toArray[p.length + i]?.getD 0).toNat
  have e : (List.range 8).map f = (le n 8).map UInt8.toNat := by
    apply List.ext_getElem
    · simp [le_len]
    intro i hi _
    simp at hi
    simp [f, List.getElem?_append_right, List.getElem?_append_left (show i < (le n 8).length by simpa [le_len]), List.getElem?_eq_getElem (show i < (le n 8).length by simpa [le_len])]
  calc
    _ = leN ((List.range 8).map f) := by rfl
    _ = n := by rw [e, leN_le, Nat.mod_eq_of_lt h]

private theorem bytes (b : ByteArray) : b.toList = b.data.toList := by
  suffices ∀ i acc, ByteArray.toList.loop b i acc = acc.reverse ++ b.data.toList.drop i by
    simpa [ByteArray.toList] using this 0 []
  intro i acc
  induction i, acc using ByteArray.toList.loop.induct b with
  | case1 i acc h ih =>
    rw [ByteArray.toList.loop.eq_def, ite_eq_left h, ih, List.reverse_cons, List.append_assoc,
      List.drop_eq_getElem_cons (show i < b.data.toList.length by simpa using (show i < b.data.size from h))]
    simp [ByteArray.get!]
    exact getElem!_pos b.data i (show i < b.data.size from h)
  | case2 i acc h =>
    rw [ByteArray.toList.loop.eq_def, ite_eq_right h, List.drop_eq_nil_of_le (by simpa using (show b.data.size ≤ i from Nat.le_of_not_lt h)), List.append_nil]

private theorem layout (hdr body shs : List UInt8) (text : Array UInt8)
    (hs : hdr.length = 64)
    (hd : ∃ p q, hdr = p ++ (le (64 + body.length) 8 ++ q) ∧ p.length = 40)
    (bd : ∃ q, body = text.toList ++ q)
    (ss : ∃ p q, shs = p ++ (le text.size 8 ++ q) ∧ p.length = 96)
    (hb : 64 + body.length < 256^8) (ht : text.size < 256^8) :
    textSize ⟨(hdr ++ body ++ shs).toArray⟩ = text.size ∧
    64 + text.size ≤ (hdr ++ body ++ shs).toArray.size ∧
    (hdr ++ body ++ shs).toArray.extract 64 (64 + text.size) = text := by
  refine ⟨?_, ?_⟩
  · obtain ⟨p,q,e,h⟩ := hd
    have a : word64 (hdr ++ body ++ shs).toArray 40 = 64 + body.length := by
      rw [e, ← h]
      simp only [List.append_assoc]
      exact field _ _ _ hb
    obtain ⟨u,v,d,k⟩ := ss
    unfold textSize
    change word64 _ (word64 (hdr ++ body ++ shs).toArray 40 + 64 + 32) = _
    rw [a,d, ← List.append_assoc (hdr ++ body) u,
      show 64 + body.length + 64 + 32 = (hdr ++ body ++ u).length by simp [hs,k,Nat.add_assoc]]
    exact field _ _ _ ht
  · obtain ⟨q,rfl⟩ := bd
    constructor
    · simp only [List.size_toArray,List.length_append,Array.length_toList]; omega
    · apply Array.toList_inj.mp
      simp only [Array.toList_extract,List.extract,List.append_assoc]
      rw [List.drop_append_of_le_length (by omega : 64 ≤ hdr.length)]
      simp [List.drop_eq_nil_of_le (show hdr.length ≤ 64 by omega)]

private theorem extend {xs : List UInt8} {n k : Nat} (ys : List UInt8)
    (h : ∃ p q, xs = p ++ (le n 8 ++ q) ∧ p.length = k) :
    ∃ p q, xs ++ ys = p ++ (le n 8 ++ q) ∧ p.length = k := by
  obtain ⟨p,q,rfl,hp⟩ := h
  exact ⟨p,q ++ ys,by simp only [List.append_assoc],hp⟩

private theorem lastField (p : List UInt8) (n k : Nat) (h : p.length = k) :
    ∃ a b, p ++ le n 8 = a ++ (le n 8 ++ b) ∧ a.length = k :=
  ⟨p,[],by rw [List.append_nil],h⟩

theorem emitted {s : String} {text : Array UInt8} (sn : s.toUTF8.size ≤ 255)
    (sz : text.size ≤ 1500000) : read s (Backend.X64.elfObj s ⟨text⟩) = some text := by
  let o := elfObj s ⟨text⟩
  suffices textSize o = text.size ∧ 64 + text.size ≤ o.data.size ∧
      o.data.extract 64 (64 + text.size) = text by
    obtain ⟨a,b,c⟩ := this
    change read s o = _
    simp [ObjectElf.read, a, show 64 + text.size ≤ o.size from b, c, sz, show elfObj s ⟨text⟩ = o from rfl]
  unfold o elfObj
  dsimp only
  apply layout
  · simp only [List.length_append,le_len]; rfl
  · iterate 7 apply extend
    apply lastField
    rfl
  · simp only [pad8, bytes, List.append_assoc]
    exact ⟨_,rfl⟩
  · iterate 6 apply extend
    unfold shdr
    iterate 9 rw [← List.append_assoc]
    iterate 4 apply extend
    apply lastField
    rfl
  · simp only [pad8,bytes,List.length_append,List.length_replicate,Array.length_toList,le_len,
      List.length_cons,List.length_nil, show exSec [] = [] from rfl, show exRela [] = [] from rfl]
    change s.toUTF8.data.size ≤ 255 at sn
    have names : (List.flatMap (fun (s : String) => s.toUTF8.data.toList ++ [0])
        ["", ".text", "__ex_table", ".rela__ex_table", ".symtab", ".strtab", ".shstrtab", ".note.GNU-stack"]).length ≤ 128 := by decide
    omega
  · omega
end FormLang.Machine.ObjectContainer
