import FormLang.Stage2.HostedFileContract
import FormLang.Stage2.HostPortAction

/-! Subword transfers on the actual caller RAM. Restrict the checked
translation of one host word in virtual byte order. No physical contiguity
is needed, and only the store uses nonaliasing within that word. -/
namespace FormLang.Stage2.HostPort.Pack
open Hardware MemoryAccess
open LinuxSeed (hostWords)
open SimdGuest.Host (lower)

private theorem resolve_field {e : Env} {access : Access} {a n j k : Nat} {ps : List Nat}
    (whole : resolve e access a n = .ok ps) (start : j < n) (fits : k ≤ n-j) :
    ∃ lo mid hi, ps = lo ++ (mid ++ hi) ∧ lo.length = j ∧ mid.length = k ∧
      resolve e access (a+j) k = .ok mid := by
  obtain ⟨len,checked⟩ := (resolve_ok_iff ..).mp whole
  have size : ((ps.drop j).take k).length = k := by
    rw [List.length_take,List.length_drop,len,Nat.min_eq_left fits]
  refine ⟨ps.take j,(ps.drop j).take k,(ps.drop j).drop k,?_,?_,size,?_⟩
  · rw [List.take_append_drop,List.take_append_drop]
  · rw [List.length_take,len,Nat.min_eq_left (Nat.le_of_lt start)]
  · refine (resolve_ok_iff ..).mpr ⟨size,?_⟩
    intro t ht
    rw [Nat.add_assoc,List.getElem_take,List.getElem_drop]
    exact checked (j+t) (by omega)

private theorem decode_away (m : Ram) (v : Nat) {xs mid : List Nat}
    (apart : ∀ p ∈ xs, p ∉ mid) : decode (encode m v mid) xs = decode m xs := by
  induction xs with
  | nil => rfl
  | cons p ps ih =>
    rw [List.forall_mem_cons] at apart
    rw [decode,decode,encode_frame _ _ _ _ apart.1,ih apart.2]

private theorem decode_append (m : Ram) (xs ys : List Nat) :
    decode m (xs ++ ys) = decode m xs + 256^xs.length * decode m ys := by
  induction xs with
  | nil => simp [decode]
  | cons p ps ih =>
    rw [List.cons_append,decode,ih,decode,List.length_cons,Nat.pow_succ',
      Nat.mul_add,← Nat.mul_assoc,← Nat.add_assoc]

private theorem decode_bound (m : Ram) (ps : List Nat) : decode m ps < 256^ps.length := by
  induction ps with
  | nil => exact Nat.zero_lt_succ 0
  | cons p ps ih =>
    rw [decode,List.length_cons,Nat.pow_succ']
    have := (m p).toNat_lt
    omega

private theorem getB_decode (m : Ram) (lo mid hi : List Nat) :
    Isa.getB (decode m (lo ++ (mid ++ hi))) lo.length mid.length = decode m mid := by
  rw [Isa.getB,decode_append,decode_append,Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide)),
    Nat.div_eq_of_lt (decode_bound m lo),Nat.zero_add,Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt (decode_bound m mid)]

private theorem putB_decode (m : Ram) (v : Nat) {lo mid hi : List Nat}
    (distinct : (lo ++ (mid ++ hi)).Nodup) :
    decode (encode m v mid) (lo ++ (mid ++ hi)) =
      Isa.putB (decode m (lo ++ (mid ++ hi))) lo.length mid.length v := by
  obtain ⟨_,rest,left⟩ := List.nodup_append.mp distinct
  obtain ⟨unique,_,right⟩ := List.nodup_append.mp rest
  have low : ∀ p ∈ lo, p ∉ mid :=
    fun p hp mem => left p hp p (List.mem_append.mpr (.inl mem)) rfl
  have high : ∀ p ∈ hi, p ∉ mid := fun p hp mem => right p mem p hp rfl
  rw [Isa.putB,getB_decode]
  simp only [decode_append]
  rw [decode_away m v low,decode_away m v high,YmmMemory.decode_encode _ _ _ unique,
    Nat.mul_add,Nat.mul_add,Nat.mul_comm (decode m mid),Nat.mul_comm (v % 256^mid.length)]
  omega

/-- The checked virtual subrange reads exactly the corresponding host-word digits. -/
theorem load_field (w : Window) (m : Ram) {i j k : Nat}
    (hi : i < hostWords) (lane : j+k ≤ 8) (pos : 0 < k) :
    MemoryAccess.load w.env m (lower i+j) k = .ok (Isa.getB (w.word m (lower i)) j k) := by
  obtain ⟨lo,mid,high,parts,offset,width,read⟩ :=
    resolve_field (fullRead w hi) (show j < 8 by omega) (show k ≤ 8-j by omega)
  rw [MemoryAccess.load,read,LinuxExec.Window.word,parts,← offset,← width,getB_decode]
  rfl

/-- The actual store updates just the selected field and frames every physical
byte outside the mapped host word, whatever the rest of the RAM contains. -/
theorem store_field (w : Window) (m : Ram) {i j k : Nat}
    (hi : i < hostWords) (lane : j+k ≤ 8) (pos : 0 < k) (v : Nat) :
    ∃ m', MemoryAccess.store w.env m (lower i+j) k v = .ok m' ∧
      w.word m' (lower i) = Isa.putB (w.word m (lower i)) j k v ∧
      ∀ p, p ∉ w.ps (lower i) → m' p = m p := by
  obtain ⟨lo,mid,high,parts,offset,width,write⟩ :=
    resolve_field (fullWrite w hi) (show j < 8 by omega) (show k ≤ 8-j by omega)
  refine ⟨encode m v mid,?_,?_,?_⟩
  · rw [MemoryAccess.store,write]; rfl
  · have distinct := fullDistinct w hi
    rw [parts] at distinct
    unfold LinuxExec.Window.word
    rw [parts,← offset,← width,putB_decode m v distinct]
  · intro p outside
    rw [parts] at outside
    exact encode_frame _ _ _ _ (fun mem => outside (List.mem_append.mpr
      (.inr (List.mem_append.mpr (.inl mem)))))

end FormLang.Stage2.HostPort.Pack
