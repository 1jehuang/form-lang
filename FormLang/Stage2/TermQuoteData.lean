import FormLang.Backend.Rv64

/-!
The snapshot loops in `bootstrap/parse.form`. Lists are the counted spans
after the NUL, not pointers. The extra image word bound expresses that the
guest cells are unsigned RV64 words. Only spans required by a quote are read.
-/
namespace FormLang.Stage2.TermQuote

abbrev ImageOK (ws : List Nat) : Prop :=
  0 < ws.length ∧ ws.length ≤ 524288 ∧ ws.length % 4 = 0 ∧ ∀ w ∈ ws, w < 2^64

abbrev SourceOK (bs : List Nat) : Prop :=
  0 < bs.length ∧ bs.length ≤ 131072 ∧ ∀ b ∈ bs, 0 < b ∧ b ≤ 255

abbrev PayloadOK (ws : List Nat) : Prop :=
  0 < ws.length ∧ ws.length ≤ 241664 ∧ ∀ w ∈ ws, w < 2^32

private def collect : List Nat → List (List Nat) → List (List Nat)
  | a :: b :: c :: d :: ws, acc => collect ws ([a,b,c,d] :: acc)
  | _, acc => acc.reverse

def imageRows (ws : List Nat) := collect ws []

def byteRows (bs : List Nat) := bs.map fun b => [b]

private theorem collect_acc (ws : List Nat) (acc : List (List Nat)) :
    collect ws acc = acc.reverse ++ collect ws [] := by
  match ws with
  | a :: b :: c :: d :: ws =>
    rw [collect, collect, collect_acc ws ([a,b,c,d] :: acc), collect_acc ws [[a,b,c,d]]]
    simp [List.reverse_cons, List.append_assoc]
  | [] | [_] | [_,_] | [_,_,_] => simp [collect]

theorem imageRows_cons (a b c d : Nat) (ws : List Nat) :
    imageRows (a :: b :: c :: d :: ws) = [a,b,c,d] :: imageRows ws := by
  rw [imageRows, collect, collect_acc]
  rfl

theorem imageRows_exact {ws : List Nat} (whole : ws.length % 4 = 0) :
    (imageRows ws).flatten = ws ∧ ∀ row ∈ imageRows ws, row.length = 4 := by
  generalize e : ws.length / 4 = n
  induction n generalizing ws with
  | zero =>
    have nil := List.length_eq_zero_iff.mp (show ws.length = 0 by omega)
    subst ws
    exact ⟨rfl, by simp [imageRows, collect]⟩
  | succ n ih =>
    match ws with
    | [] | [_] | [_,_] | [_,_,_] => simp only [List.length_cons, List.length_nil] at e; omega
    | a :: b :: c :: d :: ws =>
      simp only [List.length_cons] at whole e
      obtain ⟨flat, sizes⟩ := ih (ws := ws) (by omega) (by omega)
      simpa [imageRows_cons, flat] using sizes

theorem byteRows_exact (bs : List Nat) :
    (byteRows bs).flatten = bs ∧ ∀ row ∈ byteRows bs, row.length = 1 := by
  unfold byteRows
  induction bs <;> simp_all

/-- The emitted variables are in *low* bit order, with no variables for zero. -/
def significant (w : Nat) : Nat := if w = 0 then 0 else w.log2 + 1

def bits (w : Nat) : List Bool := (List.range (significant w)).map w.testBit

theorem bits_length (w : Nat) : (bits w).length = significant w := by simp [bits]

theorem significant_le {w n : Nat} (fits : w < 2^n) : significant w ≤ n := by
  unfold significant
  split
  · exact Nat.zero_le _
  · exact (Nat.log2_lt ‹_›).mpr fits

theorem bits_cons {w : Nat} (nz : w ≠ 0) :
    bits w = w.testBit 0 :: bits (w / 2) := by
  have len : significant w = significant (w / 2) + 1 := by
    simp only [significant, ite_eq_right nz, Nat.log2_def w]
    split <;> split <;> omega
  simp [bits, len, List.range_succ_eq_map, Function.comp_def, Nat.testBit_succ]

/-! `read_bit` and `bit` both consume high bits by repeated doubling. For
64-bit fields the high case is just wrapping addition. The 32-bit unpacker
subtracts the high bit explicitly. The two accumulators differ: one builds
a byte, the other pushes only from the first set bit onto a reverse stack. -/

private def scan (high : Nat) (push : α → Bool → α) : Nat → Nat → α → Nat × α
  | 0, v, a => (v, a)
  | n+1, v, a =>
    if v < high then scan high push n (v+v) (push a false)
    else scan high push n ((v-high)+(v-high)) (push a true)

private theorem scan_exact (high : Nat) (push : α → Bool → α) (repr : Nat → α)
    (zero : ∀ k, push (repr k) false = repr (k+k))
    (one : ∀ k, push (repr k) true = repr (k+k+1))
    (n v k : Nat) (fit : v < 2*high) :
    ∃ r out, scan high push n v (repr k) = (r, repr out) ∧ r < 2*high ∧
      2*high*out + r = (2*high*k + v) * 2^n := by
  induction n generalizing v k with
  | zero => exact ⟨v,k,rfl,fit,by simp⟩
  | succ n ih =>
    rw [scan, Nat.pow_succ', ← Nat.mul_assoc]
    split
    · rw [zero]
      obtain ⟨r,out,eq,lt,val⟩ := ih (v+v) (k+k) (by omega)
      refine ⟨r,out,eq,lt,?_⟩
      rw [val, Nat.mul_add (2*high)]
      exact congrArg (· * 2^n) (by omega)
    · rw [one]
      obtain ⟨r,out,eq,lt,val⟩ := ih ((v-high)+(v-high)) (k+k+1) (by omega)
      refine ⟨r,out,eq,lt,?_⟩
      rw [val, Nat.mul_add (2*high), Nat.mul_add (2*high), Nat.mul_one]
      exact congrArg (· * 2^n) (by omega)

private def pushBit (acc : List Bool) (b : Bool) :=
  if b || !acc.isEmpty then b :: acc else acc

theorem double64 {v : Nat} (fits : v < 2^64) :
    (v+v) % 2^64 = if v < 2^63 then v+v else (v-2^63)+(v-2^63) := by
  split <;> omega

private def bitLoop : Nat → Nat → List Bool → List Bool
  | 0, _, stack => stack
  | key+1, val, stack =>
    bitLoop key ((val+val) % 2^64) (pushBit stack (decide (val ≥ 2^63)))

private theorem bitLoop_exact (key val : Nat) (stack : List Bool) (fits : val < 2^64) :
    bitLoop key val stack = (scan (2^63) pushBit key val stack).2 := by
  induction key generalizing val stack with
  | zero => rfl
  | succ n ih =>
    rw [bitLoop, ih _ _ (Nat.mod_lt _ (by decide)), scan, double64 fits]
    by_cases lt : val < 2^63
    · simp only [ite_eq_left lt, decide_eq_false (Nat.not_le.mpr lt)]
    · simp only [ite_eq_right lt, decide_eq_true (Nat.le_of_not_lt lt)]

def scanWord (w : Nat) := bitLoop 64 w []

theorem scanWord_eq {w : Nat} (fits : w < 2^64) : scanWord w = bits w := by
  have zero (k : Nat) : pushBit (bits k) false = bits (k+k) := by
    by_cases hz : k = 0
    · subst k; rfl
    rw [bits_cons (w := k+k) (by omega), bits_cons hz]
    rw [show (k+k)/2 = k by omega, bits_cons hz]
    simp [pushBit, Nat.testBit_zero, show (k+k) % 2 = 0 by omega]
  have one (k : Nat) : pushBit (bits k) true = bits (k+k+1) := by
    rw [bits_cons (w := k+k+1) (by omega), show (k+k+1)/2 = k by omega]
    simp [pushBit, Nat.testBit_zero, show (k+k+1) % 2 = 1 by omega]
  obtain ⟨r,out,eq,lt,val⟩ := scan_exact (2^63) pushBit bits zero one 64 w 0 fits
  change scan (2^63) pushBit 64 w [] = _ at eq
  rw [scanWord, bitLoop_exact _ _ _ fits, eq, show out = w by omega]

theorem scanWord_bit {w i : Nat} (fits : w < 2^64) (hi : i < significant w) :
    (scanWord w)[i]? = some (w.testBit i) := by
  simp [scanWord_eq fits, bits, hi]

private def addBit (k : Nat) (b : Bool) := k+k+b.toNat

private def octet (w : Nat) := scan (2^31) addBit 8 w 0

private theorem octet_exact {w r b : Nat} (fits : w < 2^32) (eq : octet w = (r,b)) :
    r < 2^32 ∧ 2^32*b + r = w * 256 := by
  obtain ⟨v,k,hit,lt,val⟩ := scan_exact (2^31) addBit id (fun _ => rfl) (fun _ => rfl) 8 w 0 fits
  change octet w = (v,k) at hit
  rw [eq] at hit
  cases hit
  exact ⟨lt, by simpa using val⟩

/-- Four octets consumed high first, stored into descending slots. -/
def unpackWord (w : Nat) : List Nat :=
  let (v,c3) := octet w
  let (u,c2) := octet v
  let (t,c1) := octet u
  let (_,c0) := octet t
  [c0,c1,c2,c3]

theorem unpackWord_eq {w : Nat} (fits : w < 2^32) :
    unpackWord w = [w%256, w/256%256, w/65536%256, w/16777216%256] := by
  unfold unpackWord
  rcases h3 : octet w with ⟨v,c3⟩
  rcases h2 : octet v with ⟨u,c2⟩
  rcases h1 : octet u with ⟨t,c1⟩
  rcases h0 : octet t with ⟨r,c0⟩
  obtain ⟨lv,e3⟩ := octet_exact fits h3
  have top : c3 = w / 16777216 % 256 := by omega
  obtain ⟨lu,e2⟩ := octet_exact lv h2
  have second : c2 = w / 65536 % 256 := by clear top; omega
  obtain ⟨lt,e1⟩ := octet_exact lu h1
  have third : c1 = w / 256 % 256 := by clear top second; omega
  obtain ⟨lr,e0⟩ := octet_exact lt h0
  have low : c0 = w % 256 := by clear top second third; omega
  simp [h2,h1,h0,low,third,second,top]

theorem unpackWord_value {w : Nat} (fits : w < 2^32) :
    (unpackWord w).foldr (fun b acc => b + 256*acc) 0 = w := by
  rw [unpackWord_eq fits]
  simp only [List.foldr_cons, List.foldr_nil]
  omega

/-- Use the same little-endian bytes as the actual RV64 backend. -/
def payloadBytes (ws : List Nat) : List Nat :=
  (ws.flatMap (Backend.Rv64.le · 4)).map UInt8.toNat

theorem payloadBytes_exact {ws : List Nat} (fits : ∀ w ∈ ws, w < 2^32) :
    payloadBytes ws = ws.flatMap unpackWord := by
  rw [payloadBytes, List.map_flatMap]
  rw [List.flatMap_def, List.flatMap_def]
  apply congrArg List.flatten
  apply List.map_eq_map_iff.mpr
  intro w mem
  rw [unpackWord_eq (fits w mem), Backend.Rv64.le, show List.range 4 = [0,1,2,3] by rfl]
  simp [Nat.shiftRight_eq_div_pow]

theorem payloadBytes_length (ws : List Nat) : (payloadBytes ws).length = 4 * ws.length := by
  simp [payloadBytes, List.length_flatMap, Backend.Rv64.le, List.map_const', Nat.mul_comm]

end FormLang.Stage2.TermQuote
