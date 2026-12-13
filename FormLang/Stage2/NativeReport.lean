import FormLang.Stage2.NativeMonitor

/-! Execution of the success arm of the actual M-mode monitor. PCs are handler
word indices. As in `NativeMonitor.Steps`, assume stable code, no intervening
traps and ordinary RV64IM execution. Here `mem` is **byte** RAM for the unused
32-byte DIGITS scratch area, not the payload's word abstraction. It may start
arbitrary. Assume these physical RAM accesses succeed and do not alias code or
MMIO. The trace records issued MMIO stores in order. Seeing these characters
and powering down additionally requires a UART accepting each byte without
loss and a virt test device honoring SW 0x5555. No latency or response claim. -/
namespace FormLang.Stage2.NativeReport
open Backend.Rv64

inductive Event where
  | uart (byte : Nat)
  | test (word : Nat)

def output (n : Nat) : List Event :=
  ("\n[rv64] instret=" ++ toString n ++ "\n").toList.map (fun c => .uart c.toNat) ++ [.test 0x5555]

/-- Report subset. Basic fall-through instructions use the payload decoder and
semantics. Extra rules check exact encodings, including zero offsets on all
loads and stores. BNE is restricted to backwards displacements in range. -/
inductive Run : Nat → RSt → Nat → RSt → List Event → Prop where
  | refl {p t} : Run p t p t []
  | trans {p t q u r v xs ys} : Run p t q u xs → Run q u r v ys → Run p t r v (xs ++ ys)
  | plain {p : Nat} {t q u es w i} : handler[p]? = some w → NativeDecode.decode w = some i →
      next i p t = some (p + 1 : Int) → Run (p+1) (exec1 i t) q u es → Run p t q u es
  | rem {p t q u es} : handler[p]? = some (remu 15 8 14) → t.rd 14 ≠ 0 →
      Run (p+1) (t.set 15 (t.rd 8 % t.rd 14)) q u es → Run p t q u es
  | div {p t q u es} : handler[p]? = some (divu 8 8 14) → t.rd 14 ≠ 0 →
      Run (p+1) (t.set 8 (t.rd 8 / t.rd 14)) q u es → Run p t q u es
  | store {p t q u es} : handler[p]? = some (sb 15 13) →
      DIGITS ≤ t.rd 13 → t.rd 13 < DIGITS + 32 →
      Run (p+1) { t with mem := Isa.upd t.mem (t.rd 13) (t.rd 15 % 256) } q u es → Run p t q u es
  | load {p t q u es} : handler[p]? = some (lbu 15 13) →
      DIGITS ≤ t.rd 13 → t.rd 13 < DIGITS + 32 →
      Run (p+1) (t.set 15 (t.mem (t.rd 13) % 256)) q u es → Run p t q u es
  | uart {p t q u es a} : a < 32 → handler[p]? = some (sb a 11) → t.rd 11 = UART_PA →
      Run (p+1) t q u es → Run p t q u (.uart (t.rd a % 256) :: es)
  | branch {p k : Nat} {t q u es a b} : a < 32 → b < 32 → k ≤ 1024 → k ≤ p →
      handler[p]? = some (bne a b (-4 * k)) →
      Run (if t.rd a = t.rd b then p+1 else p-k) t q u es → Run p t q u es
  | finish {p t} : handler[p]? = some (sw 12 17) → t.rd 17 = TEST_PA →
      Run p t (p+1) t [.test (t.rd 12 % 4294967296)]

private theorem words : handler.drop 142 = NativeMonitor.successWords := by
  rw [NativeMonitor.handler_layout]; rfl

private theorem fetch {p w : Nat} (lo : 142 ≤ p)
    (h : NativeMonitor.successWords[p-142]? = some w) : handler[p]? = some w := by
  rw [← words, List.getElem?_drop, Nat.add_sub_of_le lo] at h
  exact h

private def digits (n : Nat) := (Nat.toDigits 10 n).map Char.toNat

private theorem splitDigits (n : Nat) : digits n =
    (if n / 10 = 0 then [] else digits (n / 10)) ++ [48 + n % 10] := by
  unfold digits
  split
  · rw [Nat.toDigits_of_lt_base (show n < 10 by omega), List.map_singleton,
      Nat.toNat_digitChar_of_lt_ten (by omega), Nat.mod_eq_of_lt (by omega)]; rfl
  · rw [Nat.toDigits_of_base_le (by decide) (show 10 ≤ n by omega), List.map_append,
      List.map_singleton, Nat.toNat_digitChar_of_lt_ten (by omega)]

private def Buffer (m : Nat → Nat) (p : Nat) (xs : List Nat) : Prop :=
  p + xs.length = DIGITS + 32 ∧ ∀ i d, xs[i]? = some d → m (p+i) % 256 = d

private theorem push {m p xs d} (h : Buffer m p xs) (hp : 0 < p) (hd : d < 256) :
    Buffer (Isa.upd m (p-1) d) (p-1) (d :: xs) := by
  obtain ⟨len, read⟩ := h
  refine ⟨by rw [List.length_cons]; omega, ?_⟩
  rintro (_|i) v e
  · simp at e; subst v; simp [Isa.upd,Nat.mod_eq_of_lt hd]
  · rw [show p-1+(i+1) = p+i by omega]
    simpa [Isa.upd, show p+i ≠ p-1 by omega] using read i v e

private structure Ready (t : RSt) (xs : List Nat) : Prop where
  uart : t.rd 11 = UART_PA
  stop : t.rd 16 = DIGITS + 32
  lo : DIGITS ≤ t.rd 13
  buf : Buffer t.mem (t.rd 13) xs

private theorem pop (d : Nat) (ds : List Nat) (t : RSt) (h : Ready t (d :: ds)) :
    ∃ v, Run 189 t (if ds = [] then 193 else 189) v [.uart d] ∧ Ready v ds := by
  obtain ⟨uart, stop, lo, len, read⟩ := h
  rw [List.length_cons] at len
  have hi : t.rd 13 < DIGITS + 32 := by omega
  have rd : t.mem (t.rd 13) % 256 = d := read 0 d rfl
  have small : d % 256 = d := by omega
  let v := (t.set 15 d).set 13 (t.rd 13 + 1)
  have adv : wr ((t.rd 13 : Int) + 1) = t.rd 13 + 1 := by unfold wr DIGITS RAM at *; omega
  refine ⟨v, Run.load (fetch (by decide) rfl) lo hi ?_, uart, stop, Nat.le.step lo, ?_, ?_⟩
  · rw [rd, show [Event.uart d] = [.uart (d % 256)] by rw [small]]
    refine Run.uart (a := 15) (by decide) (fetch (by decide) rfl) uart ?_
    refine Run.plain (w := 0x168693) (i := .addi 13 13 1) (fetch (by decide) rfl) rfl rfl ?_
    refine Run.branch (a := 13) (b := 16) (k := 3) (by decide) (by decide) (by decide) (by decide) (fetch (by decide) rfl) ?_
    change Run (if wr ((t.rd 13 : Int) + 1) = t.rd 16 then 193 else 189)
      ((t.set 15 d).set 13 (wr ((t.rd 13 : Int) + 1))) _ _ _
    simp only [adv,stop, show (t.rd 13 + 1 = DIGITS + 32) = (ds = []) by
      rw [← List.length_eq_zero_iff]; apply propext; omega]
    exact .refl
  · change t.rd 13 + 1 + ds.length = _; omega
  · intro i z e
    change t.mem (t.rd 13 + 1 + i) % 256 = z
    rw [show t.rd 13 + 1 + i = t.rd 13 + (i+1) by omega]
    exact read (i+1) z e

private theorem drain (d : Nat) (ds : List Nat) (t : RSt) (h : Ready t (d :: ds)) :
    ∃ u, Run 189 t 193 u ((d :: ds).map Event.uart) ∧ u.rd 11 = UART_PA := by
  induction ds generalizing d t with
  | nil => obtain ⟨v,r,b⟩ := pop d [] t h; exact ⟨v,r,b.uart⟩
  | cons e es ih =>
    obtain ⟨v,r,b⟩ := pop d (e::es) t h
    obtain ⟨u,s,a⟩ := ih e v b
    exact ⟨u, r.trans s, a⟩

private theorem extractDigit (n : Nat) (ds : List Nat) (t : RSt) (h : Ready t ds)
    (num : t.rd 8 = n) (ten : t.rd 14 = 10) (room : ds.length < 32) :
    ∃ v, Run 183 t (if n/10 = 0 then 189 else 183) v [] ∧
      Ready v ((48 + n%10)::ds) ∧ v.rd 8 = n/10 ∧ v.rd 14 = 10 := by
  obtain ⟨uart, stop, lo, buf⟩ := h
  have len := buf.1
  have left : DIGITS ≤ t.rd 13 - 1 := by omega
  have right : t.rd 13 - 1 < DIGITS + 32 := by omega
  have pos : 0 < t.rd 13 := by omega
  have dec : wr ((t.rd 13 : Int) + -1) = t.rd 13 - 1 := by unfold wr DIGITS RAM at *; omega
  have asc : wr ((↑(n%10) : Int) + 48) = 48 + n%10 := by unfold wr; omega
  have byte : (48+n%10)%256 = 48+n%10 := by omega
  let s := ((t.set 15 (n%10)).set 15 (48+n%10)).set 13 (t.rd 13 - 1)
  let v := ({ s with mem := Isa.upd t.mem (t.rd 13 - 1) (48+n%10) } : RSt).set 8 (n/10)
  refine ⟨v, ?_, ⟨uart,stop,left,push buf pos (by omega)⟩, rfl, ten⟩
  refine Run.rem (fetch (by decide) rfl) (by omega) ?_
  rw [num, ten]
  refine Run.plain (w := 0x3078793) (i := .addi 15 15 48) (fetch (by decide) rfl) rfl rfl ?_
  refine Run.plain (w := 0xfff68693) (i := .addi 13 13 (-1)) (fetch (by decide) rfl) rfl rfl ?_
  change Run 186 (((t.set 15 (n%10)).set 15 (wr ((↑(n%10) : Int) + 48))).set 13
    (wr ((t.rd 13 : Int) + -1))) _ _ _
  rw [asc,dec]
  refine Run.store (fetch (by decide) rfl) left right ?_
  refine Run.div (fetch (by decide) rfl) (show t.rd 14 ≠ 0 by omega) ?_
  change Run 188 (({ s with mem := Isa.upd t.mem (t.rd 13 - 1) ((48+n%10)%256) } : RSt).set 8
    (t.rd 8 / t.rd 14)) _ _ _
  rw [byte,num,ten]
  exact Run.branch (a := 8) (b := 0) (k := 5) (by decide) (by decide) (by decide) (by decide) (fetch (by decide) rfl) .refl

private theorem convert (n : Nat) (ds : List Nat) (t : RSt) (h : Ready t ds)
    (num : t.rd 8 = n) (ten : t.rd 14 = 10) (room : (digits n).length + ds.length ≤ 32) :
    ∃ u, Run 183 t 193 u ((digits n ++ ds).map Event.uart) ∧ u.rd 11 = UART_PA := by
  induction n using Nat.strongRecOn generalizing ds t with
  | ind n ih =>
    rw [splitDigits, List.append_assoc, List.singleton_append]
    rw [splitDigits, List.length_append, List.length_singleton] at room
    obtain ⟨v,run,buf,q,c⟩ := extractDigit n ds t h num ten (by omega)
    by_cases e : n/10 = 0
    · rw [ite_eq_left e] at run ⊢
      obtain ⟨u,r,a⟩ := drain _ _ v buf
      exact ⟨u,run.trans r,a⟩
    · rw [ite_eq_right e] at room run ⊢
      obtain ⟨u,r,a⟩ := ih (n/10) (by omega) _ v buf q c (by rw [List.length_cons]; omega)
      exact ⟨u,run.trans r,a⟩

private theorem setup (t : RSt) (uart : t.rd 11 = UART_PA) :
    ∃ v, Run 174 t 183 v [] ∧ Ready v [] ∧ v.rd 8 = t.rd 8 ∧ v.rd 14 = 10 := by
  let a := (((t.set 13 524288).set 13 524528).set 13 DIGITS).set 13 (DIGITS+32)
  let b := (((a.set 16 524288).set 16 524528).set 16 DIGITS).set 16 (DIGITS+32)
  refine ⟨b.set 14 10, ?run, ?ready⟩
  case run =>
    refine Run.plain (w := 0x806b7) (i := .lui 13 128) (fetch (by decide) rfl) rfl rfl ?_
    refine Run.plain (w := 0xf06869b) (i := .addiw 13 13 240) (fetch (by decide) rfl) rfl rfl ?_
    refine Run.plain (w := 0xc69693) (i := .slli 13 13 12) (fetch (by decide) rfl) rfl rfl ?_
    refine Run.plain (w := 0x2068693) (i := .addi 13 13 32) (fetch (by decide) rfl) rfl rfl ?_
    simp (disch := decide) only [exec1, set_rd_self]
    change Run 178 a _ _ _
    refine Run.plain (w := 0x80837) (i := .lui 16 128) (fetch (by decide) rfl) rfl rfl ?_
    refine Run.plain (w := 0xf08081b) (i := .addiw 16 16 240) (fetch (by decide) rfl) rfl rfl ?_
    refine Run.plain (w := 0xc81813) (i := .slli 16 16 12) (fetch (by decide) rfl) rfl rfl ?_
    refine Run.plain (w := 0x2080813) (i := .addi 16 16 32) (fetch (by decide) rfl) rfl rfl ?_
    simp (disch := decide) only [exec1, set_rd_self]
    change Run 182 b _ _ _
    exact Run.plain (w := 0xa00713) (i := .addi 14 0 10) (fetch (by decide) rfl) rfl rfl .refl
  case ready => exact ⟨⟨uart,rfl,Nat.le_add_right DIGITS 32,rfl,by simp⟩,rfl,rfl⟩

private def putWords (xs : List Nat) :=
  xs.flatMap fun (c : Nat) => [(RInstr.addi 12 0 c).encode, sb 12 11]

private theorem put (xs : List Nat) (p : Nat) (t : RSt) (tail : List Nat)
    (code : handler.drop p = putWords xs ++ tail) (small : ∀ c ∈ xs, c < 256)
    (uart : t.rd 11 = UART_PA) :
    ∃ v, Run p t (p+2*xs.length) v (xs.map Event.uart) ∧ v.rd 11 = UART_PA ∧ v.rd 8 = t.rd 8 := by
  induction xs generalizing p t with
  | nil => exact ⟨t,.refl,uart,rfl⟩
  | cons c cs ih =>
    have hc := small c (by simp)
    obtain ⟨v,r,a,b⟩ := ih (p+2) (t.set 12 c) (by rw [← List.drop_drop,code]; rfl)
      (fun x h => small x (by simp [h])) uart
    rw [List.length_cons,show p+2*(cs.length+1) = p+2+2*cs.length by omega,List.map_cons]
    have first : handler[p]? = some (RInstr.addi 12 0 c).encode := by
      change handler[p+0]? = _; rw [← List.getElem?_drop,code]; rfl
    have second : handler[p+1]? = some (sb 12 11) := by rw [← List.getElem?_drop,code]; rfl
    refine ⟨v,Run.plain first (NativeDecode.decode_encode ?_) rfl ?_,a,b⟩
    · simp [NativeDecode.Encodable]; omega
    · change Run _ (t.set 12 (wr (0 + (c : Int)))) _ _ _
      rw [Int.zero_add, wr_nat (by omega),show Event.uart c = Event.uart (c%256) by rw [Nat.mod_eq_of_lt hc]]
      exact Run.uart (a := 12) (by decide) second uart r

private theorem shutdown (t : RSt) : ∃ u, Run 195 t 199 u [.test 0x5555] := by
  refine ⟨((t.set 17 TEST_PA).set 12 0x5000).set 12 0x5555, ?run⟩
  case run =>
    refine Run.plain (w := 0x1008b7) (i := .lui 17 256) (fetch (by decide) rfl) rfl rfl ?_
    refine Run.plain (w := 0x5637) (i := .lui 12 5) (fetch (by decide) rfl) rfl rfl ?_
    refine Run.plain (w := 0x5556061b) (i := .addiw 12 12 1365) (fetch (by decide) rfl) rfl rfl ?_
    simp (disch := decide) only [exec1, set_rd_self]
    change Run 198 (((t.set 17 TEST_PA).set 12 0x5000).set 12 0x5555) _ _ _
    exact Run.finish (p := 198) (t := ((t.set 17 TEST_PA).set 12 0x5000).set 12 0x5555) (fetch (by decide) rfl) rfl

private def header := "\n[rv64] instret=".toList.map Char.toNat

/-- The actual report executes through the SW at index 198. The resulting PC
is the spin instruction if the device does not immediately stop the hart. -/
theorem success (t : RSt) (uart : t.rd 11 = UART_PA) (bound : t.rd 8 < W) :
    ∃ u, Run 142 t 199 u (output (t.rd 8)) := by
  obtain ⟨s,r,a,b⟩ := put header 142 t (NativeMonitor.successWords.drop 32)
    (by rw [words]; rfl) (by decide) uart
  obtain ⟨v,init,ready,num,ten⟩ := setup s a
  have room : (digits (t.rd 8)).length + [].length (α := Nat) ≤ 32 := by
    rw [List.length_nil,Nat.add_zero,digits,List.length_map]
    exact (Nat.length_toDigits_le_iff (by decide) (by decide)).2 (Nat.lt_trans bound (by decide))
  obtain ⟨w,print,addr⟩ := convert (t.rd 8) [] v ready (num.trans b) ten room
  obtain ⟨z,newline,_,_⟩ := put [10] 193 w (NativeMonitor.successWords.drop 53)
    (by change handler.drop (142+51) = _; rw [← List.drop_drop,words]; rfl) (by decide) addr
  obtain ⟨u,done⟩ := shutdown z
  refine ⟨u, ?_⟩
  have trace := r.trans (init.trans (print.trans (newline.trans done)))
  simp only [output,header,digits,String.toList_append,List.map_append,List.map_map,
    Function.comp_def,Nat.toString_eq_repr,Nat.toList_repr,List.append_assoc,List.nil_append,
    List.append_nil] at trace ⊢
  exact trace

/-- Compose CSR sampling and dispatch with the report, for every initial
register file, arbitrary scratch bytes and even wrapping counter deltas. -/
theorem handler_success (csr : Nat → Nat) (t : RSt) (cause : csr 0x342 = 9) :
    ∃ s u, NativeMonitor.Steps handler csr 0 t 142 s 7 ∧
      Run 142 s 199 u (output (wr ((csr 0xb02 : Int) - csr 0x340))) := by
  obtain ⟨s,pre,num,uart,_⟩ := NativeMonitor.handler_dispatch csr t
  rw [ite_eq_left cause] at pre
  obtain ⟨u,run⟩ := success s uart (by rw [num]; unfold wr; omega)
  exact ⟨s,u,pre,num ▸ run⟩

end FormLang.Stage2.NativeReport
