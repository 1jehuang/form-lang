import FormLang.Backend.X64Bitset

/-! Exact instruction count for the emitted guest on bounded bit vectors.
The metric is XSteps from entry to the RET instruction, excluding RET itself,
wrapper, and reset. It makes no claim about cycles or hardware timing. -/
namespace FormLang.Backend.X64.Guest
open Isa Sys KInvoke KService KBitset PairedService

-- A suffix certificate checks just the control path and its lowering weights.
-- No separate proof of safety is needed: we match it against an actual SRun.
private inductive Walk : Int → MSt → Nat → Prop where
  | done {s} : Walk 36 s 0
  | step {pc s i pc' s' c k} : fetch guestCode pc = some i →
      stepI i pc s = (pc',s',c) → Walk pc' s' k → Walk pc s (k + xLen i)

private theorem Walk.exact {pc s k} (w : Walk pc s k) {E t c n}
    (r : SRun guestCode E pc s guestCode.length t c n) : n = k := by
  induction w generalizing c n with
  | done =>
    change SRun guestCode E 36 _ 36 _ _ _ at r
    cases r with
    | refl => rfl
    | step hf => rw [show fetch guestCode 36 = none by rfl] at hf; contradiction
  | step hf he _ ih =>
    cases r with
    | refl => rw [fetch_end] at hf; contradiction
    | step hf' he' _ tail =>
      rw [hf] at hf'; cases hf'
      rw [he] at he'; cases he'
      rw [ih tail,Nat.add_comm]

private theorem basic {pc s k} (b : Basic) (hf : fetch guestCode pc = some (.basic b))
    (w : Walk (pc+1) (execB b s) k) : Walk pc s (k + xLen (.basic b)) := .step hf rfl w

private theorem taken {pc s k} (r : Nat) (d : Int) (hf : fetch guestCode pc = some (.bz r d))
    (z : s.regs r = 0) (w : Walk (pc+d) s k) : Walk pc s (k+2) :=
  .step (c := brC) hf (by simp [stepI,z]) w

private theorem next {pc s k} (r : Nat) (d : Int) (hf : fetch guestCode pc = some (.bz r d))
    (nz : s.regs r ≠ 0) (w : Walk (pc+1) s k) : Walk pc s (k+2) :=
  .step (c := brC) hf (by simp [stepI,nz]) w

private theorem jump {pc s k} (d : Int) (hf : fetch guestCode pc = some (.jmp d))
    (w : Walk (pc+d) s k) : Walk pc s (k+1) := .step hf rfl w

private structure Ready (s : MSt) (a p n : Nat) : Prop where
  acc : s.regs 5 = a
  ptr : s.regs 1 = p
  len : s.regs 2 = n
  gas : s.regs 3 = n
  one : s.regs 16 = 1
  top : s.regs 17 = 255

private theorem zeroBit {s a p n k} (h : Ready s a p n) (op : s.regs 18 = 0)
    (tail : ∀ u : MSt, Ready u a p n → u.mem = s.mem → Walk 5 u k) : Walk 11 s (k+4) :=
  taken 18 20 rfl op (jump 4 rfl (jump (-30) rfl (tail s h rfl)))

private theorem oneBit {s a p n k} (h : Ready s a p n) (op : s.regs 18 = 1) (room : a < 255)
    (tail : ∀ u : MSt, Ready u (a+1) p n → u.mem = s.mem → Walk 5 u k) : Walk 11 s (k+21) := by
  refine next 18 20 rfl (by omega) (basic (.sub 18 18 16) rfl (taken 18 12 rfl ?_
    (basic (.sub 19 17 5) rfl (next 19 3 rfl ?_ (basic (.add 5 5 16) rfl
      (jump 2 rfl (jump 1 rfl (jump 4 rfl (jump (-30) rfl (tail _ ?_ rfl))))))))))
  · simp [execB,upd,h.one,op]
  · simp [execB,upd,h.top,h.acc]; omega
  · constructor <;> simp [execB,upd,h.one,h.acc,h.ptr,h.len,h.gas,h.top]

-- The length and gas tests, load, cursor bump and two decrements cost 17.
private theorem readBit {s a p n k} (h : Ready s a p (n+1))
    (tail : ∀ u : MSt, Ready u a (p+1) n → u.mem = s.mem → u.regs 18 = s.mem p →
      Walk 11 u k) : Walk 5 s (k+17) := by
  refine next 2 31 rfl (by rw [h.len]; omega) (next 3 26 rfl (by rw [h.gas]; omega)
    (basic (.ld 18 1) rfl (basic (.add 1 1 16) rfl (basic (.sub 2 2 16) rfl
    (basic (.sub 3 3 16) rfl (tail _ ?_ rfl ?_))))))
  · constructor <;> simp [execB,upd,h.one,h.acc,h.ptr,h.len,h.gas,h.top]
  · simp [execB,upd,h.ptr]

private theorem loop (bits : List Bool) {s a p} (h : Ready s a p bits.length)
    (fits : a + bits.length < 256)
    (data : ∀ i, i < bits.length → s.mem (p+i) = loadCode (encode bits) i) :
    Walk 5 s (2 + 21 * bits.length + 17 * bits.count true) := by
  induction bits generalizing s a p with
  | nil => exact taken 2 31 rfl h.len .done
  | cons b bits ih =>
    have hd := data 0 (by simp)
    rw [Nat.add_zero] at hd
    have tl (i : Nat) (hi : i < bits.length) : s.mem (p+1+i) = loadCode (encode bits) i := by
      rw [show p+1+i = p+(i+1) by omega]
      simpa [loadCode,encode] using data (i+1) (by simp [hi])
    simp only [List.length_cons] at fits
    let k := 2 + 21 * bits.length + 17 * bits.count true
    cases b with
    | false =>
      rw [show 2 + 21 * (false::bits).length + 17 * (false::bits).count true = k+4+17 by
        simp [k]; omega]
      refine readBit h fun u hu mem op => zeroBit hu (op.trans hd) fun v hv eq => ?_
      exact ih hv (by omega) (by rw [eq,mem]; exact tl)
    | true =>
      rw [show 2 + 21 * (true::bits).length + 17 * (true::bits).count true = k+21+17 by
        simp [k]; omega]
      refine readBit h fun u hu mem op => oneBit hu (op.trans hd) (by omega) fun v hv eq => ?_
      exact ih hv (by omega) (by rw [eq,mem]; exact tl)

/-- The same exact count on the lowering-weighted safe ISA execution. -/
theorem bitset_srun {owner epoch bits p s E t c n}
    (loaded : Loaded (request owner epoch bits) p s) (fits : bits.length < 256)
    (run : SRun guestCode E 0 s guestCode.length t c n) :
    n = 7 + 21 * bits.length + 17 * bits.count true := by
  have len : s.regs 2 = bits.length := by simpa [request,encode] using loaded.len
  have gas : s.regs 3 = bits.length := by simpa [request,encode] using loaded.gas
  have arg : s.regs 0 = 0 := loaded.arg
  rw [show 7 + 21 * bits.length + 17 * bits.count true =
    (2 + 21 * bits.length + 17 * bits.count true) + 5 by omega]
  refine Walk.exact ?_ run
  refine basic (.li 16 1) rfl (basic (.li 17 255) rfl (basic (.li 4 1) rfl
    (basic (.li 5 0) rfl (basic (.add 5 0 5) rfl (loop bits (a := 0) (p := p) ?_
      (by simpa using fits) ?_)))))
  · exact ⟨arg,loaded.base,len,gas,rfl,rfl⟩
  · exact fun i hi => loaded.own i (by simpa [request,encode] using hi)

/-- Direct-map guest body. The price is fixed by length and population,
not by bit order or by the surrounding machine state. -/
theorem bitset_price {owner epoch bits p s E x y n}
    (loaded : Loaded (request owner epoch bits) p s) (fits : bits.length < 256)
    (span : ∀ j, j < bits.length → Win E (p+j)) (rel : Rel E s x)
    (path : XSteps guestProgram 0 x Low.stop y n) :
    n = 7 + 21 * bits.length + 17 * bits.count true := by
  obtain ⟨_,_,_,_,run,_⟩ := guest_refines loaded
    (by simpa [request,encode] using span) rel path
  exact bitset_srun loaded fits run

/-- Actual low-cursor CPL3 run. The comparison path in `Low.Post` preserves
retirement count, so no correspondence between instruction counts is assumed. -/
theorem Low.bitset_price {b tenant owner epoch bits x y n}
    (h : Input b tenant (request owner epoch bits)) (fits : bits.length < 256)
    (e : Low.Entry b tenant (request owner epoch bits) x)
    (path : XSteps guestProgram 0 x Low.stop y n) :
    n = 7 + 21 * bits.length + 17 * bits.count true := by
  obtain ⟨z,steps,_⟩ := (Low.every_return h e path).compare
  let p := project b tenant x
  let E := {wEnv 0 p with sp := p.r RSP, m0 := p.m.mem}
  have a := start_ok h x 0
  have high : Rel E (source b tenant x) (Low.shifted b tenant x) := by
    refine ⟨by simp [Low.shifted,E,wEnv],by simp [Low.shifted,E,p,RSP,GP],?_,
      a.words,a.mem,a.fits,fun _ _ => rfl,a.supervisor⟩
    intro r u hu
    simp [Low.shifted,(homeO_ne hu).2.2.2.2,a.regs r u hu]
  exact Guest.bitset_price a.load fits (by simpa [Win,E,p,request,encode] using a.span) high steps

theorem Low.bitset_bounds {b tenant owner epoch bits x y n}
    (h : Input b tenant (request owner epoch bits)) (fits : bits.length < 256)
    (e : Low.Entry b tenant (request owner epoch bits) x)
    (path : XSteps guestProgram 0 x Low.stop y n) :
    7 + 21 * bits.length ≤ n ∧ n ≤ 7 + 38 * bits.length := by
  rw [Low.bitset_price h fits e path]
  have : bits.count true ≤ bits.length := List.count_le_length
  omega

/-- With a corresponding image, both extrema are reached by concrete low
entries, even when the memory outside the page is chosen arbitrarily. -/
theorem Low.bitset_attains {b tenant owner epoch bit k}
    (h : Input b tenant (request owner epoch (List.replicate k bit))) (fits : k < 256)
    (rest : Nat → Nat) :
    ∃ y, XSteps guestProgram 0 (Low.input b tenant rest) Low.stop y
      (7 + (if bit then 38 else 21) * k) := by
  have e := Low.ready h rest
  obtain ⟨y,n,path,_⟩ := Low.execute h e
  have eq := Low.bitset_price h (by simpa using fits) e path
  refine ⟨y,?_⟩
  rw [show 7 + (if bit then 38 else 21) * k = n by
    cases bit <;> simp [List.count_replicate] at eq ⊢ <;> omega]
  exact path

-- Use an arbitrary GP base and invert the address translation on its window.
private theorem setup (m : Nat → Nat) (n base : Nat) (fit : n < W) (hb : base < W)
    (ok : ∀ i, m i < W) :
    ∃ s x, Rel ⟨base,0,fun _ => False,fun _ => 0⟩ s x ∧
      s.regs 0 = 0 ∧ s.regs 1 = 0 ∧ s.regs 2 = n ∧ s.regs 3 = n ∧ s.mem = m := by
  let regs := fun r : Nat => if r = GP then base else if r = 1 ∨ r = 2 then n else 0
  let s : MSt := ⟨fun r => regs ((homeO r).getD 0),m⟩
  let x : XSt := {m := {
    reg := regs, mem := fun a => m ((a + X86.KBASE - base)/8), cr3 := 0
    tlb := fun _ _ => none, btb := fun _ => none, specCtrl := 0}}
  refine ⟨s,x,⟨rfl,rfl,?_,?_,?_,fun i _ => ok i,fun _ h => False.elim h,by simp [x]⟩,rfl,rfl,rfl,rfl,rfl⟩
  · intro r q eq; simp [s,x,XSt.r,eq]
  · intro r q eq
    simp only [s,eq,Option.getD_some,regs]
    split
    · exact hb
    · split
      · exact fit
      · decide
  · intro a h
    apply congrArg m
    have hx : X86.KBASE ≤ base + 8*a := h.1
    change (base + 8*a - X86.KBASE + X86.KBASE - base) / 8 = a
    rw [Nat.sub_add_cancel hx,Nat.add_sub_cancel_left,Nat.mul_div_cancel_left _ (by decide : 0 < 8)]

/-- Nonvacuity independent of ELF admission: for every bounded bit vector,
construct the entire direct-map entry and get a real XSteps path. -/
theorem bitset_witness (bits : List Bool) (fits : bits.length < 256) :
    ∃ E s x y, Loaded (request 0 0 bits) 0 s ∧ Rel E s x ∧
      (∀ j, j < bits.length → Win E j) ∧
      XSteps guestProgram 0 x Low.stop y (7 + 21 * bits.length + 17 * bits.count true) := by
  let E : Env := ⟨X86.KBASE,0,fun _ => False,fun _ => 0⟩
  have byte : 256 < W := by decide
  obtain ⟨s,x,rel,arg,ptr,len,gas,mem⟩ := setup (loadCode (encode bits)) bits.length X86.KBASE
    (Nat.lt_trans fits byte) (by decide) (fun i => Nat.lt_trans ((encode bits)[i]?.getD 0).toNat_lt byte)
  have loaded : Loaded (request 0 0 bits) 0 s := by
    refine ⟨?_,arg,ptr,?_,?_,?_⟩
    · simpa [request,encode] using Nat.le_of_lt fits
    · simpa [request,encode] using len
    · simpa [request,encode] using gas
    · intro i _; rw [Nat.zero_add,mem]; rfl
  have span (j : Nat) (hj : j < bits.length) : Win E j := by
    have small : X86.KBASE + 8 * 256 < W := by decide
    simp [Win,E]; omega
  obtain ⟨_,_,_,y,run,_,steps,_⟩ := guest_loaded loaded
    (E := E) (by simpa [request,encode] using span) rel
  rw [bitset_srun loaded fits run] at steps
  exact ⟨E,s,x,y,loaded,rel,span,steps⟩

end FormLang.Backend.X64.Guest
