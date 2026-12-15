import FormLang.Backend.X64GuestMeter
import FormLang.Backend.X64Bitset

/-! Exact instruction count for the emitted guest on bounded bit vectors.
The metric is XSteps from entry to the RET instruction, excluding RET itself,
wrapper, and reset. It makes no claim about cycles or hardware timing. -/
namespace FormLang.Backend.X64.Guest
open Isa Sys KInvoke KService KBitset PairedService

private theorem meter_encode (bits : List Bool) (a : Nat) (fits : a + bits.length < 256) :
    meter a (encode bits) = 21 * bits.length + 17 * bits.count true := by
  induction bits generalizing a with
  | nil => rfl
  | cons b bits ih =>
    rw [List.length_cons] at fits
    cases b with
    | false =>
      change meter a (0 :: encode bits) = _
      simp [meter,ih a (by omega)]; omega
    | true =>
      change meter a (1 :: encode bits) = _
      have room : a ≠ 255 := by omega
      simp [meter,room,ih (a+1) (by omega)]; omega

/-- The same exact count on the lowering-weighted safe ISA execution. -/
theorem bitset_srun {owner epoch bits p s E t c n}
    (loaded : Loaded (request owner epoch bits) p s) (fits : bits.length < 256)
    (run : SRun guestCode E 0 s guestCode.length t c n) :
    n = 7 + 21 * bits.length + 17 * bits.count true := by
  rw [meter_srun loaded run]
  change 7 + meter 0 (encode bits) = _
  rw [meter_encode bits 0 (by omega)]
  omega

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
