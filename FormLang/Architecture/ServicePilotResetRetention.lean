import FormLang.Architecture.ServicePilotRetirement

/-! State retained by the live pilot reset. The reset RET is deterministic,
so its frame and the successful cleanup belong to the execution in `Returned`.
Priming can change the TLB and the hardware A/D bits of both table views. -/
namespace FormLang.Architecture.ServicePilotResetRetention
open Backend.X64 Backend.X64.Scrub BootCacheLive
open Dispatch.Low (Hit Stable)
open BootPair (token)
open ServicePilotReset (suspended Ready enter)
open ServicePilotResetHits (fills pages prime)
open ServicePilotReturn (order prepared leave cleanup finish)
open X86 (pcid GTAG vpn uBit)

structure Retained (b : ByteArray) (x out : XSt) : Prop where
  tables : Tables b out.m.mem
  root : out.m.mem (token false+8) = x.m.mem (token false+8)
  peer : out.m.mem (token false+16) = x.m.mem (token false+16)
  vector : out.m.mem 0x117000 = x.m.mem 0x117000
  counter : out.m.mem 0x117018 =
    if x.m.mem 0x117000 = 129 then (x.m.mem 0x117018 + 1) % W64 else x.m.mem 0x117018
  cr3 : out.m.cr3 = x.m.cr3
  cpl : out.m.cpl = x.m.cpl
  pkru : out.m.pkru = x.m.pkru
  tlb : out.m.tlb = (prime x).m.tlb
  changes : ∀ q v, out.m.tlb q v = x.m.tlb q v ∨
    q = pcid x.m ∧ ∃ e, out.m.tlb q v = some e ∧ uBit e = false

variable {b : ByteArray} {x y out : XSt}

theorem Retained.inactive (r : Retained b x out) (q : Nat) (ne : q ≠ pcid x.m) (v : Nat) :
    out.m.tlb q v = x.m.tlb q v :=
  (r.changes q v).resolve_right (fun h => ne h.1)

theorem Retained.globals (r : Retained b x out) (v : Nat) :
    out.m.tlb GTAG v = x.m.tlb GTAG v :=
  r.inactive GTAG (Ne.symm (Nat.ne_of_lt (Nat.mod_lt x.m.cr3 (by decide : 0 < 4096)))) v

theorem Retained.safe (r : Retained b x out) (h : BootCache.Safe .a x.m) :
    BootCache.Safe .a out.m := by
  constructor
  · intro v e hit
    rw [r.globals] at hit
    exact h.globals _ _ hit
  · intro v e hit user
    rw [show pcid out.m = pcid x.m by rw [pcid,pcid,r.cr3]] at hit
    rcases r.changes (pcid x.m) v with eq | ⟨_,f,hf,sup⟩
    · rw [eq] at hit; exact h.localFrame _ _ hit user
    · rw [Option.some.inj (hit.symm.trans hf),sup] at user; contradiction

open ServicePilotFetchResidue (fillAD fillAD_live)

/-- The low leaf is non-global even with a warm PSC. Thus each miss replaces
at most one active-PCID slot, and never installs a user-accessible entry. -/
private theorem fills_local (live : Live b .a x.m) (psc : PscSound x.m) (cpl : x.m.cpl = 0)
    (ps : List Nat) (low : ∀ p ∈ ps, p*4096 < 2^21) (q v : Nat) :
    (fills x ps).m.tlb q v = x.m.tlb q v ∨
      q = pcid x.m ∧ ∃ e, (fills x ps).m.tlb q v = some e ∧ uBit e = false := by
  induction ps generalizing x with
  | nil => exact .inl rfl
  | cons p ps ih =>
    let z := {x with m := fillAD x.m (p*4096) true}
    rcases ih (x := z) (fillAD_live live _ _) (ServicePilotDeliveredAD.fillAD_psc psc _ _)
      cpl (fun a ha => low a (List.mem_cons_of_mem _ ha)) with eq | changed
    · have lo := low p (List.mem_cons_self ..)
      let cold := {x.m with psc := fun _ _ _ => none}
      have lc : Live b .a cold := ⟨live.certified,live.tables,live.activeRoot⟩
      obtain ⟨a,walk⟩ := ServicePilotSupContext.low_walk lc (fun _ _ => rfl) lo
      have leaf : (X86.walkFrom x.m (p*4096)).1 = some (ServicePilotSupContext.lowLeaf (p*4096) a) := by
        rw [ServicePilotResetHits.walkFrom_leaf psc]; exact walk
      have tlb : z.m.tlb = _ := ServicePilotSupContext.fill_tlb leaf (by omega)
      change (fills z ps).m.tlb q v = _ ∨ q = _ ∧ ∃ e, (fills z ps).m.tlb q v = some e ∧ _
      simp only [eq,tlb]
      split
      · next hit => exact .inr ⟨hit.1,_,rfl,(ServicePilotSupContext.enc_low _ a lo).2.1⟩
      · exact .inl rfl
    · exact .inr changed

private theorem fills_control (x : XSt) (ps : List Nat) :
    (fills x ps).m.cr3 = x.m.cr3 ∧ (fills x ps).m.pkru = x.m.pkru := by
  induction ps generalizing x with
  | nil => exact ⟨rfl,rfl⟩
  | cons p ps ih => exact ih {x with m := fillAD x.m (p*4096) true}

/-- Everything below the suspended saves except the two arena pages, including
both page-table regions. This is before cleanup of the token and frame. -/
private theorem reset_frame (ok : ServicePilotReset.check b) (h : Ready x)
    (run : XSteps reset 0 (enter x) 28 y 11283) :
    y.r RSP = suspended x-16 ∧ Stable x y ∧
      ∀ a, a < 0x117020 → (a < 0x107000 ∨ 0x109000 ≤ a) → y.m.mem a = x.m.mem a := by
  obtain ⟨_,_,run',ret,sp,_,_,_,_,_,r⟩ := ServicePilotReset.execute ok h
  obtain ⟨rfl,_⟩ := ret_det ret run run'
  obtain ⟨_,mem,_,_,st,_⟩ := ServicePilotReset.enter_stack h
  refine ⟨sp,st.trans r.stable,?_⟩
  intro a lo outside
  have room := h.room
  have base : Low.first .a = 0x107000/8 := rfl
  rw [r.frame a (.inl (by omega)) (by intro i hi; omega),mem,X86.upd,ite_eq_right (by omega)]

private theorem leave_frame {u : XSt} (mem : u.m.mem = (prepared y).m.mem)
    (s : Stable (prepared y) u) :
    (leave u).2.m.mem = cleanup y.m.mem ∧ Stable y (leave u).2 :=
  ⟨mem,⟨s.tlb,s.cr3,s.cpl,s.smap,s.ac,s.pkru⟩⟩

private theorem finished (h : Ready x) (hits : ∀ k, k < 6 → Hit x.m (suspended x+8*k) false)
    (sp : y.r RSP = suspended x-16) (st : Stable x y) {target : Nat}
    (done : finish b y = some (target,out)) : out.m.mem = cleanup y.m.mem ∧ Stable x out := by
  have room := h.room
  have ptr : (prepared y).r RSP = suspended x := by change y.r RSP+16 = _; omega
  have pop (k : Nat) (hk : k < order.length) :
      Hit (prepared y).m ((prepared y).r RSP+8*k) false := by
    rw [ptr]; exact st.hit (hits k hk)
  obtain ⟨_,_,_,mem,s⟩ := Dispatch.Low.pops order (prepared y) (by decide) (by decide) pop
  have eq : (leave (execL (order.map .pop) (prepared y))).2 = out := by
    unfold finish at done
    split at done
    · exact congrArg Prod.snd (Option.some.inj done)
    · cases done
  have f := leave_frame (y := y) mem s
  rw [eq] at f
  exact ⟨f.1,st.trans f.2⟩

/-- The surviving control words refer to the unprimed callee state. The
conditional increment is the actual word-width operation, including wrap. -/
theorem retained {b : ByteArray} {x : XSt} {q : Sys.KService.Request} {src z out : XSt}
    (ok : ServicePilotRetirement.Checks b) (live : Live b .a x.m) (psc : PscSound x.m)
    (cpl : x.m.cpl = 0) (sp : x.r RSP = 0x10cf48) (room : 0x117020+64 ≤ suspended x)
    (limit : suspended x + 56 ≤ 0x11b020) (align : suspended x % 16 = 8)
    (r : ServicePilotRetirement.Returned b q src x z out) : Retained b x out := by
  have p := ServicePilotResetHits.preserved live psc
  obtain ⟨h,hits⟩ := ServicePilotResetHits.ready live psc cpl sp room limit align
  obtain ⟨w,run,_,done⟩ := r.reset
  obtain ⟨ptr,st,frame⟩ := reset_frame ok.reset h run
  obtain ⟨mem,s⟩ := finished h hits ptr st done
  obtain ⟨cr3,pkru⟩ := fills_control x (pages x)
  have field (a : Nat) (lo : 0x109000 < a) (hi : a < 0x10cf50) : out.m.mem a = x.m.mem a := by
    rw [mem,cleanup,ite_eq_right (by omega),ite_eq_right (by omega),
      frame a (by omega) (by omega),p.data a (by omega) (by omega)]
  have header (a : Nat) (lo : 0x117000 ≤ a) (hi : a < 0x117020) : w.m.mem a = x.m.mem a :=
    (frame a hi (by omega)).trans (p.stack a lo)
  refine ⟨?_,field _ (by decide) (by decide),field _ (by decide) (by decide),?_,?_,
    s.cr3.trans cr3,s.cpl.trans p.cpl,s.pkru.trans pkru,s.tlb,?_⟩
  · apply ServicePilotFetchResidue.tables_agree p.live.tables
    intro t a ha
    have sep : a < 0x107000 ∨ 0x10d000 ≤ a ∧ a < 0x111000 := by
      cases t <;> simp only [ServicePilotDenied.TableByte, Sys.KBootPages.root] at ha <;> omega
    rw [mem,cleanup,ite_eq_right (by omega),ite_eq_right (by omega),frame a (by omega) (by omega)]
  · simp [mem,cleanup,header 0x117000 (by decide) (by decide)]
  · simp [mem,cleanup,header 0x117000 (by decide) (by decide),header 0x117018 (by decide) (by decide)]
  · rw [s.tlb]
    apply fills_local live psc cpl (pages x)
    intro a ha
    simp only [pages,List.mem_eraseDups,List.mem_cons,List.not_mem_nil,or_false,vpn] at ha
    omega

#print axioms retained
#print axioms Retained.safe

end FormLang.Architecture.ServicePilotResetRetention
