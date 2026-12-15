import FormLang.Architecture.ServicePilotRetirement

/-! State retained by the live pilot reset. The reset RET is deterministic,
so its frame and the successful cleanup belong to the execution in `Returned`.
Priming can change the TLB and the hardware A/D bits of both table views. -/
namespace FormLang.Architecture.ServicePilotResetRetention
open Backend.X64 Backend.X64.Scrub BootCacheLive
open Dispatch.Low (Hit Stable)
open BootPair (token)
open ServicePilotReset (suspended Ready enter)
open ServicePilotResetHits (fills prime)
open ServicePilotReturn (order prepared leave cleanup finish)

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

variable {b : ByteArray} {x y out : XSt}

private theorem fills_control (x : XSt) (ps : List Nat) :
    (fills x ps).m.cr3 = x.m.cr3 ∧ (fills x ps).m.pkru = x.m.pkru := by
  induction ps generalizing x with
  | nil => exact ⟨rfl,rfl⟩
  | cons p ps ih => exact ih {x with m := ServicePilotFetchResidue.fillAD x.m (p*4096) true}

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
  obtain ⟨cr3,pkru⟩ := fills_control x (ServicePilotResetHits.pages x)
  have field (a : Nat) (lo : 0x109000 < a) (hi : a < 0x10cf50) : out.m.mem a = x.m.mem a := by
    rw [mem,cleanup,ite_eq_right (by omega),ite_eq_right (by omega),
      frame a (by omega) (by omega),p.data a (by omega) (by omega)]
  have header (a : Nat) (lo : 0x117000 ≤ a) (hi : a < 0x117020) : w.m.mem a = x.m.mem a :=
    (frame a hi (by omega)).trans (p.stack a lo)
  refine ⟨?_,field _ (by decide) (by decide),field _ (by decide) (by decide),?_,?_,
    s.cr3.trans cr3,s.cpl.trans p.cpl,s.pkru.trans pkru,s.tlb⟩
  · apply ServicePilotFetchResidue.tables_agree p.live.tables
    intro t a ha
    have sep : a < 0x107000 ∨ 0x10d000 ≤ a ∧ a < 0x111000 := by
      cases t <;> simp only [ServicePilotDenied.TableByte, Sys.KBootPages.root] at ha <;> omega
    rw [mem,cleanup,ite_eq_right (by omega),ite_eq_right (by omega),frame a (by omega) (by omega)]
  · simp [mem,cleanup,header 0x117000 (by decide) (by decide)]
  · simp [mem,cleanup,header 0x117000 (by decide) (by decide),header 0x117018 (by decide) (by decide)]

#print axioms retained

end FormLang.Architecture.ServicePilotResetRetention
