import FormLang.Architecture.ServiceResidentTraffic

/-! Marker paths under the entry, register and I/O premises of TrafficLoops.
Offsets are relative to 0x11e000. No controller reachability is asserted. -/
namespace FormLang.Architecture.ServiceResident.Abort
open ServiceResidentWitnessElf ServiceResidentWitnessElf.Traffic

def markerAt (stop : Bool) (n : Nat) :=
  if n < 4 then (if stop then 0x98e else 0xb2b) else (if stop then 0xb84 else 0xbca)

/-- MOV ESI,base before entry. On ready: ADD RSI,1, port setup,
MOVZX EAX,[RSI-1], OUT DX,AL. Neither the EDI counter nor the transfer
writes ECX. Both failure edges in the verified template share the return. -/
def markerCode (u : Reader) (stop : Bool) (n : Nat) (p : Site) :=
  p.init == markerAt stop n && p.tx == true && p.fail == 0x450 &&
  u p.init 5 == 0x000f4240bf && u p.down 3 == 0x01ef83 &&
  u (p.init-5) 1 == 0xbe &&
  u (p.init-4) 4 == (if n < 4 then (if stop then 0x1007ce else 0x1007d3) else 0x11b400) &&
  u p.move 4 == 0x01c68348 && u (p.io-4) 5 == 0xeeff46b60f

structure Marked (stop : Bool) (n : Nat) : Prop where
  index : n < 12
  linked : Linked resident
  site : ∃ p ∈ publicationSites, markerCode (read resident) stop n p ∧ verified (read resident) p = true

theorem marker (stop : Bool) (n : Nat) (lt : n < 12) : Marked stop n := by
  have found : publicationSites.any (fun p => markerCode (read resident) stop n p) := by
    unfold Traffic.read
    simp only [residentView.le]
    cases stop <;> by_cases h : n < 4 <;>
      simp only [markerCode, markerAt, h, ↓reduceIte] <;> decide +kernel
  obtain ⟨p,mem,ok⟩ := List.any_eq_true.mp found
  have check := inline_site (p := p) (List.mem_append_right headerSites mem)
  exact ⟨lt,linked,p,mem,ok,by simp only [verified, Bool.and_eq_true, decide_eq_true_eq]; exact check⟩

/-- Zero mask selects DONE. The first JNE repeats the literal, the second
repeats the sequence. Only fallthrough after the last OUT sets ECX to one. -/
structure StopSite : Prop where
  mask : (resident.extract 0x184b7 0x184c0 ==
    (⟨#[0x66,0x85,0xed,0x0f,0x84,0xc9,4,0,0]⟩ : ByteArray)) = true
  entry : rel32 (read resident) 0x4bb = 0x989
  literal : (resident.extract 0x18b72 0x18b84 ==
    (⟨#[0x48,0x81,0xfe,0xd2,7,0x10,0,0x0f,0x85,0x0f,0xfe,0xff,0xff,0xbe,0,0xb4,0x11,0]⟩ : ByteArray)) = true
  again : rel32 (read resident) 0xb7a = 0x98e
  finish : (resident.extract 0x18c02 0x18c19 ==
    (⟨#[0x48,0x81,0xfe,8,0xb4,0x11,0,0x0f,0x85,0x75,0xff,0xff,0xff,
        0xb9,1,0,0,0,0xe9,0x37,0xf8,0xff,0xff]⟩ : ByteArray)) = true
  repeatSeq : rel32 (read resident) 0xc0a = 0xb84
  success : read resident 0xc0f 5 = 0x1b9 ∧ rel32 (read resident) 0xc14 = 0x450

theorem stop_site : StopSite := by
  constructor <;> first | rw [checked_slice] | (unfold Traffic.read; simp only [residentView.le])
  all_goals decide +kernel

#print axioms marker
#print axioms stop_site
end FormLang.Architecture.ServiceResident.Abort
