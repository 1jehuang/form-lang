import FormLang.Architecture.ServicePlatformYieldText

namespace FormLang.Architecture.ServicePlatformSettleDecode
open Backend.X64ShippedAccept BootByteWalk ServiceLoader

inductive Op where
  | reload | count | zero | scan | jne (target : Nat) | job (v : Nat) | select (v : Nat)
  | epoch | charge (addr : Nat) | account | call (target : Nat) | one | check (addr v : Nat)
  | test | go (target : Nat) | add | ret
  deriving DecidableEq

private def imm (a b c d : Nat) := a + 256 * (b + 256 * (c + 256 * d))

/-- Sign-extend the encoded displacement and add to next RIP modulo 2^64. -/
private def target (next bits disp : Nat) :=
  (next + (if disp < 2^(bits-1) then disp else 2^64 + disp - 2^bits)) % 2^64

def decode (pc : Nat) (bs : List UInt8) : Option (Op × Nat) :=
  match bs.map UInt8.toNat with
  | 0x48::0x8b::0x7b::0x18::_ => some (.reload, 4)
  | 0xb9::0::4::0::0::_ => some (.count, 5)
  | 0x31::0xc0::_ => some (.zero, 2)
  | 0xf3::0x48::0xaf::_ => some (.scan, 3)
  | 0x0f::0x85::a::b::c::d::_ => some (.jne (target (pc+6) 32 (imm a b c d)), 6)
  | 0x48::0x81::0xfb::a::b::c::d::_ => some (.job (imm a b c d), 7)
  | 0x75::d::_ => some (.jne (target (pc+2) 8 d), 2)
  | 0x48::0xc7::4::0x25::0xe0::1::0x40::0::a::b::c::d::_ => some (.select (imm a b c d), 12)
  | 0x31::0xff::_ => some (.epoch, 2)
  | 0x48::0x8b::0x34::0x25::a::b::c::d::_ => some (.charge (imm a b c d), 8)
  | 0xba::0::0::0x40::0::_ => some (.account, 5)
  | 0xe8::a::b::c::d::_ => some (.call (target (pc+5) 32 (imm a b c d)), 5)
  | 0x48::0x83::0xf8::1::_ => some (.one, 4)
  | 0x48::0x83::0x3c::0x25::a::b::c::d::v::_ => some (.check (imm a b c d) v, 9)
  | 0x48::0x85::0xc0::_ => some (.test, 3)
  | 0xe9::a::b::c::d::_ => some (.go (target (pc+5) 32 (imm a b c d)), 5)
  | 0x48::0x83::0xc4::8::_ => some (.add, 4)
  | 0xc3::_ => some (.ret, 1)
  | _ => none

def fetch (m : Bytes) (pc : Nat) : Option (Op × Nat) :=
  if 0x100521 ≤ pc ∧ pc < 0x10063d then decode pc (block m pc 12) else none

variable {m : Bytes}

private theorem site (txt : ServicePlatformYieldText.Text m) {pc n : Nat} {op : Op}
    (bounds : 0x100521 ≤ pc ∧ pc < 0x10063d ∧ n ≤ 12)
    (read : ∀ tail, decode pc (sliceG stagedTree.get? (pc-0xff000) n ++ tail) = some (op, n)) :
    fetch m pc = some (op, n) := by
  have size : 0x191c2 ≤ staged.size := by
    have ok := staged_receipt
    simp only [Backend.X64.Receipt.accept, Bool.and_eq_true, decide_eq_true_eq] at ok
    exact ok.1
  have cut : (block m pc 12).take n = block m pc n := by
    apply List.ext_getElem
    · simp only [List.length_take, block, List.length_ofFn]; omega
    intro j _ _
    simp only [List.getElem_take, block, List.getElem_ofFn]
  have link : block m pc n = (staged.extract (pc-0xff000) (pc-0xff000+n)).data.toList := by
    apply block_eq (by omega)
    intro j hj
    rw [txt _ (by omega) (by omega), show pc+j-0xff000 = pc-0xff000+j by omega]
  rw [stagedView.extract, Nat.add_sub_cancel_left] at link
  rw [fetch, ite_eq_left ⟨bounds.1, bounds.2.1⟩, ← List.take_append_drop n (block m pc 12), cut, link]
  simp only
  exact read _

set_option exponentiation.threshold 2048
theorem scan (txt : ServicePlatformYieldText.Text m) :
    fetch m 0x100521 = some (.reload, 4) ∧
    fetch m 0x100525 = some (.count, 5) ∧
    fetch m 0x10052a = some (.zero, 2) ∧
    fetch m 0x10052c = some (.scan, 3) ∧
    fetch m 0x10052f = some (.jne 0x101050, 6) ∧
    fetch m 0x100535 = some (.job 0x109000, 7) ∧
    fetch m 0x10053c = some (.jne 0x1005b7, 2) := by
  repeat' apply And.intro
  all_goals exact site txt (by decide) (fun _ => rfl)

theorem left (txt : ServicePlatformYieldText.Text m) :
    fetch m 0x10053e = some (.select 0x40, 12) ∧
    fetch m 0x10054a = some (.epoch, 2) ∧
    fetch m 0x10054c = some (.charge 0x101000, 8) ∧
    fetch m 0x100554 = some (.account, 5) ∧
    fetch m 0x100559 = some (.call 0x117000, 5) ∧
    fetch m 0x10055e = some (.one, 4) ∧
    fetch m 0x100562 = some (.jne 0x101050, 6) ∧
    fetch m 0x100568 = some (.check 0x600208 0, 9) ∧
    fetch m 0x100571 = some (.jne 0x101050, 6) ∧
    fetch m 0x100577 = some (.check 0x600210 1, 9) ∧
    fetch m 0x100580 = some (.jne 0x101050, 6) ∧
    fetch m 0x100586 = some (.check 0x600218 0, 9) ∧
    fetch m 0x10058f = some (.jne 0x101050, 6) ∧
    fetch m 0x100595 = some (.epoch, 2) ∧
    fetch m 0x100597 = some (.charge 0x101000, 8) ∧
    fetch m 0x10059f = some (.account, 5) ∧
    fetch m 0x1005a4 = some (.call 0x117310, 5) ∧
    fetch m 0x1005a9 = some (.test, 3) ∧
    fetch m 0x1005ac = some (.jne 0x101050, 6) ∧
    fetch m 0x1005b2 = some (.go 0x100638, 5) := by
  repeat' apply And.intro
  all_goals exact site txt (by decide) (fun _ => rfl)

theorem peer (txt : ServicePlatformYieldText.Text m) :
    fetch m 0x1005b7 = some (.job 0x113000, 7) ∧
    fetch m 0x1005be = some (.jne 0x101050, 6) := by
  repeat' apply And.intro
  all_goals exact site txt (by decide) (fun _ => rfl)

theorem right (txt : ServicePlatformYieldText.Text m) :
    fetch m 0x1005c4 = some (.select 0x44, 12) ∧
    fetch m 0x1005d0 = some (.epoch, 2) ∧
    fetch m 0x1005d2 = some (.charge 0x101008, 8) ∧
    fetch m 0x1005da = some (.account, 5) ∧
    fetch m 0x1005df = some (.call 0x117620, 5) ∧
    fetch m 0x1005e4 = some (.one, 4) ∧
    fetch m 0x1005e8 = some (.jne 0x101050, 6) ∧
    fetch m 0x1005ee = some (.check 0x600240 0, 9) ∧
    fetch m 0x1005f7 = some (.jne 0x101050, 6) ∧
    fetch m 0x1005fd = some (.check 0x600248 1, 9) ∧
    fetch m 0x100606 = some (.jne 0x101050, 6) ∧
    fetch m 0x10060c = some (.check 0x600250 0, 9) ∧
    fetch m 0x100615 = some (.jne 0x101050, 6) ∧
    fetch m 0x10061b = some (.epoch, 2) ∧
    fetch m 0x10061d = some (.charge 0x101008, 8) ∧
    fetch m 0x100625 = some (.account, 5) ∧
    fetch m 0x10062a = some (.call 0x117930, 5) ∧
    fetch m 0x10062f = some (.test, 3) ∧
    fetch m 0x100632 = some (.jne 0x101050, 6) := by
  repeat' apply And.intro
  all_goals exact site txt (by decide) (fun _ => rfl)

theorem leave (txt : ServicePlatformYieldText.Text m) :
    fetch m 0x100638 = some (.add, 4) ∧
    fetch m 0x10063c = some (.ret, 1) := by
  repeat' apply And.intro
  all_goals exact site txt (by decide) (fun _ => rfl)

#print axioms scan
#print axioms left
#print axioms peer
#print axioms right
#print axioms leave
end FormLang.Architecture.ServicePlatformSettleDecode
