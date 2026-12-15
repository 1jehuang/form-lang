import FormLang.Architecture.ServiceResidentRawFork

namespace FormLang.Architecture.ServiceResident.Raw
open Sys.KResident ServiceResidentWitnessElf

private theorem stopPacket {n : Nat} (large : 268 < n) (fits : n < 2^16) (t : Bytes) :
    readPacket (putLE 2 n ++ t) = none := by
  have bad : 268 < Sys.KServiceFraming.size (UInt8.ofNat n) (UInt8.ofNat (n / 256)) := by
    simp only [Sys.KServiceFraming.size, UInt8.toNat_ofNat']
    omega
  change readPacket (UInt8.ofNat n :: UInt8.ofNat (n / 256) :: t) = none
  rw [readPacket, Sys.KServiceFraming.oversized _ _ _ bad]

private theorem passPacket {x : Bytes} (bound : x.length ≤ 268) (t : Bytes) :
    readPacket (putPacket x ++ t) = some (x,t) := by
  rw [readPacket, show putPacket x = Sys.KServiceFraming.frame x bound by rfl,
    Sys.KServiceFraming.roundtrip _ _ bound]

private theorem sameTail {ps qs : List (Nat × Bytes)} {n k : Nat} {l r : Bytes}
    (pn : 268 < n) (fn' : n < 2^16) (pk : 268 < k) (fk : k < 2^16)
    (hp : ∀ p ∈ ps, p.2.length ≤ 268) (hq : ∀ q ∈ qs, q.2.length ≤ 268)
    (eq : ps.flatMap (fun p => putPacket p.2) ++ (putLE 2 n ++ l) =
          qs.flatMap (fun q => putPacket q.2) ++ (putLE 2 k ++ r)) : l = r := by
  induction ps generalizing qs with
  | nil =>
    cases qs with
    | nil =>
      have e := congrArg (getLE 2) eq
      simp only [List.flatMap_nil, List.nil_append, getLE_putLE 2 n l fn', getLE_putLE 2 k r fk] at e
      exact (Prod.mk.inj (Option.some.inj e)).2
    | cons q qs =>
      have e := congrArg readPacket eq
      simp only [List.flatMap_nil, List.nil_append, List.flatMap_cons, List.append_assoc,
        stopPacket pn fn', passPacket (hq q (by simp))] at e
      contradiction
  | cons p ps ih =>
    have e := congrArg readPacket eq
    cases qs with
    | nil =>
      simp only [List.flatMap_nil, List.nil_append, List.flatMap_cons, List.append_assoc,
        stopPacket pk fk, passPacket (hp p (by simp))] at e
      contradiction
    | cons q qs =>
      simp only [List.flatMap_cons, List.append_assoc, passPacket (hp p (by simp)),
        passPacket (hq q (by simp))] at e
      exact ih (qs := qs) (fun x hx => hp x (List.mem_cons_of_mem _ hx))
        (fun x hx => hq x (List.mem_cons_of_mem _ hx)) (Prod.mk.inj (Option.some.inj e)).2

private theorem wideIntake (m ps len) : wide m ps len = intake (body m ps len) := by
  simp [wide, Traffic.intake, body, Batch.bytes, putLE, intake, Traffic.receive]

/-- Only projected reads are compared, not packet owners or machine states. -/
theorem wide_apart {h m ps lane len m2 ps2 lane2 len2}
    (a : Oversize h m ps lane len) (b : Oversize h m2 ps2 lane2 len2) :
    wide m ps len = wide m2 ps2 len2 ∨ Fork (wide m ps len) (wide m2 ps2 len2) := by
  rw [wideIntake, wideIntake]
  by_cases same : body m ps len = body m2 ps2 len2
  · exact .inl (congrArg intake same)
  right
  apply Apart.intake
  intro l r eq
  have e := congrArg (getLE 2) eq
  simp only [body, Batch.bytes, List.append_assoc, getLE_putLE 2 m _ a.fits,
    getLE_putLE 2 m2 _ b.fits] at e
  have tails := sameTail a.large a.width b.large b.width a.sizes b.sizes
    (Prod.mk.inj (Option.some.inj e)).2
  subst r
  exact same (List.append_cancel_right eq)

#print axioms wide_apart
end FormLang.Architecture.ServiceResident.Raw
