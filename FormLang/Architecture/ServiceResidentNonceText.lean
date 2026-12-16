import FormLang.Architecture.ServiceResidentNonceDefs
import FormLang.Architecture.ServiceResidentHelloText

namespace FormLang.Architecture.ServiceResidentWitnessElf.Nonce
open ServicePilotLoadedRun (load installed)
open ServiceResidentPages (field)
open ServiceLoader (block block_eq)

private theorem windows {b : ByteArray} (pages : ServiceResidentPages.check b)
    (size : 0x18265 ≤ b.size)
    (base : field b 2 12 = 0x11e000) (extent : 0x265 ≤ field b 2 16)
    (ram : BootByteWalk.Bytes) :
    block (load b ram) 0x11e21d 72 = (b.extract 0x1821d (0x1821d+72)).data.toList := by
  have layout := (ServiceResidentPages.decoded pages).1
  rw [base] at layout
  refine block_eq (by omega) ?_
  intro j hj
  simp only [load,layout,List.foldl_cons,List.foldl_nil,installed]
  rw [ite_eq_right (by omega),ite_eq_left (by omega),ite_eq_left (by omega),
      show 0x18000+(0x11e21d+j-0x11e000) = 0x1821d+j by omega]

private theorem loaded (ram : BootByteWalk.Bytes) :
    block (load resident ram) 0x11e21d 72 = code := by
  refine (windows resident_pages (by rw [resident_size]; decide)
    (by rw [field,residentView.le]; decide +kernel)
    (by rw [field,residentView.le]; decide +kernel) ram).trans ?_
  rw [residentView.extract]
  decide +kernel

theorem attached {ram cpu plan x p} (boot : Startup.Run ram cpu plan x)
    (set : Prime.Setup x p) : Text p.mem := by
  obtain ⟨v,c⟩ := set.cuts 1419 (Nat.le_refl _)
  have eq := Option.some.inj (c.taken.symm.trans set.actual)
  subst v
  refine ⟨(Hello.attached set).1, Eq.trans ?_ (loaded ram)⟩
  change block (Prime.image p.mem) 0x11e21d 72 = _
  unfold block
  apply congrArg List.ofFn
  funext i
  unfold Prime.image
  rw [c.frame _ (by unfold Prime.Allowed Scheduler.GP; omega)]
  apply ServicePlatformInitBytes.readback _ x
  exact boot.armed.high _ (by omega)

theorem Text.move {m n : Prime.Mem} (t : Text m)
    (eq : ∀ a, a ≠ 0x11b408 → n a = m a) : Text n := by
  have keep (a k : Nat) (away : a+k ≤ 0x11b408 ∨ 0x11b410 ≤ a) :
      block (Prime.image n) a k = block (Prime.image m) a k := by
    unfold block
    apply congrArg List.ofFn
    funext i
    unfold Prime.image
    rw [eq _ (by omega)]
  exact ⟨⟨(keep 0x11e1e2 59 (by omega)).trans t.code, (keep 0x1007c0 7 (by omega)).trans t.data,
    (eq 0x11b018 (by decide)).trans t.slot⟩, (keep 0x11e21d 72 (by omega)).trans t.body⟩

theorem Text.written {x : Backend.X64.XSt} (t : Text x.m.mem) {bs : List UInt8}
    (le : bs.length ≤ 8) : Text (ServiceResidentPacked.write x 0x11b408 bs).m.mem := by
  apply t.move
  intro a ne
  apply ServiceResidentPacked.write_frame
  intro q lo hi
  change a ≠ q - q % 8
  omega

#print axioms attached
#print axioms Text.move
#print axioms Text.written
end FormLang.Architecture.ServiceResidentWitnessElf.Nonce
