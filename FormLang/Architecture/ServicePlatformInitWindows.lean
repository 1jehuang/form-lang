import FormLang.Architecture.ServicePlatformInitBytes
import FormLang.Architecture.ServicePlatformQuotaExtent

/-! Contiguous byte observations in framed startup memory, independent of snapshot padding. -/
namespace FormLang.Architecture.ServicePlatformInitWindows
open Backend.X64 Backend.X64.Dispatch.Low ServicePlatformSnapshot

variable {initial ram t} (h : ServicePlatform.Handoff initial ram)
  (f : ServicePlatformInitABI.Frame (ServicePlatformInitInput.input ram) t)

include h f

theorem window (pad : BootByteWalk.Bytes) {a n : Nat}
    (r : (0x1000 ≤ a ∧ a+n ≤ 0x1db4) ∨ (0x18000 ≤ a ∧ a+n ≤ 0x18c39) ∨
      (0x2010 ≤ a ∧ a+n ≤ 0x206b)) :
    ServiceLoader.block (ServicePlatformInitBytes.byte t) (0xff000+a) n =
      ((image ram pad).extract a (a+n)).data.toList := by
  apply ServiceLoader.block_eq
  · rw [size]; omega
  intro j hj
  rw [Nat.add_assoc, read ram pad (a+j) (by unfold Window; omega), physical,
    ite_eq_left (show a+j < 0x19000 by omega)]
  exact (ServicePlatformInitBytes.loaded h f (a+j) (by omega)).1

theorem wrapper : ServiceLoader.block (ServicePlatformInitBytes.byte t) 0x10040d 254 =
    ServicePlatformInitCode.caller.data.toList := by
  exact (window h f ram (a := 0x140d) (n := 254) (by decide)).trans
    (congrArg (fun b : ByteArray => b.data.toList) (ServicePlatformInitCode.linked h ram).bytes)

theorem reset : ServiceLoader.block (ServicePlatformInitBytes.byte t) 0x100cb0 100 =
    Scrub.resetBytes := by
  refine (window h f ram (a := 0x1cb0) (n := 100) (by decide)).trans ?_
  rw [(PairedService.linked (admitted h ram).1).2]

omit h f in
theorem quota {initial ram t pad i op body} (h : ServicePlatform.Handoff initial ram)
    (f : ServicePlatformInitABI.Frame (ServicePlatformInitInput.input ram) t)
    (d : Quota.Low.Decoded (image ram pad) i op body) :
    let a := Sys.KBootQuota.offset i op
    let n := bpos (Quota.Low.text body) (Quota.Low.text body).length
    ServiceLoader.block (ServicePlatformInitBytes.byte t) (0xff000+a) n =
      ((image ram pad).extract a (a+n)).data.toList := by
  apply window h f pad
  exact (ServicePlatformQuotaExtent.extent (admitted h pad).1 d).imp_right Or.inl

end FormLang.Architecture.ServicePlatformInitWindows
