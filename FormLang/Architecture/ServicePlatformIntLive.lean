import FormLang.Architecture.ServicePlatformFirst
import FormLang.Architecture.ServicePlatformIntFreeze
import FormLang.Architecture.ServicePlatformIntMarks
import FormLang.Architecture.ServicePlatformIntRun

/-! The first interrupt sees the bytes left by the two CPL3 translations.
The staging proof needs agreement only inside the reserved region at the
outer RET. The exterior may contain arbitrary completed device writes. -/
namespace FormLang.Architecture.ServicePlatformIntLive
open Backend.X64 BootByteWalk ServicePlatformFirstResume ServicePlatformFirstEntry
open ServicePlatformFirst (afterFetch)
open ServicePlatformIntFreeze ServicePlatformIntRead ServicePlatformIntMarks
open ServicePlatformStepMarks (marks)
open ServicePlatformInitBytes (byte)
open ServicePlatformUserSeed (backing)
open Sys.KBootPages (Tenant)

/-- Facts on the post-fetch RAM used by either initial INT. -/
structure Live (ram : Bytes) (o : Output) (m : Bytes) (i : Bool := false) : Prop where
  idtr : ServicePlatformIntRead.idtr m = PairedImage.idtr
  descriptor : ServicePlatformIntDescriptor.read m 0x102800 = ⟨0x229,8,0xee00,16,0⟩
  target : ServicePlatformIntRead.select m 128 = some 0x100229
  current : word m 0x101128 = BootPair.token i
  tss : word m 0x1010c4 = BootPair.token i + 16384
  code : ∀ a, 0x100229 ≤ a → a < 0x100232 → m a = ram a
  marked : ServiceSupervisor.postRam m (ServiceHandoff.jobId i) = m
  tables : ServicePlatformUserTables.Tables m
  fetched : ServicePlatformUserFetch.fetch o = some (.int 128,2,m)

variable {initial ram b : Bytes} {x : XSt} {ts : List Tenant} {t : Tenant}
  {scratch : Sys.X86Trap.St} {o : Output}

private theorem kept (m : Bytes) (a : Nat) (ha : a < 0x103000) : afterFetch m a = m a :=
  (low _ _ ha).trans (low m a ha)

private theorem operand (m : Bytes) (a : Nat) (ha : a+8 ≤ 0x103000) :
    word (afterFetch m) a = word m a := by
  have read (a n : Nat) (h : a+n ≤ 0x103000) : readLE (afterFetch m) a n = readLE m a n := by
    induction n generalizing a with
    | zero => rfl
    | succ n ih => rw [readLE,readLE.eq_2 m a n,kept _ a (by omega),ih _ (by omega)]
  exact read a 8 ha

/-- No IDT or TSS assumption at delivery: read both from the post-fetch
byte map of this same first return. As in BootIDT, successful installation
and a stable IDTR are part of the model. -/
theorem live (h : ServicePlatform.Handoff initial ram)
    (frame : ServicePlatformInitABI.Frame (ServicePlatformInitInput.input ram) x)
    (ret : Returned t x b scratch o)
    (same : ∀ a, ServicePlatform.reserved a → b a = backing ram (marks ts (byte x)) a)
    (tab : ServicePlatformUserTables.Tables o.ram) : Live ram o (afterFetch o.ram) := by
  have reach (a : Nat) (key : Key a) : b a = ServicePlatformIntDescriptor.overlay ram
      (marks ts (byte x)) a := by
    unfold Key at key
    exact (same a (by unfold ServicePlatform.reserved; omega)).trans
      (ServicePlatformUserSeed.below _ _ _ (by omega) (by omega))
  have site (a : Nat) (key : Key a) : afterFetch o.ram a =
      ServicePlatformIntDescriptor.overlay ram ram a := by
    rw [kept _ _ (by unfold Key at key; omega),ret.bytes]
    exact after (before h frame ts) reach t a key
  have seen (a : Nat) (key : Key a) (lo : a < 0x102000) : afterFetch o.ram a = ram a :=
    (site a key).trans (ServicePlatformIntDescriptor.off _ _ _ (.inl lo))
  obtain ⟨reg,d,gate⟩ := lookup (m := afterFetch o.ram) h
    (fun a lo hi => seen a (.inr (.inl ⟨lo,hi⟩)) (by omega))
    (fun a lo hi => site a (.inr (.inr ⟨lo,hi⟩)))
  obtain ⟨user,post⟩ := ServicePlatformUserFetch.first ret tab
  refine ⟨reg,d,gate,(operand _ _ (by decide)).trans ret.current,
    (operand _ _ (by decide)).trans ret.tss,fun a lo hi => seen a (.inl ⟨lo,hi⟩) (by omega),
    ?_,post,user⟩
  rw [ret.bytes]; exact saturated t b

#print axioms live
end FormLang.Architecture.ServicePlatformIntLive
