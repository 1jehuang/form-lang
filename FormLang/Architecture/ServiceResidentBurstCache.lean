import FormLang.Architecture.ServiceResidentBurstDefs

namespace FormLang.Architecture.ServiceResidentWitnessElf.Burst
open Backend.X64
open BootByteWalk (Bytes word)
open ServicePilotLiveDecode (bytes)
open ServiceResidentDma (reserved)
open BootCacheWalk (Ready)
open Sys.KBootPages (Tenant privateByte)
open X86 (MSt)
open Fence (Outside Alike Probes)
open Interrupt (Mark Line Change Track Cut Visit Observed Sound Located)

variable {b : ByteArray} {t : Tenant} {s : MSt} {p : Nat → Nat}

theorem tables (m : Bytes) (h : BootCacheLive.Tables b p) : BootCacheLive.Tables b (merge m p) := by
  intro u l hl i hi
  have ha : ServicePilotDenied.TableByte u ((Sys.KBootPages.root u + l) * 4096 + i) := by
    unfold ServicePilotDenied.TableByte
    omega
  rw [inside m p (table ha)]
  exact h u l hl i hi

theorem ready (m : Bytes) (h : Ready b t s) : Ready b t (machine m s) :=
  ⟨⟨h.live.certified, tables m h.live.tables, h.live.activeRoot⟩,
    BootCacheData.pscSound_tables h.live h.psc (tables m h.live.tables) rfl rfl,
    ⟨h.tlb.globals, h.tlb.localFrame⟩, h.user⟩

theorem fill (m : Bytes) (h : Ready b t s) (va : Nat) :
    X86.fillPsc (machine m s) va = X86.fillPsc s va := by
  have cert := h.live.certified
  simp only [Sys.KBootPages.accept, Bool.and_eq_true] at cert
  have eq (k : Nat) : X86.pre (machine m s).mem va k 3 (X86.root (machine m s)) true true false =
      X86.pre s.mem va k 3 (X86.root s) true true false := by
    rw [show X86.root (machine m s) = X86.root s from rfl, h.live.activeRoot]
    exact BootCacheData.pre_tables cert.1 (tables m h.live.tables) h.live.tables t va k 3 true true false (by decide)
  simp only [X86.fillPsc, eq]
  rfl

#print axioms tables
#print axioms ready
#print axioms fill

end FormLang.Architecture.ServiceResidentWitnessElf.Burst
