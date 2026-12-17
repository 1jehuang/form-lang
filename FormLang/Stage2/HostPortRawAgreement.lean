import FormLang.Stage2.HostPortCall

/-!
# Caller observations of two realizations of the same service

The original `Action` may use a different realization of its event than
the fetched service. Its scratch GPRs, CF, ZF and private stack need not
agree. All mapped bytes, even on scattered translations, do agree, as do
the live GPRs, both return words and every byte outside the private stack.
-/
namespace FormLang.Stage2.HostPort.Raw
open Artifact (Bytes)
open Hardware.MemoryAccess (Ram decode)
open LinuxExec (State)
open LinuxSeed (hostWords verify)
open SimdGuest.Host (lower)

/-- Uniqueness of the little-endian digits. No contiguity or even
non-aliasing assumption on `ps` is needed for this direction. -/
theorem bytes_eq {x y : Ram} {ps : List Nat} (same : decode x ps = decode y ps) :
    ∀ p ∈ ps, x p = y p := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    rw [decode,decode] at same
    have hx := (x p).toNat_lt
    have hy := (y p).toNat_lt
    exact List.forall_mem_cons.mpr ⟨UInt8.toNat_inj.mp (by omega),ih (by omega)⟩

structure Agrees (w : Window) (y z : State) : Prop where
  ram : ∀ i, i < hostWords → w.word y.mem (lower i) = w.word z.mem (lower i)
  keep : ∀ q, Live q → y.reg q = z.reg q
  sp : y.reg .rsp = z.reg .rsp
  df : y.df = z.df
  frame : ∀ p, ¬Private w p → y.mem p = z.mem p

variable {w : Window} {x y z : State} {ev : Event}

theorem Agrees.byte (a : Agrees w y z) (i : Nat) (hi : i < hostWords) :
    ∀ p ∈ w.ps (lower i), y.mem p = z.mem p := bytes_eq (a.ram i hi)

theorem agree (a : Effect w x ev y) (b : Effect w x ev z) : Agrees w y z := by
  have ram (i) (hi : i < hostWords) := (a.ram i hi).trans (b.ram i hi).symm
  refine ⟨ram,fun q h => (a.keep q h).trans (b.keep q h).symm,
    a.sp.trans b.sp.symm,a.df.trans b.df.symm,?_⟩
  intro p outside
  by_cases eq : y.mem p = z.mem p
  · exact eq
  have off : OffRAM w p := fun i hi hp => eq (bytes_eq (ram i hi) p hp)
  exact (a.frame p off outside).trans (b.frame p off outside).symm

theorem Agrees.pop (a : Agrees w y z) : Agrees w (pop y) (pop z) := by
  refine ⟨a.ram,?_,congrArg (· + 8) a.sp,a.df,a.frame⟩
  intro q h
  have d : q ≠ .rsp := by rcases h with rfl | rfl | rfl | rfl | rfl <;> decide
  exact (ite_eq_right d).trans ((a.keep q h).trans (ite_eq_right d).symm)

/-- The originally recorded continuation is also a real pop, regardless
of which permitted scratch values the service happened to choose. -/
theorem post_eq {bs : Bytes} {service : Service} {history : List Event} {ip exit : Nat}
    {caller post : State} (act : Action bs w service history ev ip caller x exit y post)
    (ok : verify bs = true) (stack : Stack w) : post = pop y :=
  (act.pop.unique (act.request.ret stack act.effect (act.landing.block ok))).2

end FormLang.Stage2.HostPort.Raw
