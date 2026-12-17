import FormLang.Stage2.HostedFileInput
import FormLang.Stage2.ProofMounted

/-!
# The mounted input request at slot 20

The cached machine admits arbitrary naturals in untouched RAM. Project
them to words for the native caller. On the entire request footprint,
including the terminator and any overlap with the destination, this is
the identity. No bound is needed on unrelated initial scratch.
-/
namespace FormLang.Stage2.HostedFile.Ingress
open Artifact (Bytes)
open ProofInbox (Path ReadCall observations)
open ProofInbox.Metadata (Inputs)
open ProofGate.Ingress (Page Packed op ptr)
open LinuxPath (ram readRequest)

def raw (g : Page) (e : Inputs) (q : Path) (d m : Nat) : Mem :=
  fun i => ram g.l (g.start e q d m) i % 2^64

theorem bounded (g e q d m) : HostPort.Bounded (raw g e q d m) :=
  fun _ _ => Nat.mod_lt _ (by decide)

variable {seed : Bytes} {g : Page} {e : Inputs} {q : Path} {d m : Nat} {a : Mem}

theorem raw_eq (small : HostPort.Bounded (ram g.l (g.start e q d m))) (i : Nat)
    (hi : i < LinuxSeed.hostWords) : raw g e q d m i = ram g.l (g.start e q d m) i :=
  Nat.mod_eq_of_lt (small i hi)

structure Request (g : Page) (e : Inputs) (q : Path) (d m : Nat) (a : Mem) : Prop where
  mode : a 50000 = op e d
  path : a 50001 = ptr g.root d
  data : a 50002 = d
  limit : a 50003 = m
  width : a 50004 = 1
  accepted : HostPath.request a = some (HostPath.parts q)
  args : readRequest a = e.request q d m

theorem Request.reading (r : Request g e q d m a) : a 50000 ≤ 2 :=
  r.mode.symm ▸ (ProofGate.Ingress.mode e d).2

theorem Request.follow (r : Request g e q d m a) : decide (a 50000 = 1) = e.follow q := by
  have h : (a 50000 == 1) = e.follow q := congrArg LinuxMetadata.Request.follow r.args
  rw [← h,Bool.eq_iff_iff,decide_eq_true_eq,beq_iff_eq]

theorem Request.words (r : Request g e q d m a) :
    HostPath.cells a (ptr g.root d) (q.length+1) = Artifact.codes (q ++ [0]) := by
  have path := (HostPath.request_exact.mp r.accepted).2.words
  rw [r.path,(HostPath.parts_exact.mp (rfl : HostPath.parts q = HostPath.parts q)).1] at path
  exact (HostPath.through_exact.mp path).2

theorem original (h : Packed seed e q d m g) :
    Request g e q d m (ram g.l (g.start e q d m)) := by
  obtain ⟨s,_,name,pack,_⟩ := h.name
  have parts := HostPath.parts_exact.mpr ⟨name,(HostPath.request_exact.mp pack.accepted).2.separated⟩
  obtain ⟨mode,path,data,limit,width⟩ := ProofGate.FileABI.header g.l
    (ProofGate.FileABI.place g.l g.x (ptr g.root d) q) (op e d) (ptr g.root d) d m 1
  exact ⟨mode,path,data,limit,width,by rw [parts]; exact pack.accepted,h.request⟩

private theorem low_path {p : Nat} (h : HostPath.Through a p q) :
    HostPath.Through (fun i => a i % 2^64) p q := by
  induction q generalizing p with
  | nil => rw [HostPath.Through] at h ⊢; rw [h]
  | cons b bs ih =>
    rw [HostPath.Through] at h ⊢
    exact ⟨(Nat.mod_eq_of_lt (by rw [h.1]; have := b.toNat_lt; omega)).trans h.1,
      h.2.1,ih h.2.2⟩

/-- Neither the raw path scan nor the follow bit is a separate input. -/
theorem request (call : ReadCall (observations e.env) e.path q d m) (h : Packed seed e q d m g) :
    Request g e q d m (raw g e q d m) := by
  have r := original h
  have accepted := HostPath.request_exact.mp r.accepted
  have small := accepted.2.window.2.2
  have lim := call.bounds
  have mode := r.reading
  have data := r.data
  have cap := r.limit
  have width := r.width
  have eq (i : Nat) (lt : ram g.l (g.start e q d m) i < 2^64) :
      raw g e q d m i = ram g.l (g.start e q d m) i := Nat.mod_eq_of_lt lt
  have op' := eq 50000 (by omega)
  have ptr' := eq 50001 (by omega)
  have d' := eq 50002 (by omega)
  have m' := eq 50003 (by omega)
  have w' := eq 50004 (by omega)
  refine ⟨op'.trans r.mode,ptr'.trans r.path,d'.trans data,m'.trans cap,w'.trans width,?_,?_⟩
  · rw [HostPath.request_exact, HostPath.Header, op',ptr',m',w']
    exact ⟨accepted.1,low_path accepted.2.words,accepted.2.window,accepted.2.separated,accepted.2.legal⟩
  · rw [← h.request,readRequest,readRequest,op',d',m',w']

end FormLang.Stage2.HostedFile.Ingress
