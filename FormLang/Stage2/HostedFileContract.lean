import FormLang.Stage2.HostedFilePort
import FormLang.Stage2.HostPortExpr

/-! Local obligations of each reached command. A return from a narrowing
pack is justified by the *actual* RAM words, not an assumption of success.
The word-span checks below also establish byte separation since the
physical transfers use widths at most eight. -/
namespace FormLang.Stage2.HostedFile
open HostPort
open Artifact (Bytes)
open HostPath (cells)

structure Slots (s : St) (dst src n w : Nat) : Prop where
  dst_eq : s.mem 9995 = dst
  src_eq : s.mem 9996 = src
  count_eq : s.mem 9997 = n
  width_eq : s.mem 9998 = w

inductive Allowed : Event → Prop where
  | sys (s : St) (r : Reply) : Allowed (HostedFile.sys s r)
  | unpack {s : St} {dst src n w : Nat} (args : Slots s dst src n w)
      (lowDst : 9999 < dst) (lowSrc : 9999 < src)
      (dstOK : dst+n ≤ 33554432) (srcOK : src+n ≤ 33554432) (nz : 0 < n)
      (apart : dst+n ≤ src ∨ src+n ≤ dst) (width : HostPacking.Width w) :
      Allowed (transfer s 6)
  | pack {s : St} {dst src n w : Nat} {bs : Bytes} (args : Slots s dst src n w)
      (lowDst : 9999 < dst) (lowSrc : 9999 < src)
      (dstOK : dst+n ≤ 33554432) (srcOK : src+n ≤ 33554432) (nz : 0 < n)
      (apart : dst+n ≤ src ∨ src+n ≤ dst)
      (packed : HostPacking.pack w (cells s.mem src n) = some bs) :
      Allowed (transfer s 5)

def Returned (es : List Event) : Prop := ∀ e ∈ es, Allowed e

namespace Returned
variable {e : Event} {es fs : List Event}

theorem nil : Returned [] := by intro e h; contradiction

theorem cons (head : Allowed e) (tail : Returned es) : Returned (e :: es) :=
  List.forall_mem_cons.mpr ⟨head,tail⟩

theorem single (ok : Allowed e) : Returned [e] := cons ok nil

theorem append (left : Returned es) (right : Returned fs) : Returned (es ++ fs) :=
  List.forall_mem_append.mpr ⟨left,right⟩

theorem dialogue (ok : Returned es) (history : List Event) :
    Dialogue (fun _ => Allowed) history es := by
  induction es generalizing history with
  | nil => exact .nil
  | cons e es ih =>
    obtain ⟨h,t⟩ := List.forall_mem_cons.mp ok
    exact .cons h (ih t _)

end Returned

variable {s : St} {m : Mem} {a dst src n w i : Nat} {ws : List Nat} {bs : Bytes}

theorem cells_eq {m' : Mem} (eq : ∀ j < n, m' (a+j) = m (a+j)) :
    cells m' a n = cells m a n := by
  apply List.map_congr_left
  exact fun j h => eq j (List.mem_range.mp h)

@[simp] theorem cells_length (m : Mem) (a n : Nat) : (cells m a n).length = n := by simp [cells]

theorem cells_upd {k : Nat} (off : k < a ∨ a+n ≤ k) (v : Nat) :
    cells (Isa.upd m k v) a n = cells m a n := by
  apply cells_eq
  intro j hj
  exact ite_eq_right (by omega)

theorem place_frame (off : i < a ∨ a+ws.length ≤ i) : place m a ws i = m i := by
  rw [place,dite_eq_right (by omega)]

theorem place_get (h : i < ws.length) : place m a ws (a+i) = ws[i] := by
  simp [place,h]

theorem place_cells (m : Mem) (a : Nat) (ws : List Nat) : cells (place m a ws) a ws.length = ws := by
  apply List.ext_getElem (cells_length ..)
  intro i _ hi
  simp only [cells,List.getElem_map,List.getElem_range,place_get hi]

@[simp] theorem octets_length (m : Mem) (a n : Nat) : (octets m a n).length = 8*n := by
  simp [octets]

@[simp] theorem bytes_length (m : Mem) (a n : Nat) : (bytes m a n).length = n := by
  rw [bytes,List.length_take,octets_length]; omega

theorem bytes_eq {m' : Mem} (eq : ∀ j < (n+7)/8, m' (a+j) = m (a+j)) :
    bytes m' a n = bytes m a n := by rw [bytes,bytes,octets,octets,cells_eq eq]

theorem putBytes_frame (off : i < a ∨ a+(bs.length+7)/8 ≤ i) : putBytes m a bs i = m i := by
  apply place_frame
  rwa [LinuxPack.unpack_length]

theorem Slots.pack_after (args : Slots s dst src n w) (low : 9999 < src)
    (packed : HostPacking.pack w (cells s.mem src n) = some bs) :
    (transfer s 5).after = putBytes (Isa.upd s.mem 9999 5) dst bs := by
  rw [transfer_after,args.dst_eq,args.src_eq,args.count_eq,args.width_eq,transport,
    ite_eq_left rfl,cells_upd (.inl low), (HostPacking.pack_exact.mp packed).2.2]
  rfl

theorem Slots.unpack_after (args : Slots s dst src n w) (low : 9999 < src) :
    (transfer s 6).after = place (Isa.upd s.mem 9999 6) dst
      (HostPacking.unpack w (bytes s.mem src (w*n)) n) := by
  have same : bytes (Isa.upd s.mem 9999 6) src (w*n) = bytes s.mem src (w*n) := by
    apply bytes_eq
    intro j _
    exact ite_eq_right (by omega)
  rw [transfer_after,args.dst_eq,args.src_eq,args.count_eq,args.width_eq,transport,
    ite_eq_right (by decide),same]

theorem Slots.unpack_cells (args : Slots s dst src n w) (low : 9999 < src) :
    cells (transfer s 6).after dst n = HostPacking.unpack w (bytes s.mem src (w*n)) n := by
  rw [args.unpack_after low]
  have stored := place_cells (Isa.upd s.mem 9999 6) dst (HostPacking.unpack w (bytes s.mem src (w*n)) n)
  rwa [LinuxPack.unpack_length] at stored

theorem Slots.unpack_frame (args : Slots s dst src n w) (low : 9999 < src) (cmd : i ≠ 9999)
    (off : i < dst ∨ dst+n ≤ i) : (transfer s 6).after i = s.mem i := by
  rw [args.unpack_after low,place_frame (by rwa [LinuxPack.unpack_length]),Isa.upd,ite_eq_right cmd]

theorem Slots.pack_frame (args : Slots s dst src n w) (low : 9999 < src)
    (packed : HostPacking.pack w (cells s.mem src n) = some bs) (cmd : i ≠ 9999)
    (off : i < dst ∨ dst+(bs.length+7)/8 ≤ i) : (transfer s 5).after i = s.mem i := by
  rw [args.pack_after low packed,putBytes_frame off,Isa.upd,ite_eq_right cmd]

private theorem kernel_bounded (h : Bounded m) (r : Reply) : Bounded (kernel m r) := by
  intro j hj
  unfold kernel
  repeat' first | exact h j hj | exact r.bounded j hj | split

private theorem place_bounded (h : Bounded m) (small : ∀ v ∈ ws, v < 2^64) :
    Bounded (place m a ws) := by
  intro j hj
  rw [place]
  split
  · exact small _ (List.getElem_mem ..)
  · exact h j hj

private theorem unpack_small (width : HostPacking.Width w) (len : bs.length = w*n) :
    ∀ v ∈ HostPacking.unpack w bs n, v < 2^64 :=
  LinuxPack.fits64 width (HostPacking.pack_exact.mp (HostPacking.pack_unpack width len)).2.1

theorem Allowed.bounded {e : Event} (ok : Allowed e) (h : Bounded e.before) : Bounded e.after := by
  cases ok with
  | sys s r => exact (kernel_bounded h r).upd 9987 r.rc_lt
  | unpack args _ src _ _ _ _ width =>
    rw [args.unpack_after src]
    exact place_bounded h (unpack_small width (bytes_length ..))
  | pack args _ src _ _ _ _ packed =>
    rw [args.pack_after src packed,putBytes]
    apply place_bounded h
    apply unpack_small (by decide)
    rw [List.length_append,List.length_drop,octets_length]; omega

theorem Returned.replies {es : List Event} (ok : Returned es) : Replies es :=
  fun e h => (ok e h).bounded

end FormLang.Stage2.HostedFile
