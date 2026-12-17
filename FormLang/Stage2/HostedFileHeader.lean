import FormLang.Stage2.HostedFileCleanFrame
import FormLang.Stage2.HostedFilePath

/-!
# Exact raw file requests at slot 20

The report cells are reset before dispatch, independently of their initial
values. In particular a stale success or missing-file flag cannot survive a
header failure. The original snapshot supplies both the checked pathname
and all four data parameters. No disjointness of the two caller arrays is
required: both remain unchanged while the service packs the names.
-/
namespace FormLang.Stage2.HostedFile
open HostPort
open HostPath (Parts)

/-- Caller memory outside the ports, status, division stack, private path
and stat scratch, and the two packed data windows. On a successful read
only the returned word span may additionally change. -/
structure Caller (i : Nat) : Prop where
  slots : i < 9980 ∨ 9999 < i
  status : i < 50005 ∨ 50008 < i
  stack : i < 50020 ∨ 50044 ≤ i
  paths : i < 51000 ∨ 64096 ≤ i
  buffers : i < 10000000 ∨ 14000000 ≤ i

theorem caller {i : Nat} (lo : 100000 ≤ i) (hi : i < 10000000) : Caller i :=
  ⟨.inr (by omega),.inr (by omega),.inr (by omega),.inr (by omega),.inl hi⟩

namespace Header

def load (s : St) : St :=
  let t := store (store (store (store s 50005 0) 50006 0) 50007 1) 50008 0
  let t := setReg (setReg t R.mode (s.mem 50000)) R.path (s.mem 50001)
  let t := setReg (setReg t R.data (s.mem 50002)) R.size (s.mem 50003)
  setReg t R.width (s.mem 50004)

def dest (m : Mem) := if HostPath.Header m then B.pathname else B.halt

theorem load_frame (s : St) (i : Nat) (off : i < 50005 ∨ 50008 < i) :
    (load s).mem i = s.mem i := by
  have away : ∀ k, 50005 ≤ k → k ≤ 50008 → i ≠ k := by omega
  simp [load,setReg,store,Isa.upd,away]

private theorem guards (s : St) : Run B.guards (load s) (dest s.mem) (load s) [] := by
  by_cases low : s.mem 50000 < 1
  · rw [dest,ite_eq_right (fun h => Nat.not_le.mpr low h.1)]
    exact .yes (decide_eq_true low) .refl
  refine .no (decide_eq_false low) ?_
  by_cases high : 5 < s.mem 50000
  · rw [dest,ite_eq_right (fun h => Nat.not_le.mpr high h.2.1)]
    exact .yes (decide_eq_true high) .refl
  refine .no (decide_eq_false high) ?_
  by_cases large : 8388608 < s.mem 50003
  · rw [dest,ite_eq_right (fun h => Nat.not_le.mpr large h.2.2.1)]
    exact .yes (decide_eq_true large) .refl
  refine .no (decide_eq_false large) ?_
  have accept (width : HostPacking.Width (s.mem 50004)) : dest s.mem = B.pathname :=
    ite_eq_left ⟨Nat.le_of_not_lt low,Nat.le_of_not_lt high,Nat.le_of_not_lt large,width⟩
  by_cases one : s.mem 50004 = 1
  · rw [accept (.inl one)]; exact .yes (decide_eq_true one) .refl
  refine .no (decide_eq_false one) ?_
  by_cases four : s.mem 50004 = 4
  · rw [accept (.inr (.inl four))]; exact .yes (decide_eq_true four) .refl
  refine .no (decide_eq_false four) ?_
  by_cases eight : s.mem 50004 = 8
  · rw [accept (.inr (.inr eight))]
    exact .no (decide_eq_false (fun ne => ne eight)) (.label .refl)
  · rw [dest,ite_eq_right (fun h => eight ((h.2.2.2.resolve_left one).resolve_left four))]
    exact .yes (decide_eq_true eight) .refl

private theorem field {s t : St} {p q : Cursor} {i : Fin 21} {k : Fin (2^64)}
    (rest : Run p (setReg s i (s.mem k.val)) q t [])
    (bound : k.val < 33554432 := by exact of_decide_eq_true rfl) :
    Run (.scalar (.assign i (.load (.lit k))) :: p) s q t [] :=
  .assign' ⟨trivial,bound⟩ rest

theorem run (s : St) : Run B.entry s (dest s.mem) (load s) [] := by
  refine .slot (.slot (.slot (.slot ?_)))
  exact field (field (field (field (field (guards s)))))

private theorem valid {m n : Mem} {path mode : Nat} {a : Parts}
    (same : ∀ i, 100000 ≤ i → n i = m i) (good : HostPath.Valid m path mode a) :
    HostPath.Valid n path mode a := by
  refine ⟨?_,good.window,good.separated,good.legal⟩
  obtain ⟨nz,words⟩ := HostPath.through_exact.mp good.words
  exact HostPath.through_exact.mpr ⟨nz,(cells_eq (fun _ _ => same _ (Nat.le_trans good.window.1
    (Nat.le_add_right _ _)))).trans words⟩

theorem pathname (s : St) :
    HostPath.pathname (load s).mem ((load s).regs R.path) ((load s).regs R.mode) =
    HostPath.pathname s.mem (s.mem 50001) (s.mem 50000) := by
  apply Option.eq_of_eq_some
  intro a
  rw [HostPath.pathname_exact,HostPath.pathname_exact]
  exact ⟨valid (fun i hi => (load_frame s i (by omega)).symm),
    valid (fun i hi => load_frame s i (by omega))⟩

def diag (m : Mem) : Nat := if HostPath.Header m then 2 else 1

private theorem path_frame {s t : St} {es : List Event} (post : Path.Post (load s) t es)
    (i : Nat) (off : Caller i) : Keeps s t es i := by
  have := off.slots; have := off.status; have := off.paths
  exact (Keeps.silent (load_frame s i off.status)).trans
    (post.keeps i (by omega) (by omega) (by omega) (by omega))

private theorem path_report {s t : St} {es : List Event} (post : Path.Post (load s) t es) :
    report t.mem = .fail 2 := by
  rw [report,(post.keeps 50005 (by decide) (by decide) (by decide) (by decide)).frame,
    (post.keeps 50006 (by decide) (by decide) (by decide) (by decide)).frame,post.diag,
    (post.keeps 50008 (by decide) (by decide) (by decide) (by decide)).frame]
  rfl

/-- Bad requests halt without even a packing command. -/
theorem reject (s : St) (bad : HostPath.request s.mem = none) :
    ∃ t, Run B.entry s B.halt t [] ∧ report t.mem = .fail (diag s.mem) ∧
      ∀ i, Caller i → t.mem i = s.mem i := by
  have start := run s
  by_cases header : HostPath.Header s.mem
  · rw [HostPath.request,ite_eq_left header] at bad
    rw [dest,ite_eq_left header] at start
    obtain ⟨t,es,steps,records,post⟩ := Path.run (load s)
    rw [Path.target,pathname,bad] at steps
    rw [Path.actions,pathname,bad] at records
    have empty : es = [] := List.eq_nil_of_length_eq_zero records.length
    subst es
    rw [diag,ite_eq_left header]
    exact ⟨_,start.thenSilent steps,path_report post,fun i off => (path_frame post i off).frame⟩
  · rw [dest,ite_eq_right header] at start
    rw [diag,ite_eq_right header]
    exact ⟨_,start,rfl,fun i off => load_frame s i off.status⟩

def dispatch (m : Mem) : Cursor := if m 50000 ≤ 2 then B.input else B.measure

def packs (m : Mem) (a : Parts) := Path.packs (m 50001) (m 50000) a

structure Entry (s : St) (a : Parts) (t : St) (es : List Event) : Prop where
  request : HostPath.request s.mem = some a
  mode : t.regs R.mode = s.mem 50000
  data : t.regs R.data = s.mem 50002
  size : t.regs R.size = s.mem 50003
  width : t.regs R.width = s.mem 50004
  cwd : t.regs R.parent = LinuxMetadata.atCwd
  packed : Path.Packed (load s) t a
  status : report t.mem = .fail 2
  keeps : ∀ i, Caller i → Keeps s t es i

theorem accept (s : St) (a : Parts) (good : HostPath.request s.mem = some a) :
    ∃ t es, Run B.entry s (dispatch s.mem) t es ∧ Records es (packs s.mem a) ∧ Entry s a t es := by
  have start := run s
  have header := (HostPath.request_exact.mp good).1
  rw [dest,ite_eq_left header] at start
  have path : HostPath.pathname (load s).mem ((load s).regs R.path) ((load s).regs R.mode) = some a := by
    rw [pathname]; rwa [HostPath.request,ite_eq_left header] at good
  obtain ⟨u,es,steps,records,post⟩ := Path.run (load s)
  rw [Path.target,path] at steps
  rw [Path.actions,path] at records
  let t := setReg u R.parent LinuxMetadata.atCwd
  have mode : u.regs R.mode = s.mem 50000 := post.mode
  have tail : Run B.dispatch u (dispatch s.mem) t [] := by
    rw [dispatch,←mode]
    split
    · rename_i input; exact .assign (.no (decide_eq_false (Nat.not_lt.mpr input)) .refl)
    · rename_i write; exact .assign (.yes (decide_eq_true (Nat.lt_of_not_ge write)) .refl)
  have packed := post.success a path
  refine ⟨_,_,(start.trans steps).thenSilent tail,records,good,mode,post.data,post.size,post.width,rfl,
    ?_,path_report (s := s) (t := u) post,?_⟩
  · exact ⟨packed.name,packed.low,packed.high,packed.head,packed.dot,packed.input,packed.parent,
      packed.base,packed.words⟩
  · intro i off
    have kept := path_frame post i off
    exact ⟨kept.frame,kept.before⟩

end Header
end FormLang.Stage2.HostedFile
