import FormLang.Stage2.HostedFileOpenCreate
import FormLang.Stage2.HostedFileOpenName

/-!
# Slot 20: checked execution from `directory` to the stage-write cut

Lines 201 to 290 of `bootstrap/files.form`, including both trips through
the shared stat code. `run` derives the reached continuation, call and
transfer sequence, status and live state from bounded replies. It does not
assume a successful lookup, a fresh sibling or a regular descriptor. The
interpretation of the observations as a stable filesystem and the kernel's
side effects remain external to this checked guest execution.
-/
namespace FormLang.Stage2.HostedFile.Open
open HostPort

variable {s t u : St} {o : OpenReplies} {es fs : List Event}

private theorem retained_live {i : Fin 21} (h : Retained i) : Live i ∧ CreateLive i := by
  rcases h with low | rfl | rfl
  · have off : ∀ j : Fin 21, 6 ≤ j.val → i ≠ j := by omega
    exact ⟨⟨off _ (by decide),off _ (by decide),off _ (by decide),off _ (by decide)⟩,
      off _ (by decide),off _ (by decide),off _ (by decide)⟩
  · unfold Live; decide
  · unfold Live; decide

private structure TailPost (s : St) (o : OpenReplies) (t : St) (es : List Event) : Prop where
  reg : ∀ i, Live i → CreateLive i → t.regs i = s.regs i
  keeps : Frame s t es
  error : t.mem 50007 = 7
  fd : o.random.rc = 16 → t.regs R.fd = o.create.rc
  data : o.random.rc = 16 → StageBytes s o.random t.mem
  before : ∀ e ∈ es, e.command = 4 → StageSite e → StageBytes s o.random e.before
  opened : o.random.rc = 16 → o.create.rc ≤ 2147483647 → t.regs R.created = 0 ∧
    t.mem 54000 = o.initial.fields.id.1 ∧ t.mem 54001 = o.initial.fields.id.2

private theorem tail_post (n : NamePost s o.random t es) (full : o.random.rc = 16)
    (c : CreatePost t o u fs) : TailPost s o u (es ++ fs) := by
  refine ⟨fun i live kept => (c.reg i kept).trans (n.reg i live), Frame.trans n.keeps c.frame,
    (c.keeps (i := 50007) (by decide) (by decide) (by decide)).frame.trans n.error,
    fun _ => c.fd,fun _ => c.data (n.data full),?_,fun _ => c.opened⟩
  intro e he cmd site
  rcases List.mem_append.mp he with left | right
  · exact False.elim (n.earlier e left cmd site)
  · exact c.before (n.data full) right

private theorem tail_run (s : St) (o : OpenReplies) (parent : s.regs R.parent = o.directory.rc)
    (lo : 100000 ≤ s.regs R.name) (hi : s.regs R.name < 10000000) :
    ∃ t es, Run B.stage_name s (if o.random.rc ≠ 16 then B.close_parent else createTarget o) t es ∧
      Records es (nameActions s o.random ++ (if o.random.rc ≠ 16 then [] else createActions o)) ∧
      TailPost s o t es := by
  obtain ⟨t,es,first,ops,n⟩ := name_run s o.random lo hi
  by_cases bad : o.random.rc ≠ 16
  · rw [ite_eq_left bad] at first
    rw [ite_eq_left bad, ite_eq_left bad, List.append_nil]
    exact ⟨_,_,first,ops,fun i live _ => n.reg i live,n.keeps,n.error,
      fun eq => False.elim (bad eq), n.data,
      fun e he cmd site => False.elim (n.earlier e he cmd site),fun eq => False.elim (bad eq)⟩
  rw [ite_eq_right bad] at first
  rw [ite_eq_right bad, ite_eq_right bad]
  have pin := (n.reg R.parent (by unfold Live; decide)).trans parent
  obtain ⟨u,fs,last,more,c⟩ := create_run t o pin
  exact ⟨_,_,first.trans last,ops.append more,tail_post n (by omega) c⟩

private theorem check_stop (h : CheckPost s o t es) (stop : ¬ Naming s o) : Post s o t es := by
  refine ⟨h.reg,h.keeps,h.parent,h.error.trans (ite_eq_right stop).symm,
    fun go => False.elim (stop go),fun go => False.elim (stop go),fun go => False.elim (stop go),
    fun go => False.elim (stop go.1),fun go => False.elim (stop go.1),?_,
    fun go => False.elim (stop go.1.1),fun go => False.elim (stop go.1.1),
    fun go => False.elim (stop go.1.1)⟩
  exact fun e he cmd site => False.elim (h.earlier e he cmd site)

/-- Pinning and stat do not change the basename register or the memory
word at that register. Thus the name and command source are functions of
our entry state, not of a postulated saved first byte. -/
private theorem check_names (h : CheckPost s o t es) (lo : 100000 ≤ s.regs R.name) :
    src t = src s ∧ stage t o.random = stage s o.random := by
  have reg := h.reg R.name (by decide)
  have kept := (h.keeps (i := s.regs R.name) (by omega) (by omega) (by omega)).frame
  simp only [src,stage,basename,reg,kept,and_self]

private theorem complete (h : CheckPost s o t es) (go : Naming s o)
    (name : stage t o.random = stage s o.random) (n : TailPost t o u fs) :
    Post s o u (es ++ fs) := by
  have old := h.saved go
  refine ⟨?_, Frame.trans h.keeps n.keeps, (n.reg R.parent (by unfold Live; decide) (by decide)).trans h.parent,
    n.error.trans (ite_eq_left go).symm,
    fun _ => (n.reg R.prior (by unfold Live; decide) (by decide)).trans old.1,
    fun _ reg => (n.reg R.dev (by unfold Live; decide) (by decide)).trans (old.2 reg).1,
    fun _ reg => (n.reg R.ino (by unfold Live; decide) (by decide)).trans (old.2 reg).2,
    fun ok => n.fd ok.2, ?_, ?_, fun ok => (n.opened ok.1.2 ok.2).1,
    fun ok => (n.opened ok.1.2 ok.2).2.1, fun ok => (n.opened ok.1.2 ok.2).2.2⟩
  · intro i live
    obtain ⟨a,b⟩ := retained_live live
    exact (n.reg i a b).trans (h.reg i live)
  · intro ok
    simpa only [StageBytes, name] using n.data ok.2
  · intro e he cmd site
    rcases List.mem_append.mp he with left | right
    · exact False.elim (h.earlier e left cmd site)
    · simpa only [StageBytes, name] using n.before e right cmd site

/-- Every write-mode opening, with arbitrary directory, target, getrandom,
exclusive-create and descriptor observations. Only reached replies count. -/
theorem run (s : St) (o : OpenReplies) (writing : 2 < s.regs R.mode) (_mode : s.regs R.mode ≤ 5)
    (cwd : s.regs R.parent = LinuxMetadata.atCwd) (lo : 100000 ≤ s.regs R.name)
    (hi : s.regs R.name < 10000000) :
    ∃ t es, Run B.directory s (target s o) t es ∧ Records es (actions s o) ∧ Post s o t es := by
  obtain ⟨t,es,first,ops,h⟩ := check_run s o writing cwd
  by_cases go : Naming s o
  · rw [ite_eq_left go] at first
    have name := h.reg R.name (by decide)
    obtain ⟨u,fs,last,more,n⟩ := tail_run t o h.parent (by omega) (by omega)
    obtain ⟨srcEq,nameEq⟩ := check_names h lo
    have same : nameActions t o.random = nameActions s o.random := by
      rw [nameActions,nameActions,srcEq,nameEq]
    rw [same] at more
    rw [target, ite_eq_right (Nat.not_lt_of_ge go.1), ite_eq_left go.2, actions, ite_eq_left go]
    exact ⟨_,_,first.trans last,ops.append more,complete h go nameEq n⟩
  · rw [ite_eq_right go] at first
    rw [actions, ite_eq_right go, List.append_nil]
    exact ⟨_,_,first,ops,check_stop h go⟩

end FormLang.Stage2.HostedFile.Open
