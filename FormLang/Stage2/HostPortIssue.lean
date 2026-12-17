import FormLang.Stage2.HostPortRealized

/-!
# Reach a later command after realizing the preceding services

Split at an occurrence, not a command number. The seven instructions
ending the prefix execute the port store, comparison and untaken branch.
The real CALL pushes its continuation. No service return is presumed.
-/
namespace FormLang.Stage2.HostPort
open Artifact (Bytes)
open LinuxExec (State place)

variable {checked : Bool} {code : List Isa.Instr} {pc dst : Int} {s t : Isa.MSt}
  {pre es fs : List Event} {ev : Event}

theorem Trace.at_event (path : Trace checked code pc s dst t es) (eq : es = pre ++ ev :: fs) :
    ∃ j u a b, Trace checked code pc s j u pre ∧ Isa.fetch code j = some (.basic (.st a b)) ∧
      u.regs a = 9999 ∧ ev = ⟨u.regs b,Isa.upd u.mem 9999 (u.regs b),ev.after⟩ ∧
      Trace checked code (j+1) {u with mem := ev.after} dst t fs := by
  induction path generalizing pre with
  | refl => simp at eq
  | step get ok _ ih =>
    obtain ⟨_,_,_,_,before,more⟩ := ih eq
    exact ⟨_,_,_,_,.step get ok before,more⟩
  | @port j u a b _ _ _ get hit after tail ih =>
    cases pre with
    | nil =>
      obtain ⟨rfl,rfl⟩ := List.cons.inj eq
      exact ⟨j,u,a,b,.refl,get,hit,rfl,tail⟩
    | cons e pre =>
      obtain ⟨rfl,next⟩ := List.cons.inj eq
      obtain ⟨_,_,_,_,before,more⟩ := ih next
      exact ⟨_,_,_,_,.port get hit after before,more⟩

variable {bs : Bytes} {w : Window} {initial x : State} {id start : Nat}
  {service : Service} {body : Implementation} {history : List Event}

/-- A resumable physical request. The tail is a checked ISA trace, not
an implementation of the current event. -/
structure Issued (bs : Bytes) (w : Window) (service : Service) (body : Implementation)
    (history : List Event) (initial : State) (code : List Isa.Instr) (start : Nat)
    (pc : Int) (x : State) (dst : Int) (t : Isa.MSt) (pre : List Event) (ev : Event)
    (fs : List Event) : Prop where
  call : ∃ j u caller,
    Realized bs w service body history (place start pc) x (place start j+31) caller pre ∧
    Sent w initial u ev caller ∧ Site bs (place start j) ∧
    Request bs w ev (place start j) (push w (place start j) caller) ∧
    (∃ d, fetchCall bs (place start j+31) = some d ∧
      HostPort.call w.env (place start j+31) caller d = some (0x180,push w (place start j) caller)) ∧
    place start (j+1) = place start j + 40 ∧
    Trace true code (j+1) {u with mem := ev.after} dst t fs

theorem Installed.issue (g : Installed bs id start code) (stack : Stack w)
    (path : Trace true code pc s dst t (pre ++ ev :: fs)) (rel : Rel w initial s x)
    (events : Fragment service history pre) (provide : Provides bs w body history pre) :
    Issued bs w service body history initial code start pc x dst t pre ev fs := by
  obtain ⟨j,u,a,b,before,get,hit,eq,tail⟩ := path.at_event (pre := pre) rfl
  obtain ⟨v,ran,post⟩ := g.realized stack before rel events provide
  obtain ⟨supportedRow,_,lo,hi,wire⟩ := g.fetched get
  have site : Site bs (place start j) := ⟨lo,hi,_,_,supportedRow,wire⟩
  have block := store_block lo supportedRow wire
  simp only [LinuxSeed.supported,decide_eq_true_eq] at supportedRow
  obtain ⟨caller,steps,sent⟩ := send block post supportedRow.1 supportedRow.2 hit ev.after
  have issued : Sent w initial u ev caller := eq.symm ▸ sent
  have full := ran.trans (.silent steps)
  rw [List.append_nil] at full
  exact ⟨j,u,caller,full,issued,site,issued.request stack site,
    issued.called stack site,LinuxExec.place_next start (Isa.fetch_some get).1,tail⟩

end FormLang.Stage2.HostPort
