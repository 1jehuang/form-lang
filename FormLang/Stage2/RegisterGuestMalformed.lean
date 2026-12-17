import FormLang.Stage2.RegisterGuestSyntax
import FormLang.Stage2.RegisterGuestMalformedStore
import FormLang.Stage2.RegisterGuestMalformedVector
import FormLang.Stage2.RegisterGuestPassSource

/-!
# Rejection of every unparsed body in the running register assembler

Step only over the spelled prefix. If even a spelled line there runs out
of scratch or output space, its own guard supplies the refusal. Otherwise
recognizing the physical tag of the first bad line forces a real syntax
failure. No output test, parser replay or successful prefix is required.
-/
namespace FormLang.Stage2.RegisterGuest.Body
open NamedParse (Names Bytes gotoKey ifKey)
open NamedControl (MarkedRow Cmd ptr)
open NamedVector (Stmt)
open SelfHost
open Dispatch
open SelfHost.Stage1

variable {d : Dict} {ns vs : Names} {ts : MarkedRow} {s t : St} {c : Stmt ns.length vs.length}
variable {rs : List MarkedRow} {n m entry : Nat} {r : Stmt n m} {rows : List Wire.Row}
  {ws : List Nat} {tab : NamedControl.Table} {names : List Bytes}
variable {ss : List (Stmt ns.length vs.length)}
open Pass (Rejected)

theorem bad_home (a : Input d ns vs ts s) (home : Home s) (clean : Clean ts)
    (bad : Invalid ns vs ts) : Refusal s := by
  by_cases nz : s.mem (Dispatch.tag s + 3) = 0
  · exact ⟨_,unknown home nz,rfl,rfl⟩
  by_cases large : 33 ≤ s.mem (Dispatch.tag s + 3)
  · refine refused (Dispatch.vector home large) rfl (vector_assignment_malformed (s := start s)
      a.sym a.tape clean a.lo a.pc a.count rfl home.tight home.high large ?_)
    rintro ⟨v,spell⟩; exact bad ⟨.vector v,spell⟩
  exact scalar_bad a home nz (by omega) clean bad

theorem bad_name (a : Input d ns vs ts s) (name : Dispatch.Name s) (clean : Clean ts)
    (bad : Invalid ns vs ts) (limit : pos s + 3 * ts.length < 2000000) : Refusal s := by
  by_cases colon : s.mem (pos s + 3) = 58
  · exact label_bad a name colon clean bad limit
  by_cases go : Dispatch.tag s = s.mem 1500006
  · exact goto_bad a name colon go clean bad
  by_cases test : Dispatch.tag s = s.mem 1500003
  · exact if_bad a name colon go test clean bad
  exact bad_home a ⟨name,colon,go,test⟩ clean bad

theorem bad_line (a : Input d ns vs ts s) (prior : s.regs R.pc < 75536) (clean : Clean ts)
    (bad : Invalid ns vs ts) (limit : pos s + 3 * ts.length < 2000000) : Refusal s := by
  have h : Dispatch.Line s := ⟨a.lf,prior⟩
  have more : Dispatch.tag s ≠ 0 := by
    cases ts with
    | nil => exact Nat.ne_of_gt a.tape.1.positive
    | cons => exact Nat.ne_of_gt a.tape.1.positive
  by_cases tight : s.mem (pos s + 1) = 0
  · by_cases store : Dispatch.tag s = 91
    · exact refused (store_edge h store tight) rfl (store_malformed (s := start s) a.sym a.tape
        clean a.lo a.pc a.count tight store bad)
    by_cases low : Dispatch.tag s < 2000000
    · refine ⟨start s,(dispatch h more tight).trans (Run.assign ?_),rfl,rfl⟩
      exact Run.no (decide_eq_false store) (Run.yes (l := .halt) (decide_eq_true low) Run.refl)
    exact bad_name a ⟨h,by omega,tight⟩ clean bad limit
  · refine ⟨Dispatch.read s,?_,rfl,rfl⟩
    refine Run.no (decide_eq_false (not_not_intro a.lf)) (Run.assign ?_)
    refine Run.no (decide_eq_false (Nat.not_le.mpr prior)) (Run.assign ?_)
    exact Run.no (decide_eq_false more) (Run.yes (l := .halt) (decide_eq_true tight) Run.refl)

theorem malformed (f : Frame d ns vs rs s entry rows ws) (space : Space rows ws)
    (clean : ∀ ts ∈ rs, Clean ts) (bad : ¬∃ ss, NamedVector.Body ns vs rs ss) : Rejected B.next_line s := by
  induction rs generalizing s rows ws with
  | nil => exact False.elim (bad ⟨[],trivial⟩)
  | cons ts rs ih =>
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp clean
    by_cases line : ∃ c, NamedVector.Form ns vs ts c
    · obtain ⟨c,form⟩ := line
      rcases f.progress space form with ⟨t,a⟩ | halt
      · have rest : ¬∃ ss, NamedVector.Body ns vs rs ss := by
          rintro ⟨ss,spell⟩; exact bad ⟨c :: ss,form,spell⟩
        exact (ih a.next (space.advance c) tail rest).prepend a.step.path
      · exact halt
    by_cases prior : s.regs R.pc < 75536
    · have endLt := f.end_lt
      rw [Pass.lines_cons,List.length_append] at endLt
      exact (bad_line (f.line space prior) prior head line (by omega)).rejected f.split f.total
    · exact f.full (by omega)


/-- No vector action has a spelling when the vector bank is empty. -/
theorem only_controls {body : List (Stmt ns.length 0)} (form : NamedVector.Body ns [] rs body) :
    ∃ cs, NamedControl.Body ns rs cs := by
  induction rs generalizing body with
  | nil => exact ⟨[],trivial⟩
  | cons ts rs ih =>
    cases body with
    | nil => contradiction
    | cons stmt ss =>
      obtain ⟨one,rest⟩ := form
      obtain ⟨cs,tail⟩ := ih rest
      cases stmt with
      | control cmd => exact ⟨cmd :: cs,one,tail⟩
      | vector v =>
        change NamedVector.Spells ns [] ts v at one
        obtain ⟨i,_⟩ := NamedVector.Spells.witness one
        exact Fin.elim0 i

private theorem tail_clean {lines : List MarkedRow} (decl : Declares lines ns vs rs)
    (h : ∀ r ∈ lines, Pass.Clean r) : ∀ r ∈ rs, Clean r := by
  have all : ∀ r ∈ rs, Pass.Clean r := by
    cases decl with
    | scalar => exact (List.forall_mem_cons.mp h).2
    | vector => exact (List.forall_mem_cons.mp (List.forall_mem_cons.mp h).2).2
  intro r hit t mem eq
  have lex := all r hit _ (List.mem_map.mpr ⟨t,mem,rfl⟩)
  change Pass.Lexeme t.1 at lex
  rw [eq] at lex; exact lex

variable {xs : Bytes}

private theorem parse_body {lines : List MarkedRow} (decl : Declares lines ns vs rs)
    (lex : NamedControl.rows ts = lines) (span : NamedParse.Span xs)
    (track : NamedControl.Tracks false false xs ts) (form : NamedVector.Body ns vs rs ss) :
    (∃ p, NamedControl.Parsed xs p) ∨ (∃ p, NamedVector.Parsed xs p) := by
  cases decl with
  | @scalar hd rs ns tight read _ =>
    obtain ⟨spell,valid⟩ := (NamedParse.readHeader_iff _ _).mp read
    obtain ⟨cs,body⟩ := only_controls form
    exact .inl ⟨⟨ns,cs⟩,span,valid,ts,hd,rs,track,lex,tight,spell,body⟩
  | @vector hd vd rs bank tight read =>
    obtain ⟨first,second⟩ := (NamedVector.readDecls_iff _ _ _).mp read
    exact .inr ⟨⟨bank,ss⟩,span,ts,track,hd,vd,rs,lex,tight,first,second,form⟩

/-- Includes invalid scans and headers, and the body case when neither
source grammar parses. A hidden suffix after NUL is not part of this input. -/
theorem syntax_reject (visible : ∀ c ∈ xs, c ≠ 0) (input : At s.mem 524288 (xs ++ [0]))
    (scalar : ¬∃ p, NamedControl.Parsed xs p) (vector : ¬∃ p, NamedVector.Parsed xs p) :
    Rejected B.entry s := by
  rcases declaration_result visible input with ⟨ns,vs,rs,d,t,⟨stream,scan,decl⟩,path,a⟩|⟨_,bad⟩
  · obtain ⟨span,track⟩ := NamedControl.scan_iff.mp scan
    have clean := tail_clean decl (Pass.clean_rows track)
    refine Rejected.prepend (malformed (begin_frame a) (space_init vs) clean ?_) path
    rintro ⟨ss,form⟩
    exact vector ((parse_body decl rfl span track form).resolve_left scalar)
  · exact bad

end FormLang.Stage2.RegisterGuest.Body
