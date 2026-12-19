import FormLang.Stage2.HostedProofOutput
import FormLang.Stage2.HostedProofReceipts

/-! Slot 21's complete chronological dialogue. Each `cons` is a committed
job, in declaration stream order, including any reports. A parser/frame
fault stops before reset/restage. A checker fault stops after exactly one
checking call and before printing anything for the rejected job. -/
namespace FormLang.Stage2.HostedProof
open SelfHost ProofDriver ProofJobs

abbrev ParseCall (h : RAM) (io : Ports) (j : Job) :=
  Dispatch (parser j.kind) (parserInput h j) (parsed h io j)

abbrev CheckCall (h : RAM) (io : Ports) (j : Job) :=
  Dispatch (parser j.kind + 1) (restore h (frame h io j)) (checked h io j)

inductive Ordered (h : RAM) (io : Ports) : Nat → List Job → List Event → Prop where
  | nil {a} : Ordered h io a [] []
  | reject {a j r p} : j.valid (large (h 12012)) = true → precheck h io j ≠ 0 →
      Reset r → ParseCall h io j p → Ordered h io a [j] [r,p]
  | decline {a j r p u c} : j.valid (large (h 12012)) = true → precheck h io j = 0 →
      attempt h io j ≠ none → Reset r → ParseCall h io j p → Reset u → CheckCall h io j c →
      Ordered h io a [j] [r,p,u,c]
  | cons {a j js r p u c logs es} : j.valid (large (h 12012)) = true → attempt h io j = none →
      Reset r → ParseCall h io j p → Reset u → CheckCall h io j c → Reports h j a logs →
      Ordered h io (nextAt a j) js es → Ordered h io a (j :: js) (r :: p :: u :: c :: (logs ++ es))

variable {h : RAM} {io : Ports} {a : Nat} {j : Job} {js : List Job} {es : List Event}

theorem Ordered.parse (ord : Ordered h io a js es) (hit : j ∈ js) :
    ∃ e ∈ es, Dispatch (parser j.kind) (parserInput h j) (parsed h io j) e := by
  induction ord with
  | nil => contradiction
  | reject _ _ _ parsed | decline _ _ _ _ parsed _ _ =>
    cases List.mem_singleton.mp hit
    exact ⟨_,.tail _ (.head _),parsed⟩
  | cons _ _ _ parsed _ _ _ _ ih =>
    rcases List.mem_cons.mp hit with rfl | later
    · exact ⟨_,.tail _ (.head _),parsed⟩
    obtain ⟨e,mem,ok⟩ := ih later
    exact ⟨e,.tail _ (.tail _ (.tail _ (.tail _ (List.mem_append_right _ mem)))),ok⟩

theorem Ordered.check (ord : Ordered h io a js es) (hit : j ∈ js) (ok : precheck h io j = 0) :
    ∃ e ∈ es, Dispatch (parser j.kind + 1) (restore h (frame h io j)) (checked h io j) e := by
  induction ord with
  | nil => contradiction
  | reject _ bad _ _ => cases List.mem_singleton.mp hit; contradiction
  | decline _ _ _ _ _ _ called =>
    cases List.mem_singleton.mp hit
    exact ⟨_,.tail _ (.tail _ (.tail _ (.head _))),called⟩
  | cons _ _ _ _ _ called _ _ ih =>
    rcases List.mem_cons.mp hit with rfl | later
    · exact ⟨_,.tail _ (.tail _ (.tail _ (.head _))),called⟩
    obtain ⟨e,mem,actual⟩ := ih later
    exact ⟨e,.tail _ (.tail _ (.tail _ (.tail _ (List.mem_append_right _ mem)))),actual⟩

/-- Observations at `halt`. `Run` is a separate path premise/conclusion,
so these observations also apply to the associated lowered and native runs. -/
structure Executed (h : RAM) (io : Ports) (t : St) (es : List Event) : Prop where
  same : Preserved h t.mem
  checked : t.regs R.checked = (run h io).total
  status : At t.mem 12005 (ProofDriver.status (h 12000) (run h io))
  ordered : Ordered h io (h 12000) (run h io).seen es
  /-- A rejected job may have provisional results. Only a successful return
  exposes the fold over the exact visited inputs, starting with zeros. -/
  receipts : (run h io).fault = none →
    SameResults ((run h io).seen.foldl (Guards.mark h io) (fun _ => 0)) t.mem

end FormLang.Stage2.HostedProof
