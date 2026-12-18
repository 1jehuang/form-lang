import FormLang.Stage2.HostPortNestedReturn

/-!
# Checked private host-to-host invocation on the verified Linux seed

The port request determines the physical nested entry before any response
is selected. A checked inner `Trace`, its chronological contract and actual
service providers suffice to derive the nested RET, the launcher epilogue,
and the outer `CheckedIO.Endpoint`. No inner service, termination or
source-level safety result is inferred merely from a slot number.

As for `LinuxExec`, RX is immutable and separate from ordinary translated
RAM. The sequential model excludes intervening faults, signals, CET, MMIO,
other agents and permission changes. `Deep` supplies actual stack accesses.
`Nested.Isolated` excludes stack aliases on successful translations, even
outside that finite depth. Counts refer to model steps, not cycles.
-/
namespace FormLang.Stage2.HostPort
open Artifact (Bytes)
open LinuxSeed (verify extract hostWords)
open LinuxExec (State returnIP)

variable {bs : Bytes} {w : Window} {d : Deep w 256} {ev : Event} {ip start : Nat}
  {x a b y : State} {code : List Isa.Instr} {t : Isa.MSt} {es : List Event}
  {service : Service} {body : Implementation}

namespace Nested

/-- Execute this reached installation, including the instruction after
its last Form row: the actual RET to 0x33c. The physical start address,
register image and nested translation need not be supplied separately. -/
theorem Start.realized (h : Start bs d ev ip x start a) (get : extract bs ev.command = some code)
    (path : Trace true code 0 (input ev) code.length t es) (contract : Contract service es)
    (provide : Provides bs d.host body [] es) :
    ∃ b, Realized bs d.host service body [] start a returnIP b es ∧
      Returned d.host a (NamedScalar.view 26 t) b :=
  (h.install get).return_realized h.stack h.entry h.rel path contract provide (by decide) rfl

/-- Pre-existing outer event. Only the mapped part of its reply must
agree with the result of the checked inner trace. -/
theorem Start.trace (h : Start bs d ev ip x start a) (stack : Stack w) (iso : Isolated w)
    (get : extract bs ev.command = some code) (path : Trace true code 0 (input ev) code.length t es)
    (contract : Contract service es) (provide : Provides bs d.host body [] es)
    (same : ∀ i, i < hostWords → ev.after i = t.mem i) :
    ∃ b y, Run bs d ev ip x y service body es start a b := by
  obtain ⟨b,run,ret⟩ := h.realized get path contract provide
  exact ⟨b,h.at_event stack iso run ret same⟩

/-- Named-source callers can use the same zero initial bank without
carrying a guessed physical state or alignment to `verified_realized`. -/
theorem Start.named_realized {p : NamedControl.Program} {src : NamedParse.Bytes}
    {out : NamedScalar.State p.names.length} (h : Start bs d ev ip x start a)
    (source : NamedControl.Admitted src p ∧ extract bs ev.command = some p.code)
    (path : SafePath p.body p.body ⟨fun _ => 0,ev.before⟩ [] out es)
    (contract : Contract service es) (provide : Provides bs d.host body [] es) :
    ∃ b, Realized bs d.host service body [] start a returnIP b es ∧ Returned d.host a out b := by
  have homes := source.1.valid.homes
  change SafePath p.body p.body (NamedScalar.view p.names.length (input ev)) [] out es at path
  obtain ⟨_,trace,result⟩ := path.lower source.1.lowered (h.rel.fits homes) contract.replies
  exact (h.install source.2).return_realized h.stack h.entry h.rel trace contract provide homes result

theorem Start.command (h : Start bs d ev ip x start a) : Command ev := by
  obtain ⟨code,g⟩ := h.target
  obtain ⟨bundle,_,file,e,_⟩ := g.module
  have member : ev.command ∈ bundle.modules.map LinuxSeed.Module.slot :=
    List.mem_map.mpr ⟨⟨ev.command,code⟩,(LinuxSeed.extract_exact file).mp e.direct,rfl⟩
  rw [(LinuxSeed.verified_slots h.verified file).1,List.mem_range'] at member
  obtain ⟨i,hi,eq⟩ := member
  have := g.host
  exact ⟨by omega,by omega,fun move => by omega⟩

/-- The external caller contract still chooses which events it permits.
It cannot choose the machine response or any continuation register. -/
theorem Run.action {initial caller : State} {s : Isa.MSt} {outer : Service} {history : List Event}
    (run : Run bs d ev ip (push w ip caller) y service body es start a b)
    (sent : Sent w initial s ev caller) (stack : Stack w) (allowed : outer history ev) :
    Action bs w outer history ev ip caller (push w ip caller) 0x348 y (pop y) ∧
      Rel w initial {s with mem := ev.after} (pop y) := by
  have h := run.launched
  have edge := run.endpoint
  exact ⟨⟨sent.called stack h.request.site,h.request,h.command,allowed,edge.landing,
    edge.effect,edge.pop,edge.pad⟩,sent.resume stack edge.effect⟩

end Nested

/-- End-to-end form with a computed answer: the same request launches the
inner execution and determines the caller's post-RET mapped memory. -/
theorem Request.host_trace (req : Request bs w ev ip x) (ok : verify bs = true)
    (stack : Stack w) (d : Deep w 256) (iso : Nested.Isolated w)
    (lo : 20 ≤ ev.command) (hi : ev.command ≤ 63) (get : extract bs ev.command = some code)
    (path : Trace true code 0 (Nested.input ev) code.length t es)
    (contract : Contract service es) (provide : Provides bs d.host body [] es) :
    ∃ start a b y, Nested.Run bs d {ev with after := t.mem} ip x y service body es start a b := by
  obtain ⟨start,a,h⟩ := req.host_start ok d lo hi
  obtain ⟨b,run,ret⟩ := h.realized get path contract provide
  exact ⟨start,a,b,h.complete stack iso run ret⟩

end FormLang.Stage2.HostPort
