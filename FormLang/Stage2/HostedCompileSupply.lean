import FormLang.Stage2.HostedCompileTranslate
import FormLang.Stage2.HostedCompilePacket
import FormLang.Stage2.HostedCompileJobs
import FormLang.Stage2.HostedCompileInvariant

/-!
# From the returned module to the single Sys input

The normal internal ELF path. Slot 16 has returned a decoded module in
its guest window. The pending proof program is never replaced with the
Sys translation. For language 1 the plan is still empty from the entry
clear, not read from an uninitialized assembler reply.
-/
namespace FormLang.Stage2.HostedCompile
open SelfHost SelfHost.Stage1
open ProofDriver (RAM read read_at read_eq write)
open LinuxSeed (verify)
open RegisterGuest (Produced translation visible)
open NamedScalar (sysA)
open HostedProof (Guest Dispatch)

variable {seed : Artifact.Bytes} {s t : St} {xs cs ws : List Nat} {code : List Isa.Instr}
  {r d : Event} {g m : RAM} {es fs : List Event}
open ProofSource (Plan)
open ProofGate (From Files)

variable {files : Files} {p : Plan} {u : St}

structure ModuleReady (p : Plan) (s : St) : Prop extends Jobs.Input p s where
  image : s.regs R.image = 18874368
  ext : s.regs R.ext ≠ 0
  internal : s.mem 131 = 0
  mode : s.mem 12012 = 524288
  clear : s.mem 8500000 = 0

def supply (p : Plan) : Option (List Nat × List Nat) :=
  if p.source.program = [] then none
  else if p.source.language = 1 then some ([],p.source.program)
  else translation p.source.program

def beforeRaw (p : Plan) : List Nat := if p.source.language = 1 then [] else [1,8]

structure Supplied (p : Plan) (s : St) (ws cs : List Nat) : Prop where
  input : Raw.Input s cs
  text : Text cs
  internal : s.mem 131 = 0
  kind : s.regs R.kind = 1
  image : s.regs R.image = 18874368
  ext : s.regs R.ext ≠ 0
  pending : Pending p s.mem
  bound : ws.length ≤ 65536
  split : s.mem 8500000 = ws.length
  plan : At s.mem 8500003 ws

theorem Jobs.Copied.assembly (copy : Jobs.Copied p s t)
    (src : From true files p) (more : p.source.program ≠ []) (lang : p.source.language ≠ 1) :
    Assemble.Input t p.source.program := by
  have flag := copy.language
  rw [copy.serial] at flag
  exact ⟨copy.base,copy.serial,flag.trans ((Jobs.bounds src).language.resolve_left lang),
    copy.text,copy.n,List.length_pos_iff.mpr more,(Jobs.bounds src).program⟩

theorem ModuleReady.select_framed (pre : ModuleReady p s) (ok : verify seed = true)
    (src : From true files p) (yes : supply p = some (ws,cs)) :
    ∃ u es, Run B.after_242 s B.raw u es ∧ Locals seed es ∧ es.map HostPort.Event.command = beforeRaw p ∧
      Resolve.Arguments s u ∧ Supplied p u ws cs := by
  unfold supply at yes
  split at yes
  · cases yes
  rename_i more
  obtain ⟨t,path,copy⟩ := Jobs.language src pre.toInput more
  have args : Resolve.Arguments s t := by
    intro i cell
    unfold Resolve.DriverWord at cell
    exact copy.low (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have pending := copy.pending pre.mode
  have ctrl : t.mem 131 = 0 :=
    (copy.low (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans pre.internal
  have ext : t.regs R.ext ≠ 0 := copy.ext ▸ pre.ext
  have text : Text p.source.program := (Jobs.bounds src).text
  split at yes
  · rename_i lang
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj yes)
    have flag := copy.language.trans lang
    rw [copy.serial] at flag
    have bypass := Assemble.raw t copy.serial flag
    exact ⟨t,[],path.thenSilent bypass,(fun _ h => nomatch h),by simp [beforeRaw,lang],args,
      ⟨copy.base,copy.text,copy.n,List.length_pos_iff.mpr more,(Jobs.bounds src).program⟩,
      text,ctrl,copy.kind,copy.image.trans pre.image,ext,pending,by decide,
      (copy.high src (by decide)).trans pre.clear,At_nil _ _⟩
  rename_i lang
  obtain ⟨code,produced,rfl⟩ := RegisterGuest.translation_iff.mp yes
  obtain ⟨u,es,step,calls,order,ready,bytes⟩ := Assemble.accept ok (copy.assembly src more lang)
    (fun c hit => Nat.lt_trans (text.fits c hit) (by decide)) (by rwa [text.visible])
    (ws := ws) (code := code)
  have low (i : Nat) (lo : 12000 ≤ i) (hi : i < 2100000) : u.mem i = t.mem i :=
    ready.low i (by omega) (by omega) (by omega)
  refine ⟨_,_,Run.silentThen path step,calls,by rwa [beforeRaw,ite_eq_right lang],
    args.trans (by
      intro i cell
      unfold Resolve.DriverWord at cell
      exact ready.low i (by omega) (by omega) (by omega)),
    ⟨ready.base.trans copy.base,ready.text,ready.n,ready.pos,ready.bound⟩,bytes,
    (ready.low _ (by decide) (by decide) (by decide)).trans ctrl,ready.kind.trans copy.kind,
    ready.image.trans (copy.image.trans pre.image),?_,pending.keep src low,ready.planBound,ready.split,ready.plan⟩
  rwa [ready.ext]

theorem ModuleReady.select (pre : ModuleReady p s) (ok : verify seed = true)
    (src : From true files p) (yes : supply p = some (ws,cs)) :
    ∃ u es, Run B.after_242 s B.raw u es ∧ Locals seed es ∧ es.map HostPort.Event.command = beforeRaw p ∧
      Supplied p u ws cs := by
  obtain ⟨_,_,path,calls,order,_,input⟩ := pre.select_framed ok src yes
  exact ⟨_,_,path,calls,order,input⟩

theorem ModuleReady.denied_framed (pre : ModuleReady p s) (ok : verify seed = true)
    (src : From true files p) (no : supply p = none) :
    ∃ u es, Run B.after_242 s B.halt u es ∧ Locals seed es ∧ Resolve.Arguments s u ∧
      (if p.source.program = [] then es = [] ∧ u.mem 75 = 34
       else es.map HostPort.Event.command = [1,8] ∧ u.mem 75 = 35) := by
  by_cases empty : p.source.program = []
  · obtain ⟨_,path,copy⟩ := Jobs.refuse src pre.toInput empty
    refine ⟨_,_,path,(fun _ h => nomatch h),?_,by rw [ite_eq_left empty]; exact ⟨rfl,copy.status⟩⟩
    intro i cell
    unfold Resolve.DriverWord at cell
    exact copy.low (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  rw [supply,ite_eq_right empty] at no
  split at no
  · cases no
  rename_i lang
  obtain ⟨_,path,copy⟩ := Jobs.language src pre.toInput empty
  have text : Text p.source.program := (Jobs.bounds src).text
  obtain ⟨_,_,step,calls,order,status,low⟩ := Assemble.reject_framed ok (copy.assembly src empty lang)
    (fun c hit => Nat.lt_trans (text.fits c hit) (by decide)) (by rwa [text.visible])
  refine ⟨_,_,Run.silentThen path step,calls,?_,by rw [ite_eq_right empty]; exact ⟨order,status⟩⟩
  intro i cell
  unfold Resolve.DriverWord at cell
  exact (low i (by omega) (by omega) (by omega)).trans
    (copy.low (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))

theorem ModuleReady.denied (pre : ModuleReady p s) (ok : verify seed = true)
    (src : From true files p) (no : supply p = none) :
    ∃ u es, Run B.after_242 s B.halt u es ∧ Locals seed es ∧
      (if p.source.program = [] then es = [] ∧ u.mem 75 = 34
       else es.map HostPort.Event.command = [1,8] ∧ u.mem 75 = 35) := by
  obtain ⟨_,_,path,calls,_,status⟩ := pre.denied_framed ok src no
  exact ⟨_,_,path,calls,status⟩

end FormLang.Stage2.HostedCompile
