import FormLang.Stage2.HostedCompileReads

/-! Start with just the driver arguments and mounted effects. The same
returned memory that satisfies the mounted read contract must feed both
root copy loops and the following resolution. No independent guest
initialization or trailing-zero assumption is required. -/
namespace FormLang.Stage2.HostedCompile
open SelfHost SelfHost.Stage1 ProofDriver
open LinuxExec.Staging (window)
open LinuxExec (view)
open LinuxSeed (guestWords)
open ProofImports (File Snapshot)
open ProofInbox (cursor records)

variable {files : List File} {xs : List Nat} {a : Nat} {m g : RAM} {s : St}

namespace Resolve
open HostedProof (reply Reset Guest Dispatch guest_reply reply_low)
open Assemble (counter)

variable {i : Nat} {t : St}
open ProofInbox (Path Root suffix cursor records wire Batch ReadCall ReadRounds observations)
open SiblingName (Apart)
open ProofJobs (Cells)
open Artifact (Bytes)

variable {seed : Bytes} {q : Path} {r : Root} {u : St} {more : List File}
open ProofImports (stems)

variable {src imp root : Cells} {e : ProofInbox.Metadata.Inputs} {world : ProofInbox.Directory}
  {es fs : List Event} {obs : ProofInbox.Observations}
open ProofGate (From)
open ProofSource (Plan Planned)
open ProofImports (Resolved)
variable {p : Plan}
open ProofInbox (Directory sibling data limit source)
open ProofInbox.Metadata (Inputs)
open ProofGate.Ingress (Page)
open HostedFile (WriteReplies)
variable {page : Page} {wr : WriteReplies} {ev : Event} {d n : Nat}

structure Away (p : Nat) (xs : Path) : Prop extends Apart p xs where
  body : p + xs.length < 3500000 ∨ 3500000 + 131072 ≤ p

structure Initial (e : Inputs) (r : Root) (s : St) : Prop extends Entry.Input s.mem e.path r where
  follow : e.followRoot = (s.mem 79 == 0)
  internal : s.mem 131 = 0
  pathApart : Away (s.mem 70) e.path
  literalApart : Away (s.mem 1013) suffix

theorem Away.forRoot (h : Away i q) (first : ProofInbox.First (observations e.env) e.path r src) :
    RootCopy.Apart i q r src := by
  have size := first.size
  have room : RootCopy.next r src < 2497152 := first.fits.room
  obtain ⟨⟨_,copy⟩,body⟩ := h
  exact ⟨by omega,by omega⟩

private theorem preserveRoot (initial : Initial e r s) (first : ProofInbox.First (observations e.env) e.path r src)
    (ready : RootCopy.Ready s e.path r src m t) :
    Held t e.path r [RootCopy.root r src] ∧ Arguments s t := by
  have path := ready.controls.1.trans ready.argPath
  have keep : t.mem 131 = s.mem 131 := ready.preserved 131
    ⟨.inl (by decide),.inl (by decide),.inl (by decide),.inl (by decide),.inl (by decide)⟩
    ⟨.inr (by decide),by decide,.inl (by decide)⟩ (by decide) (.inl (by decide))
    (.inl (by decide)) (.inl (by decide))
  have literal := initial.literal
  have root := initial.root
  refine ⟨⟨⟨first.valid,ready.base,ready.bound,ready.serial,ready.budget,ready.image,ready.kind,
    ready.marked,ready.name,keep.trans initial.internal,ready.flags.capacity,ready.flags.plan,
    ?_,?_,?_,?_⟩,ready.record,ready.cursor_eq.2.1,ready.cursor_eq.2.2⟩,?_⟩
  · rw [path]
    exact ⟨ready.keep root (initial.pathApart.forRoot first),root.low,root.high,root.apart⟩
  · rw [ready.literal]
    exact ⟨ready.keep literal (initial.literalApart.forRoot first),literal.low,literal.high,literal.apart⟩
  · rw [path]; exact initial.pathApart.toApart
  · rw [ready.literal]; exact initial.literalApart.toApart
  · intro i cell
    unfold DriverWord at cell
    have caller : HostedFile.Caller i := by constructor <;> omega
    exact ready.preserved i caller ⟨by omega,by omega,by omega⟩
      (by omega) (by omega) (by omega) (.inl (by omega))

theorem outcome {d n : Nat} (got : ProofInbox.source (observations e.env) q d n = some src) :
    HostedFile.Ingress.out e q d n = some src := by
  simp only [ProofInbox.source,Option.bind_eq_bind] at got
  rw [← Option.bind_assoc] at got
  obtain ⟨xs,yes,eq⟩ := Option.bind_eq_some_iff.mp got
  split at eq <;> first | contradiction | exact yes.trans eq

structure Rooted (e : Inputs) (world : Directory) (r : Root) (src : Cells) (s t : St) (ev : Event) : Prop
    extends Held t e.path r [RootCopy.root r src] where
  path : Run B.entry s B.resolve t [ev]
  read : Read e world e.path src ev
  args : Arguments s t

theorem rootRead (page : Page) (wr : WriteReplies) (mount : Mounted e world) (initial : Initial e r s)
    (first : ProofInbox.First (observations e.env) e.path r src) :
    ∃ t ev, Rooted e world r src s t ev := by
  let g := {page with root := s.mem 70}
  have call : ReadCall (observations e.env) e.path e.path 3500000 131072 := .root first.valid
  have yes : ProofInbox.source (observations e.env) e.path 3500000 131072 = some src :=
    (ProofInbox.source_iff (by decide) (by decide) (by decide) (by decide)).mpr ⟨first.observed,first.size⟩
  obtain ⟨f,es,service,receipt⟩ := Entry.mounted s initial.toInput g rfl initial.follow mount.honest
    (mount.fits call) (fun _ => 0) wr
  have got : RootCopy.received f.mem = some src := receipt.source.symm.trans yes
  obtain ⟨t,ready⟩ := RootCopy.served initial.toInput service got (initial.pathApart.forRoot first)
  obtain ⟨held,args⟩ := preserveRoot initial first ready
  exact ⟨t,_,held,ready.compiler,
    ⟨rfl,⟨g,3500000,131072,call,Entry.ingress g initial.toInput rfl initial.follow,receipt,outcome yes⟩,
      f,es,wr,service.file,service.post,rfl⟩,args⟩

end Resolve
end FormLang.Stage2.HostedCompile
