import FormLang.Stage2.LinuxExecTrace
import FormLang.Stage2.LinuxSeedSource

/-! Execution of the source-verified Linux seed, from the private `invoke`
call boundary. The whole-file check recovers both the program and its
position, without a trusted map of addresses or a separately supplied ISA
image. There are thirteen no-port modules. The other 44 have a different
store sequence and are deliberately not treated as sandboxed guests. -/
namespace FormLang.Stage2.LinuxExec
open Artifact (Bytes)
open LinuxSeed
open Isa (MSt Instr Res compile)
open Backend

variable {bs : Bytes} {id start : Nat} {code : List Instr} {src : Source}
  {w : Window} {initial x y : State} {s t : MSt} {c : Cost Res}

theorem verified_guest_at {stage : LinuxSeed.Stage}
    (ok : stage.verify bs = true) (get : extract bs id = some code)
    (noPort : id < 20) : ∃ start, Guest bs id start code := by
  obtain ⟨_,_,file⟩ := verify_iff.mp ok
  exact guest file get noPort

theorem verified_guest (ok : verify bs = true) (get : extract bs id = some code)
    (noPort : id < 20) : ∃ start, Guest bs id start code :=
  verified_guest_at (stage := .core) ok get noPort

/-- All thirteen no-port slots in a verified image. The recovered
records are independently compiled from the checked-out source. -/
theorem verified_execute_at {stage : LinuxSeed.Stage}
    (ok : stage.verify bs = true) (lo : 7 ≤ id) (hi : id < 20) :
    ∃ src ∈ stage.sources, ∃ code start, src.Produces ⟨id,code⟩ ∧ extract bs id = some code ∧
      address bs id = some (imageBase+start) ∧ Guest bs id start code ∧
      ∀ {w x}, Entry w x → ∀ fuel, (run code fuel 0 (view w x)).Realized bs w x start start x := by
  obtain ⟨b,_,file⟩ := verify_iff.mp ok
  have mem : id ∈ b.modules.map Module.slot := by
    rw [(verified_slots ok file).1, List.mem_range']
    exact ⟨id-7,by omega,by omega⟩
  obtain ⟨⟨_,code⟩,inside,rfl⟩ := List.mem_map.mp mem
  have get := (extract_exact file).mpr inside
  obtain ⟨src,listed,made⟩ := (verified_extract ok).mp get
  obtain ⟨start,g⟩ := guest file get hi
  exact ⟨src,listed,code,start,made,get,g.address,g,fun entry fuel =>
    g.run fuel (by decide : (0:Int) ≤ 0) (by omega) entry.rel⟩

theorem verified_execute (ok : verify bs = true) (lo : 7 ≤ id) (hi : id < 20) :
    ∃ src ∈ sources, ∃ code start, src.Produces ⟨id,code⟩ ∧ extract bs id = some code ∧
      address bs id = some (imageBase+start) ∧ Guest bs id start code ∧
      ∀ {w x}, Entry w x → ∀ fuel, (run code fuel 0 (view w x)).Realized bs w x start start x :=
  verified_execute_at (stage := .core) ok lo hi

/-- Selection by source, not by a separately assumed successful extract. -/
theorem verified_code_at {stage : LinuxSeed.Stage}
    (ok : stage.verify bs = true) (listed : src ∈ stage.sources) :
    ∃ code, extract bs src.slot = some code ∧ src.Produces ⟨src.slot,code⟩ := by
  obtain ⟨_,shipped,file⟩ := verify_iff.mp ok
  obtain ⟨⟨id,code⟩,inside,made⟩ := shipped.built.produces listed
  have eq : id = src.slot := made.1
  subst id
  exact ⟨code,(extract_exact file).mpr inside,made⟩

theorem verified_code (ok : verify bs = true) (listed : src ∈ sources) :
    ∃ code, extract bs src.slot = some code ∧ src.Produces ⟨src.slot,code⟩ :=
  verified_code_at (stage := .core) ok listed

theorem verified_sys_at {stage : LinuxSeed.Stage}
    (ok : stage.verify bs = true) (listed : src ∈ stage.sources) (sys : src.named = false)
    {p} (parsed : Front.parse src.stripped = some p) : extract bs src.slot = some (compile p) := by
  obtain ⟨code,get,made⟩ := verified_code_at ok listed
  have spec := made.2
  rw [ite_eq_right (by simp [sys])] at spec
  obtain ⟨_,_,_,q,parse,eq⟩ := spec
  cases Option.some.inj (parsed.symm.trans parse)
  exact get.trans (congrArg some eq)

theorem verified_sys (ok : verify bs = true) (listed : src ∈ sources) (sys : src.named = false)
    {p} (parsed : Front.parse src.stripped = some p) : extract bs src.slot = some (compile p) :=
  verified_sys_at (stage := .core) ok listed sys parsed

/-- A named-control path in the original namespace, including labels and
both conditional outcomes. The dynamic safety condition is for agreement
with natural-number semantics. `verified_execute` needs no such condition. -/
theorem verified_named_at {stage : LinuxSeed.Stage}
    (ok : stage.verify bs = true) (listed : src ∈ stage.sources)
    (named : src.named = true) (noPort : src.slot < 20) {p : NamedControl.Program}
    (admitted : NamedControl.Admitted src.raw p) {out} (entry : Entry w x)
    (path : NamedControl.Path p.body p.body (NamedScalar.view p.names.length (view w x)) [] out c)
    (safe : Rv64.ReachableSafe p.code guestWords 0 (view w x)) :
    ∃ start n y t, address bs src.slot = some (imageBase+start) ∧
      Steps bs w.env start x returnIP y (n+1) ∧ Returned w x t y start ∧
      NamedScalar.view p.names.length t = out ∧ 2*c.get .instr ≤ n ∧ n ≤ 16*c.get .instr := by
  have made : src.Produces ⟨src.slot,p.code⟩ :=
    ⟨rfl,by rw [ite_eq_left named]; exact ⟨p,admitted,rfl⟩⟩
  have get := (verified_extract ok).mpr ⟨src,listed,made⟩
  obtain ⟨start,g⟩ := verified_guest_at ok get noPort
  obtain ⟨t,steps,result⟩ := NamedControl.lower_correct admitted.lowered path
  obtain ⟨n,r,bounds⟩ := g.isa steps safe entry.rel
  obtain ⟨y,exec,post⟩ := g.finish r
  exact ⟨start,n,y,t,g.address,exec,post,result,bounds⟩

theorem verified_named (ok : verify bs = true) (listed : src ∈ sources)
    (named : src.named = true) (noPort : src.slot < 20) {p : NamedControl.Program}
    (admitted : NamedControl.Admitted src.raw p) {out} (entry : Entry w x)
    (path : NamedControl.Path p.body p.body (NamedScalar.view p.names.length (view w x)) [] out c)
    (safe : Rv64.ReachableSafe p.code guestWords 0 (view w x)) :
    ∃ start n y t, address bs src.slot = some (imageBase+start) ∧
      Steps bs w.env start x returnIP y (n+1) ∧ Returned w x t y start ∧
      NamedScalar.view p.names.length t = out ∧ 2*c.get .instr ≤ n ∧ n ≤ 16*c.get .instr :=
  verified_named_at (stage := .core) ok listed named noPort admitted entry path safe

/-- The fetched-Form judgment used for whole compiler runs. The instruction
count includes padding NOPs and the final near RET, not caller instructions. -/
theorem Guest.complete {mem base} (g : Guest bs id start code)
    (trace : Isa.StepsF (Isa.fetchW (Isa.loadImg mem base (Isa.assemble code)) base code.length)
      0 s code.length t c) (safe : Rv64.ReachableSafe code guestWords 0 s)
    (rel : Rel w initial s x) :
    ∃ n y, Steps bs w.env start x returnIP y (n+1) ∧ Returned w initial t y start ∧
      2*c.get .instr ≤ n ∧ n ≤ 16*c.get .instr := by
  obtain ⟨_,src⟩ := Rv64.SRun.of_fetched trace safe
  obtain ⟨n,r,bounds⟩ := g.safe src rel
  obtain ⟨y,exec,post⟩ := g.finish r
  exact ⟨n,y,exec,post,bounds⟩

/-- Transfer a bounded published frame to the actual translated guest RAM. -/
theorem Observes.at_mem {base xs} (h : Observes w initial t y)
    (data : SelfHost.At t.mem base xs) (room : base + xs.length ≤ guestWords) :
    SelfHost.At (view w y).mem base xs := by
  intro i hi
  exact (h.ram _ (by omega)).trans (data i hi)

end FormLang.Stage2.LinuxExec
