import FormLang.Stage2.RegisterGuestWire

/-! Pure interpretation of the unresolved rows. `render` uses source
positions. `linked` stops before the first undefined reference, exactly
where the guest stops attempting to print rows. `Sound` does not assume
that labels are defined or that the Sys bytes will fit. -/
namespace FormLang.Stage2.RegisterGuest.Wire
open Isa
open NamedParse (Bytes)
open NamedControl (Cmd ptr)
open NamedVector (Stmt)
open Simd.Relocation (reserve)

variable {n m k last : Nat} {tab addr : NamedControl.Table} {r : Row} {rs : List Row}

def Row.instr (addr : NamedControl.Table) (k : Nat) : Row → Instr
  | .fixed i => i
  | .ref x => NamedControl.edge k (addr x)

def Row.bound (tab : NamedControl.Table) : Row → Bool
  | .fixed _ => true
  | .ref x => decide (tab x ≠ 0)

def Clear : Instr → Prop
  | .jmp d => d = 2
  | _ => True

def Row.Proper (tab addr : NamedControl.Table) (last : Nat) : Row → Prop
  | .fixed i => Clear i
  | .ref x => tab x ≠ 0 → tab x = ptr (addr x) ∧ addr x ≤ last

def render (addr : NamedControl.Table) (k : Nat) : List Row → List Instr
  | [] => []
  | r :: rs => r.instr addr k :: render addr (k+1) rs

def linked (tab addr : NamedControl.Table) (k : Nat) : List Row → List Instr
  | [] => []
  | r :: rs => if r.bound tab then r.instr addr k :: linked tab addr (k+1) rs else []

def Complete (tab : NamedControl.Table) (rs : List Row) : Prop :=
  ∀ x, .ref x ∈ rs → tab x ≠ 0

structure Sound (tab addr : NamedControl.Table) (last k : Nat) (rs : List Row) : Prop where
  proper : ∀ r ∈ rs, r.Proper tab addr last
  fits : ∀ w ∈ assemble (render addr k rs), w < 2^64

theorem Sound.cons (h : Sound tab addr last k (r :: rs)) :
    r.Proper tab addr last ∧ (∀ w ∈ encode (r.instr addr k), w < 2^64) ∧
      Sound tab addr last (k+1) rs := by
  have a := List.forall_mem_cons.mp h.proper
  have b := h.fits
  rw [render,assemble,List.flatMap_cons,List.forall_mem_append] at b
  exact ⟨a.1,b.1,a.2,b.2⟩

theorem complete_cons : Complete tab (r :: rs) ↔ r.bound tab = true ∧ Complete tab rs := by
  cases r with
  | fixed => simp [Complete,Row.bound]
  | ref x =>
    rw [Row.bound,decide_eq_true_eq]
    constructor
    · exact fun h => ⟨h x (.head _),fun y hy => h y (.tail _ hy)⟩
    · rintro ⟨hit,h⟩ y mem
      rcases List.mem_cons.mp mem with eq | tail
      · cases eq; exact hit
      · exact h _ tail

theorem Complete.linked_eq (h : Complete tab rs) (addr : NamedControl.Table) (k : Nat) :
    linked tab addr k rs = render addr k rs := by
  induction rs generalizing k with
  | nil => rfl
  | cons r rs ih =>
    obtain ⟨hit,tail⟩ := complete_cons.mp h
    rw [linked,ite_eq_left hit,render,ih tail]

theorem length_render (addr : NamedControl.Table) (k : Nat) (rs : List Row) :
    (render addr k rs).length = rs.length := by
  induction rs generalizing k <;> simp [render, *]

theorem render_append (addr : NamedControl.Table) (k : Nat) (rs ts : List Row) :
    render addr k (rs ++ ts) = render addr k rs ++ render addr (k+rs.length) ts := by
  induction rs generalizing k with
  | nil => rfl
  | cons r rs ih =>
    rw [List.cons_append,render,render,ih,List.cons_append,List.length_cons,
      show k+1+rs.length = k+(rs.length+1) by omega]

theorem render_fixed (addr : NamedControl.Table) (k : Nat) (code : List Instr) :
    render addr k (code.map .fixed) = code := by
  induction code generalizing k <;> simp [render,Row.instr, *]

theorem render_fences (addr : NamedControl.Table) (k slots : Nat) :
    render addr k (fences slots) = List.replicate slots (.basic .fence) := by
  rw [← render_fixed addr k (List.replicate slots (.basic .fence)),List.map_replicate]; rfl

theorem render_cmd (addr : NamedControl.Table) (k : Nat) (c : Cmd n) :
    render addr k (cmd c) = c.emit addr k := by
  rw [cmd,render_append,render_fixed,List.length_map,Cmd.emit]
  cases c.uses with
  | none => exact List.append_nil _
  | some => rfl

theorem render_stmt (homes : n ≤ 26) (groups : m ≤ 16) (addr : NamedControl.Table)
    (k : Nat) (s : Stmt n m) :
    render addr k (stmt s) = reserve (s.emit homes groups addr k) := by
  cases s with
  | control c => rw [stmt,render_cmd,Stmt.emit,NamedVector.reserve_scalar]
  | vector a =>
    rw [stmt,render_append,render_fences,NamedVector.reserve_vector]
    have eq := render_fixed addr k (a.setup.code.map Instr.basic)
    rw [List.map_map] at eq
    exact congrArg (· ++ _) eq

theorem render_cmds (addr : NamedControl.Table) (k : Nat) (cs : List (Cmd n)) :
    render addr k (cs.flatMap cmd) = NamedControl.emitFrom addr k cs := by
  induction cs generalizing k with
  | nil => rfl
  | cons c cs ih =>
    rw [List.flatMap_cons,render_append,render_cmd,length_cmd,ih,NamedControl.emitFrom]

theorem render_stmts (homes : n ≤ 26) (groups : m ≤ 16) (addr : NamedControl.Table)
    (k : Nat) (ss : List (Stmt n m)) : render addr k (ss.flatMap stmt) =
      reserve (NamedVector.emitFrom homes groups addr k ss) := by
  induction ss generalizing k with
  | nil => rfl
  | cons s ss ih =>
    rw [List.flatMap_cons,render_append,render_stmt homes groups,length_stmt,ih,
      NamedVector.emitFrom,NamedVector.reserve_append]

theorem render_scalar (p : NamedControl.Program) :
    render (NamedControl.target p.body) 0 (scalar p) = NamedControl.render p.body := render_cmds ..

theorem render_vector (p : NamedVector.Program) :
    render p.target 0 (vector p) = reserve p.image := by
  rw [vector,render_append,render_fences,length_fences,Nat.zero_add,p.reserve_eq]
  exact congrArg (_ ++ ·) (render_stmts p.declared.scalars.2.1 p.declared.bank.2.1 _ _ _)

end FormLang.Stage2.RegisterGuest.Wire
