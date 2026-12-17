import FormLang.Stage2.RegisterGuestBodyDecision
import FormLang.Stage2.RegisterGuestCompile

/-!
# Refusal for every parsed assembler input

The first failed guard may be deep in a sequence of statements. If it is
not a local guard, indexing and emission still run, so the status pair is
not generally zero: a vector prefix can survive a late failure.
-/
namespace FormLang.Stage2.RegisterGuest
open NamedParse (Bytes Names)
open NamedControl (MarkedRow Cmd)
open NamedVector (Stmt)
open SelfHost (At)
open Pass (Rejected)

variable {xs : Bytes} {s : St} {d : Dict} {rs : List MarkedRow}
    {p : NamedControl.Program} {q : NamedVector.Program}

theorem guard_scalar (parsed : NamedControl.Parsed xs p) (input : At s.mem 524288 (xs ++ [0])) :
    ((∀ c ∈ p.body, p.names.length + c.need ≤ 27 ∧ c.depth ≤ 16) ∧
      (NamedControl.labels p.body).Nodup ∧ 0 < NamedControl.size p.body ∧
      NamedControl.size p.body < 16384) ∨ Rejected B.entry s := by
  obtain ⟨_,_,_,path,a,form⟩ := prepare_scalar_parsed parsed input
  rcases Body.decide_body a (Body.control_body form) with g | halt
  · have safe (c) (hit : c ∈ p.body) : p.names.length + c.need ≤ 27 ∧ c.depth ≤ 16 :=
      g.safe (.control c) (List.mem_map_of_mem hit)
    have nd := g.distinct
    have room := g.room
    rw [Body.control_labels] at nd
    rw [Body.control_size,show Pass.slots [] = 0 by rfl,Nat.zero_add] at room
    by_cases empty : NamedControl.size p.body = 0
    · obtain ⟨_,body,ready⟩ := Body.scalar (p := p) a form safe nd room
      obtain ⟨stop,h,k⟩ := Emit.noBody ready ((Wire.length_scalar p).trans empty)
      exact .inr ⟨_,path.trans (body.trans stop),h,k⟩
    · exact .inl ⟨safe,nd,by omega,room⟩
  · exact .inr (halt.prepend path)

theorem reject_scalar (parsed : NamedControl.Parsed xs p) (input : At s.mem 524288 (xs ++ [0]))
    (bad : ¬NamedControl.Admitted xs p) : Rejected B.entry s := by
  rcases guard_scalar parsed input with ⟨safe,nd,body,room⟩ | done
  · have failure : (∃ x ∈ NamedControl.references p.body, x ∉ NamedControl.labels p.body) ∨
        Resource.maxText < (NamedScalar.sysA p.code).length := by
      by_cases over : Resource.maxText < (NamedScalar.sysA p.code).length
      · exact .inr over
      left
      apply Classical.byContradiction
      intro no
      have bound x mem := Classical.byContradiction (fun h => no ⟨x,mem,h⟩)
      exact bad ⟨parsed,mt (NamedControl.zero_size _).mpr (Nat.ne_of_gt body),safe,nd,bound,by omega⟩
    obtain ⟨_,path,out⟩ := scalar_late parsed input safe nd body room failure
    exact ⟨_,path,out.split,out.total⟩
  · exact done

theorem guard_vector (parsed : NamedVector.Parsed xs q) (input : At s.mem 524288 (xs ++ [0])) :
    NamedVector.reached xs = some q ∨ Rejected B.entry s := by
  obtain ⟨_,_,_,path,a,form⟩ := prepare_vector_parsed parsed input
  rcases Body.decide_body a form with g | halt
  · have room := g.room
    rw [Pass.slots,ite_eq_right q.declared.nonempty] at room
    by_cases empty : NamedVector.size q.body = 0
    · obtain ⟨_,body,ready⟩ := Body.vector (p := q) a form g.safe g.distinct room
      have eq : (Wire.vector q).length = q.entry := by
        rw [Wire.length_vector,NamedVector.Program.count,empty,Nat.add_zero]
      obtain ⟨stop,h,k⟩ := Emit.noBody ready eq
      exact .inr ⟨_,path.trans (body.trans stop),h,k⟩
    · exact .inl (NamedVector.reached_iff.mpr
        ⟨parsed,⟨mt (NamedVector.zero_size _).mpr empty,g.safe,g.distinct⟩,room⟩)
  · exact .inr (halt.prepend path)

theorem reject_vector (parsed : NamedVector.Parsed xs q) (input : At s.mem 524288 (xs ++ [0]))
    (bad : ¬NamedVector.Admitted xs q) :
    ∃ t, Run B.entry s B.halt t ∧ t.mem 524285 = (NamedVector.status xs).1 ∧ t.mem 524287 = 0 := by
  by_cases hit : NamedVector.reached xs = some q
  · have zero : (NamedVector.status xs).2 = 0 := by
      apply NamedVector.total_zero.mpr
      rintro ⟨u,ok⟩
      cases parsed.unique ok.parsed; exact bad ok
    obtain ⟨_,path,eq⟩ := vector_status hit input
    exact ⟨_,path,congrArg Prod.fst eq,(congrArg Prod.snd eq).trans zero⟩
  · have none : (NamedVector.status xs).1 = 0 := by
      apply NamedVector.prefix_zero.mpr
      rintro ⟨u,h,ready,room⟩
      cases parsed.unique h
      exact hit (NamedVector.reached_iff.mpr ⟨parsed,ready,room⟩)
    obtain ⟨_,path,a,b⟩ := (guard_vector parsed input).resolve_left hit
    exact ⟨_,path,a.trans none.symm,b⟩

end FormLang.Stage2.RegisterGuest
