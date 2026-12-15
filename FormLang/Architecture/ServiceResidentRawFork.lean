import FormLang.Architecture.ServiceResidentRawRun

/-! A difference in planned traffic must start with two distinct possible
input bytes at the same kind of port read. Equal scripts must also agree
on their prospective end tag. Neither script has been polled yet. -/
namespace FormLang.Architecture.ServiceResident.Raw
open Backend.X64 Sys.KResident ServiceResidentWitnessElf
open ServiceResidentWitnessElf.Traffic (Op Walk)
open ServicePilotWirePoll (Status)
open Sys.KReady.Progress (Round)

variable {ram : BootByteWalk.Bytes} {x y v : XSt} {f : Controller.Inputs} {h : Header}
  {input output : Bytes} {bs : List Batch} {rs : List Round} {es pre post : List Entry}
  {s : State} {k : Nat} {b : Batch} {e : Entry} {status : Status} {i j : Nat} {xs : List Op}
variable {raw wire bad : Bytes} {front ops : List Op} {d : Nat → UInt8} {pass : Bool}

def Fork (a b : List Op) : Prop :=
  ∃ pre u v left right, a = pre ++ u :: left ∧ b = pre ++ v :: right ∧
    u.waits = v.waits ∧ u.transmit = false ∧ v.transmit = false ∧ u.byte ≠ v.byte

def Compare (a : List Op) (p : Tag) (b : List Op) (q : Tag) : Prop :=
  (a = b ∧ p = q) ∨ Fork a b

variable {a b : List Op} {p q : Tag}

theorem Fork.symm (f : Fork a b) : Fork b a := by
  obtain ⟨pre,u,v,l,r,eq,eq',w,x,y,z⟩ := f
  exact ⟨pre,v,u,r,l,eq',eq,w.symm,y,x,Ne.symm z⟩

theorem Fork.suffix (f : Fork a b) (l r : List Op) : Fork (a ++ l) (b ++ r) := by
  obtain ⟨pre,u,v,t,s,rfl,rfl,w,x,y,z⟩ := f
  exact ⟨pre,u,v,t ++ l,s ++ r,List.append_assoc ..,List.append_assoc ..,w,x,y,z⟩

theorem Fork.prepend (f : Fork a b) (start : List Op) : Fork (start ++ a) (start ++ b) := by
  obtain ⟨pre,u,v,t,s,rfl,rfl,w,x,y,z⟩ := f
  exact ⟨start ++ pre,u,v,t,s,(List.append_assoc ..).symm,(List.append_assoc ..).symm,w,x,y,z⟩

theorem Compare.symm (c : Compare a p b q) : Compare b q a p := by
  rcases c with ⟨rfl,rfl⟩ | f
  · exact .inl ⟨rfl,rfl⟩
  · exact .inr f.symm

theorem Compare.prepend (c : Compare a p b q) (start : List Op) :
    Compare (start ++ a) p (start ++ b) q := by
  rcases c with ⟨rfl,rfl⟩ | f
  · exact .inl ⟨rfl,rfl⟩
  · exact .inr (f.prepend start)

def Apart (a b : Bytes) : Prop := ∀ l r : Bytes, a ++ l ≠ b ++ r

theorem Apart.rx {u v : Bytes} (h : Apart u v) : Fork (Traffic.receive u) (Traffic.receive v) := by
  induction u generalizing v with
  | nil => exact (h v [] (List.append_nil v).symm).elim
  | cons x u ih =>
    cases v with
    | nil => exact (h [] (x::u) (List.append_nil _)).elim
    | cons y v =>
      by_cases eq : x = y
      · subst y
        exact (ih (v := v) (fun l r same => h l r (congrArg (x :: ·) same))).prepend [.rx x]
      · exact ⟨[],.rx x,.rx y,_,_,rfl,rfl,rfl,rfl,rfl,eq⟩

def intake (a : Bytes) : List Op := match a with
  | [] => []
  | x :: tail => .idle x :: Traffic.receive tail

theorem Apart.intake {u v : Bytes} (h : Apart u v) : Fork (intake u) (intake v) := by
  cases u with
  | nil => exact (h v [] (List.append_nil v).symm).elim
  | cons x u =>
    cases v with
    | nil => exact (h [] (x::u) (List.append_nil _)).elim
    | cons y v =>
      by_cases eq : x = y
      · subst y
        have rest : Apart u v := fun l r same => h l r (congrArg (x :: ·) same)
        exact rest.rx.prepend [.idle x]
      · exact ⟨[],.idle x,.idle y,_,_,rfl,rfl,rfl,rfl,rfl,eq⟩

#print axioms Fork.suffix
#print axioms Compare.prepend
#print axioms Apart.rx
#print axioms Apart.intake
end FormLang.Architecture.ServiceResident.Raw
