import FormLang.Architecture.ServiceResidentRawCompare
import FormLang.Architecture.ServiceResidentRawForkWalk
import FormLang.Architecture.ServiceResidentRawTruncate

/-! Equal observations from comparable plans. A common artificial error
after both sampled prefixes distinguishes permanent idle from finite failure.
This argument neither supposes a physical timeout on idle nor mutates the input. -/
namespace FormLang.Architecture.ServiceResident.Raw
open Backend.X64 Sys.KResident ServiceResidentWitnessElf
open ServiceResidentWitnessElf.Traffic (Op Walk)
open ServicePilotWirePoll (Status)
open Sys.KReady.Progress (Round)

variable {ram : BootByteWalk.Bytes} {x y v : XSt} {f : Controller.Inputs} {h : Header}
  {input output : Bytes} {bs : List Batch} {rs : List Round} {es pre post : List Entry}
  {s : State} {k : Nat} {b : Batch} {e : Entry} {status : Status} {i j : Nat} {xs : List Op}
variable {raw wire bad : Bytes} {front ops : List Op} {d : Nat → UInt8} {pass : Bool}

variable {a z ys : List Op} {p q t u : Tag} {n : Nat} {ok : Bool}

private theorem same (c : Compare a p z q)
    (x : Follows d 0 xs) (y : Follows d 0 ys)
    (l : Walk status 0 a j pass xs) (r : Walk status 0 z k ok ys) :
    j = k ∧ xs = ys ∧ (if pass then p else Tag.rejected) = (if ok then q else Tag.rejected) := by
  rcases c with ⟨rfl,rfl⟩ | f
  · obtain ⟨rfl,rfl,rfl⟩ := l.unique r
    exact ⟨rfl,rfl,rfl⟩
  · obtain ⟨eq,moved,rfl,rfl⟩ := f.walk l r x y
    exact ⟨eq,moved,rfl⟩

private theorem apart (c : Compare a p z q)
    (x : Follows d 0 xs) (y : Follows d 0 ys) (l : Walk status 0 a j pass xs)
    (r : Walk status 0 ys k true ys) (quiet : ∀ n, Traffic.Quiet status false k n)
    (rest : ∃ v tail, z = ys ++ .idle v :: tail) : False := by
  have eq := (same c x y (still l (Nat.le_max_left j k))
    (forced r quiet rest (Nat.le_max_right j k))).1
  omega

theorem See.unique (c : Compare a p z q)
    (x : Follows d 0 xs) (y : Follows d 0 ys)
    (l : See status a p j xs t) (r : See status z q k ys u) :
    j = k ∧ xs = ys ∧ t = u := by
  rcases l with ⟨pass,l,rfl⟩ | ⟨rfl,l,quiet,ll⟩ <;>
    rcases r with ⟨ok,r,rfl⟩ | ⟨rfl,r,idle,rr⟩
  · exact same c x y l r
  · exact (apart c x y l r idle rr).elim
  · exact (apart c.symm y x r l quiet ll).elim
  · have agree := same c x y (forced l quiet ll (Nat.le_max_left j k))
      (forced r idle rr (Nat.le_max_right j k))
    obtain rfl := agree.2.1
    exact ⟨(l.unique r).1,rfl,rfl⟩

theorem See.causal (l : See status a p j xs t) (finite : t ≠ .waiting)
    {next : Status} (agree : ∀ n, n < j → next n = status n) : See next a p j xs t := by
  rcases l with ⟨pass,l,eq⟩ | ⟨bad,_⟩
  · exact .inl ⟨pass,Abort.causal l (fun n _ => agree n),eq⟩
  · exact (finite bad).elim

#print axioms See.unique
#print axioms See.causal
end FormLang.Architecture.ServiceResident.Raw
