import FormLang.Machine.RVCold
namespace FormLang.Machine.RVProgress
open Isa Stage2 Backend.Rv64 Stage2.NativeBootstrap Stage2.NativePhysical Stage2.NativeFetch
open Stage2.NativeTrapRun Stage2.NativeDecode Stage2.NativeMapping
open Stage2.Artifact (codes framed)
variable {rows file : ByteArray} {C : List Instr}
open RVPhysical (Run)
open RVBack (Defined progress nonempty_expansion)
open RVCold (ram small)

private theorem extend {xs s t image} {p : Int} (lower : lowerA C = .ok xs)
    (faith : FaithfulTranslation C image) (lo : 0 ≤ p) (hi : p ≤ C.length)
    (safe : Defined C p s) (rel : Rel GP_VA Resource.memoryEnd s t) (ticks : Nat) :
    ∃ q u n, Run C Resource.memoryEnd p s q u n ∧ (q = C.length ∨ ticks ≤ n) := by
  induction ticks generalizing p s t with
  | zero => exact ⟨_,_,_,.refl,.inr (Nat.le_refl _)⟩
  | succ k ih =>
    by_cases done : p = C.length
    · exact ⟨_,_,_,.refl,.inl done⟩
    have lt : p.toNat < C.length := by omega
    have read : fetch C p = some C[p.toNat] := by
      rw [Isa.fetch, ite_eq_left lo, List.getElem?_eq_getElem lt]
    obtain ⟨q,u,st,g⟩ := progress safe read
    obtain ⟨_,_,r,lo',hi'⟩ := st.simulate lower read rel
    have next : Defined C q u := fun path => safe (.step read st g path)
    obtain ⟨e,v,n,path,h⟩ := ih lo' hi' next r
    have pos := nonempty_expansion faith read
    exact ⟨_,_,_,.step read st g path,h.imp_right (fun _ => by omega)⟩

theorem stops_or_long_run (ok : Target.check rows file .rv64 = some C) (data : Artifact.Bytes)
    (safe : Defined C 0 (initialForm (codes data))) (ticks : Nat) :
    (∃ u n v b, Run C Resource.memoryEnd 0 (initialForm (codes data)) C.length u n ∧
      Observes u v b ∧ ∀ counter, RVScalar.Stops file (codes data) (ram data) counter
        (start C C.length) v b n) ∨
    ∃ P q u n v b, ticks ≤ n ∧ decodePayload file.data.toList = some P ∧
      Run C Resource.memoryEnd 0 (initialForm (codes data)) q u n ∧
      RamRun P 0 (initialTarget (codes data)) (place file.data.toList (ram data))
        (start C q.toNat) v b n ∧ Observes u v b := by
  have acc : RVScalar.accept C file = true := (Target.checked ok).2.2.2.2
  obtain ⟨_,xs,lower,size,rfl⟩ := RVScalar.accepted acc
  have rel := initial_rel _ (small data)
  obtain ⟨q,u,n,path,h⟩ := extend lower (faithful_image lower size) (by decide : (0:Int) ≤ 0)
    (by omega) safe rel ticks
  rcases h with rfl | long
  · obtain ⟨v,b,o,stop⟩ := (RVCold.rv64 ok data).1 path
    exact .inl ⟨_,_,_,_,path,o,stop⟩
  · obtain ⟨v,b,run,r,m⟩ := path.physical lower rel (RVCold.cold ok data)
    exact .inr ⟨_,_,_,_,_,_,long,decode_image lower size,path,by simpa [start] using run,observes r m⟩

private theorem take_run {P pc s m q v b n k} (path : RamRun P pc s m q v b n) (le : k ≤ n) :
    ∃ x u c, RamRun P pc s m x u c k := by
  induction path generalizing k with
  | refl => obtain rfl := Nat.eq_zero_of_le_zero le; exact ⟨_,_,_,.refl⟩
  | step read branch op _ ih =>
    cases k with
    | zero => exact ⟨_,_,_,.refl⟩
    | succ k =>
      obtain ⟨_,_,_,pre⟩ := ih (Nat.le_of_succ_le_succ le)
      exact ⟨_,_,_,.step read branch op pre⟩

theorem exact_ram_run_of_no_end (ok : Target.check rows file .rv64 = some C) (data : Artifact.Bytes)
    (safe : Defined C 0 (initialForm (codes data)))
    (live : ∀ u n, ¬ Run C Resource.memoryEnd 0 (initialForm (codes data)) C.length u n)
    (ticks : Nat) : ∃ P q v b, decodePayload file.data.toList = some P ∧
      RamRun P 0 (initialTarget (codes data)) (place file.data.toList (ram data)) q v b ticks := by
  rcases stops_or_long_run ok data safe ticks with ⟨u,n,_,_,path,_⟩ | ⟨P,_,_,_,_,_,le,dec,_,run,_⟩
  · exact (live u n path).elim
  · obtain ⟨_,_,_,pre⟩ := take_run run le
    exact ⟨_,_,_,_,dec,pre⟩

end FormLang.Machine.RVProgress
