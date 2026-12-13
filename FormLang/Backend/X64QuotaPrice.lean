import FormLang.Backend.X64QuotaLow

namespace FormLang.Backend.X64.Quota.Price
open Isa Sys Sys.ByteMem Sys.KAdmission Sys.KBootQuota Low

private def forward : XInstr → Bool
  | .jz d | .jmp d => decide (0 < d)
  | _ => true

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem checked (i op) :
    (match lowerA (code i op) (epi ++ [.ret]) with
     | .ok body => (text body).all forward
     | .error _ => false) = true := by
  cases i <;> cases op <;> rfl

private theorem displacement {p : List XInstr} (ok : p.all forward) {a x b y k}
    (run : XSteps p a x b y k) : a + k ≤ b := by
  induction run with
  | refl => simp
  | @step pc t ins pc' _ _ _ hf hn _ ih =>
    have pos : forward ins := by
      unfold fetchX at hf
      split at hf
      · exact List.all_eq_true.mp ok ins (List.mem_of_getElem? hf)
      · contradiction
    have lt : pc < pc' := by
      cases ins <;> simp [forward,next] at pos hn <;> omega
    omega

/-- Number of instructions before RET, not a prediction of the path taken. -/
def perCall : Nat := 164

theorem stop_eq (i op) : stop i op = perCall := by
  cases i <;> cases op <;> rfl

/-- Any run of the decoded function up to, but not including, its RET.
Every branch advances the instruction index, regardless of the flags. -/
theorem bound {b i op body x y k} (d : Decoded b i op body)
    (run : XSteps (text body) 0 x (stop i op) y k) : k ≤ perCall := by
  have ok := checked i op
  rw [d.1] at ok
  have h := displacement ok run
  rw [stop_eq] at h
  omega

def Run (b : ByteArray) (i : Bool) (op : Op) (x y : XSt) (n : Mem) (bit k : Nat) :=
  ∃ body, Decoded b i op body ∧ XSteps (text body) 0 x (stop i op) y k ∧
    fetchX (text body) (stop i op) = some .ret ∧ Post x y i n bit

theorem execute {b x m i r op n bit} (gate : Architecture.PairedImage.accept b)
    (e : Entry x m i) (call : KBootQuota.Call r i op m n bit) :
    ∃ y k, Run b i op x y n bit k ∧ k ≤ perCall := by
  obtain ⟨body,y,k,d,path,last,post⟩ := Low.execute gate e call
  exact ⟨y,k,⟨body,d,path,last,post⟩,bound d path⟩

/-- Keep both actual retirement counts and the physical reentry boundary. -/
def Two (b : ByteArray) (i : Bool) (op op' : Op) (x : XSt) (n : Mem) (bit k l : Nat) :=
  ∃ y z u, Run b i op x y u 1 k ∧ Entry (reenter i y) u i ∧
    Run b i op' (reenter i y) z n bit l ∧
    ∀ p, Outside x p → Unchanged i p → z.m.mem p = x.m.mem p

theorem sequence {b i op op' m n bit x} (s : Sequence b i op op' m n bit)
    (entry : Entry x m i) :
    ∃ k l, Two b i op op' x n bit k l ∧ k ≤ perCall ∧ l ≤ perCall ∧ k+l ≤ 328 := by
  obtain ⟨y,z,u,⟨p,k,d,h,last,post⟩,e,⟨q,l,d',h',last',post'⟩,frame⟩ := s x entry
  have a := bound d h
  have c := bound d' h'
  exact ⟨k,l,⟨y,z,u,⟨p,d,h,last,post⟩,e,⟨q,d',h',last',post'⟩,frame⟩,a,c,
    by unfold perCall at a c; omega⟩

/-- Four boundary entries, not a continuous execution of the caller. The
last two sequences include the failed stale reserves, even though neither
admits a job. Counts exclude RET, argument setup, reset and scheduling. -/
def PairedBudget (b : ByteArray) (r m n u v : Mem) (first : Bool) :=
  ∃ w t w₁ t₁ w₂ t₂,
    Reset r m 0xc0040 14 w ∧ Held t false (m (data false + 2)) false ∧
    Reset r n (data first) 1024 w₁ ∧ Schedule r t₁ first false u ∧
    Reset r u (data (!first)) 1024 w₂ ∧ Schedule r t₂ (!first) false v ∧
    ∀ x y z a, Entry x (setup w false) false → Entry y (setup t true) true →
      Entry z (select w₁ first) first → Entry a (select w₂ (!first)) (!first) →
      ∃ ra da rb db f₁ s₁ f₂ s₂,
        Two b false .reserve .dispatch x t 1 ra da ∧
        Two b true .reserve .dispatch y n 1 rb db ∧
        Two b first .finish .reserve z t₁ 0 f₁ s₁ ∧
        Two b (!first) .finish .reserve a t₂ 0 f₂ s₂ ∧
        ra+da+rb+db+f₁+f₂ ≤ 6*perCall ∧ s₁+s₂ ≤ 2*perCall ∧
        ra+da+rb+db+f₁+s₁+f₂+s₂ ≤ 1312

theorem compose {b r m n u v first} (start : NativeStart b r m n)
    (one : NativeEnd b r n first u) (two : NativeEnd b r u (!first) v) :
    PairedBudget b r m n u v first := by
  obtain ⟨w,t,reset,sa,held,sb⟩ := start
  obtain ⟨w₁,t₁,r₁,sc,c₁⟩ := one
  obtain ⟨w₂,t₂,r₂,sd,c₂⟩ := two
  refine ⟨w,t,w₁,t₁,w₂,t₂,reset,held,r₁,c₁,r₂,c₂,?_⟩
  intro x y z a ex ey ez ea
  obtain ⟨ra,da,ha,_,_,_⟩ := sequence sa ex
  obtain ⟨rb,db,hb,_,_,_⟩ := sequence sb ey
  obtain ⟨f₁,s₁,hc,_,_,_⟩ := sequence sc ez
  obtain ⟨f₂,s₂,hd,_,_,_⟩ := sequence sd ea
  exact ⟨ra,da,rb,db,f₁,s₁,f₂,s₂,ha,hb,hc,hd,by omega,by omega,by omega⟩

theorem paired {b : ByteArray} (gate : Architecture.PairedImage.accept b) (r m : Mem)
    (load : ∀ i, m (data i + 2) = gas b i) (first : Bool) (valid : ∀ i, gas b i ≤ 256) :
    ∃ n u v, PairedBudget b r m n u v first ∧ (∀ i, Held n i (gas b i) false) ∧
      Held u first (gas b first) true ∧ Held u (!first) (gas b (!first)) false ∧
      ∀ i, Held v i (gas b i) true := by
  obtain ⟨n,u,v,s,h,a,d,p,c,f⟩ := Low.paired gate r m load first valid
  exact ⟨n,u,v,compose s a c,h,d,p,f⟩

end FormLang.Backend.X64.Quota.Price
