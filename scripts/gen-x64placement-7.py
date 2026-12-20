P21 = '(pow2 kn21)'; P30 = '(pow2 kn30)'; P39 = '(pow2 kn39)'
r = '(add (mul s kP) off)'
VI = f'And (Eq Nat (index v kn39) zero) (And (Eq Nat (index v kn30) zero) (And (Eq Nat (index v kn21) one) (And (Eq Nat (index v kn12) s) (Eq Nat (natMod v kP) off))))'
P21E = P2('kn21', 21)
emit(f'''theorem pl_eP : Eq Nat (val kb200000) {P21} :=
  @eq_symm Nat {P21} (val kb200000) (@eq_trans Nat {P21} (val (kp2 kn21)) (val kb200000) {P21E.pf} (neq_sound (kp2 kn21) kb200000 decide))
theorem pl_e512 : Eq Nat (mul kn512 kP) {P21} :=
  @eq_symm Nat {P21} (mul kn512 kP) (@eq_trans Nat {P21} (pow2 (add kn9 kn12)) (mul kn512 kP) (@eq_congr Nat Nat kn21 (add kn9 kn12) pow2 (eq_refl kn21)) (pow2_add kn9 kn12))
theorem pl_c2230 : Le (add {P21} {P21}) {P30} := {fle(Add(P21E, P21E), P2('kn30', 30))}
theorem pl_c2239 : Le (add {P21} {P21}) {P39} := {fle(Add(P21E, P21E), P2('kn39', 39))}
theorem pl_z512 : Eq Nat (natMod zero kn512) zero := @and_right (Eq Nat (natDiv zero kn512) zero) (Eq Nat (natMod zero kn512) zero) (kd_dm_unique kn512 zero zero zero decide (eq_refl zero))
theorem pl_o512 : Eq Nat (natMod one kn512) one := @and_right (Eq Nat (natDiv one kn512) zero) (Eq Nat (natMod one kn512) one) (kd_dm_unique kn512 zero one one decide (eq_refl one))
''')
def zidx(K, PK, cc):
    return f'''(@eq_trans Nat (index v {K}) (natMod zero kn512) zero
      (@eq_congr Nat Nat (natDiv v {PK}) zero (fun (z : Nat) => natMod z kn512)
        (@and_left (Eq Nat (natDiv v {PK}) zero) (Eq Nat (natMod v {PK}) v)
          (kd_dm_unique {PK} zero v v (le_trans (succ v) (add {P21} {P21}) {PK} (vx_vlt s off v hs ho hv) {cc})
            (@eq_symm Nat (add (mul zero {PK}) v) v (@eq_trans Nat (add (mul zero {PK}) v) (add zero v) v (@eq_congr Nat Nat (mul zero {PK}) zero (fun (z : Nat) => add z v) (zero_mul {PK})) (zero_add v))))))
      pl_z512)'''
emit(f'''theorem vx_rlt (s off v : Nat) (hs : Lt s kn512) (ho : Lt off kP) (hv : Eq Nat v (add (val kb200000) {r})) : Lt {r} {P21} :=
  hi_step (mul s kP) off s {P21} (eq_refl (mul s kP)) ho (le_trans (mul (succ s) kP) (mul kn512 kP) {P21} (mul_le_mul_r kP (succ s) kn512 hs) (le_of_eq (mul kn512 kP) {P21} pl_e512))
theorem vx_hv2 (s off v : Nat) (hs : Lt s kn512) (ho : Lt off kP) (hv : Eq Nat v (add (val kb200000) {r})) : Eq Nat v (add {P21} {r}) :=
  @eq_trans Nat v (add (val kb200000) {r}) (add {P21} {r}) hv (@eq_congr Nat Nat (val kb200000) {P21} (fun (z : Nat) => add z {r}) pl_eP)
theorem vx_vlt (s off v : Nat) (hs : Lt s kn512) (ho : Lt off kP) (hv : Eq Nat v (add (val kb200000) {r})) : Le (succ v) (add {P21} {P21}) :=
  rw_le (add {P21} (succ {r})) (add {P21} {P21}) (succ v) (add {P21} {P21})
    (@eq_trans Nat (add {P21} (succ {r})) (succ (add {P21} {r})) (succ v) (pl_sa {P21} {r}) (@eq_congr Nat Nat (add {P21} {r}) v succ (@eq_symm Nat v (add {P21} {r}) (vx_hv2 s off v hs ho hv))))
    (eq_refl (add {P21} {P21})) (add_le_add_l (succ {r}) {P21} {P21} (vx_rlt s off v hs ho hv))
theorem vx_d12 (s off v : Nat) (hs : Lt s kn512) (ho : Lt off kP) (hv : Eq Nat v (add (val kb200000) {r})) : And (Eq Nat (natDiv v kP) (add kn512 s)) (Eq Nat (natMod v kP) off) :=
  kd_dm_unique kP (add kn512 s) off v ho
    (@eq_trans Nat v (add {P21} {r}) (add (mul (add kn512 s) kP) off) (vx_hv2 s off v hs ho hv)
      (@eq_trans Nat (add {P21} {r}) (add (mul kn512 kP) {r}) (add (mul (add kn512 s) kP) off) (@eq_congr Nat Nat {P21} (mul kn512 kP) (fun (z : Nat) => add z {r}) (@eq_symm Nat (mul kn512 kP) {P21} pl_e512))
        (@eq_trans Nat (add (mul kn512 kP) {r}) (add (add (mul kn512 kP) (mul s kP)) off) (add (mul (add kn512 s) kP) off)
          (@eq_symm Nat (add (add (mul kn512 kP) (mul s kP)) off) (add (mul kn512 kP) {r}) (add_assoc (mul kn512 kP) (mul s kP) off))
          (@eq_congr Nat Nat (add (mul kn512 kP) (mul s kP)) (mul (add kn512 s) kP) (fun (z : Nat) => add z off) (@eq_symm Nat (mul (add kn512 s) kP) (add (mul kn512 kP) (mul s kP)) (add_mul_r kP s kn512))))))
theorem vidx (s off v : Nat) (hs : Lt s kn512) (ho : Lt off kP) (hv : Eq Nat v (add (val kb200000) {r})) : {VI} :=
  @and_intro (Eq Nat (index v kn39) zero) (And (Eq Nat (index v kn30) zero) (And (Eq Nat (index v kn21) one) (And (Eq Nat (index v kn12) s) (Eq Nat (natMod v kP) off))))
    {zidx('kn39', P39, 'pl_c2239')}
    (@and_intro (Eq Nat (index v kn30) zero) (And (Eq Nat (index v kn21) one) (And (Eq Nat (index v kn12) s) (Eq Nat (natMod v kP) off)))
      {zidx('kn30', P30, 'pl_c2230')}
      (@and_intro (Eq Nat (index v kn21) one) (And (Eq Nat (index v kn12) s) (Eq Nat (natMod v kP) off))
        (@eq_trans Nat (index v kn21) (natMod one kn512) one
          (@eq_congr Nat Nat (natDiv v {P21}) one (fun (z : Nat) => natMod z kn512)
            (@and_left (Eq Nat (natDiv v {P21}) one) (Eq Nat (natMod v {P21}) {r})
              (kd_dm_unique {P21} one {r} v (vx_rlt s off v hs ho hv) (@eq_trans Nat v (add {P21} {r}) (add (mul one {P21}) {r}) (vx_hv2 s off v hs ho hv) (@eq_congr Nat Nat {P21} (mul one {P21}) (fun (z : Nat) => add z {r}) (@eq_symm Nat (mul one {P21}) {P21} (one_mul {P21})))))))
          pl_o512)
        (@and_intro (Eq Nat (index v kn12) s) (Eq Nat (natMod v kP) off)
          (@eq_trans Nat (index v kn12) (natMod (add kn512 s) kn512) s
            (@eq_congr Nat Nat (natDiv v kP) (add kn512 s) (fun (z : Nat) => natMod z kn512) (@and_left (Eq Nat (natDiv v kP) (add kn512 s)) (Eq Nat (natMod v kP) off) (vx_d12 s off v hs ho hv)))
            (@and_right (Eq Nat (natDiv (add kn512 s) kn512) one) (Eq Nat (natMod (add kn512 s) kn512) s)
              (kd_dm_unique kn512 one s (add kn512 s) hs (@eq_congr Nat Nat kn512 (mul one kn512) (fun (z : Nat) => add z s) (@eq_symm Nat (mul one kn512) kn512 (one_mul kn512))))))
          (@and_right (Eq Nat (natDiv v kP) (add kn512 s)) (Eq Nat (natMod v kP) off) (vx_d12 s off v hs ho hv)))))
''')
