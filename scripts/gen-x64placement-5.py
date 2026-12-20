SPLIT = len(OUT)
# page walks: generic propositional lemmas
I = lambda a, b: f'(And ({a} -> {b}) ({b} -> {a}))'
emit(f'''theorem pl_iff_refl (A : Prop) : Iff A A := @and_intro (A -> A) (A -> A) (fun (x : A) => x) (fun (x : A) => x)
theorem pl_iff_trans (A B C : Prop) (x : Iff A B) (y : Iff B C) : Iff A C :=
  @and_intro (A -> C) (C -> A) (fun (a : A) => @and_left (B -> C) (C -> B) y (@and_left (A -> B) (B -> A) x a))
    (fun (c : C) => @and_right (A -> B) (B -> A) x (@and_right (B -> C) (C -> B) y c))
theorem pl_iff_top (P Z : Prop) (q : P) : Iff (And P Z) Z :=
  @and_intro (And P Z -> Z) (Z -> And P Z) (fun (h : And P Z) => @and_right P Z h) (fun (z : Z) => @and_intro P Z q z)
theorem pl_iff_tab (P B Q Z : Prop) (q : P) (n : Not B) : Iff (And P (Or (And B Q) Z)) Z :=
  @and_intro (And P (Or (And B Q) Z) -> Z) (Z -> And P (Or (And B Q) Z))
    (fun (h : And P (Or (And B Q) Z)) => @and_right P (Or (And B Q) Z) h Z (fun (bq : And B Q) => n (@and_left B Q bq) Z) (fun (z : Z) => z))
    (fun (z : Z) => @and_intro P (Or (And B Q) Z) q (@or_inr (And B Q) Z z))
theorem pl_iff_and (A A2 B B2 : Prop) (x : Iff A A2) (y : Iff B B2) : Iff (And A B) (And A2 B2) :=
  @and_intro (And A B -> And A2 B2) (And A2 B2 -> And A B)
    (fun (h : And A B) => @and_intro A2 B2 (@and_left (A -> A2) (A2 -> A) x (@and_left A B h)) (@and_left (B -> B2) (B2 -> B) y (@and_right A B h)))
    (fun (h : And A2 B2) => @and_intro A B (@and_right (A -> A2) (A2 -> A) x (@and_left A2 B2 h)) (@and_right (B -> B2) (B2 -> B) y (@and_right A2 B2 h)))
theorem pl_iff_eq (p X Y : Nat) (e : Eq Nat X Y) : Iff (Eq Nat p X) (Eq Nat p Y) :=
  @eq_subst Nat X Y (fun (z : Nat) => Iff (Eq Nat p X) (Eq Nat p z)) e (pl_iff_refl (Eq Nat p X))
theorem pl_iff_ent (F : Nat -> Prop) (Z : Prop) (x y : Nat) (e : Eq Nat x y) (h : Iff (F y) Z) : Iff (F x) Z :=
  @eq_subst Nat y x (fun (z : Nat) => Iff (F z) Z) (@eq_symm Nat x y e) h
''')
T3 = '(T3c k v p e3)'
emit(f'''theorem walk_iff (b : KB) (R R1 R2 R3 : Nat) (k : Access) (v p e0 e1 e2 e3 : Nat)
    (h0 : Eq Nat (entry b R (index v kn39)) e0) (f0 : Eq Nat (pfn e0) R1) (q0 : permit k e0)
    (h1 : Eq Nat (entry b R1 (index v kn30)) e1) (f1 : Eq Nat (pfn e1) R2) (q1 : permit k e1) (n1 : Not (big e1))
    (h2 : Eq Nat (entry b R2 (index v kn21)) e2) (f2 : Eq Nat (pfn e2) R3) (q2 : permit k e2) (n2 : Not (big e2))
    (h3 : Eq Nat (entry b R3 (index v kn12)) e3) : Iff (Walk b R k v p) {T3} :=
  pl_iff_ent (WalkA b k v p) {T3} (entry b R (index v kn39)) e0 h0
   (pl_iff_trans (WalkA b k v p e0) (T1c b k v p (entry b (pfn e0) (index v kn30))) {T3}
    (pl_iff_top (permit k e0) (T1c b k v p (entry b (pfn e0) (index v kn30))) q0)
    (pl_iff_ent (T1c b k v p) {T3} (entry b (pfn e0) (index v kn30)) e1
      (@eq_trans Nat (entry b (pfn e0) (index v kn30)) (entry b R1 (index v kn30)) e1 (@eq_congr Nat Nat (pfn e0) R1 (fun (z : Nat) => entry b z (index v kn30)) f0) h1)
      (pl_iff_trans (T1c b k v p e1) (T2c b k v p (entry b (pfn e1) (index v kn21))) {T3}
        (pl_iff_tab (permit k e1) (big e1) (Eq Nat p (add (mul (natDiv (pfn e1) (pow2 kn18)) (pow2 kn30)) (natMod v (pow2 kn30)))) (T2c b k v p (entry b (pfn e1) (index v kn21))) q1 n1)
        (pl_iff_ent (T2c b k v p) {T3} (entry b (pfn e1) (index v kn21)) e2
          (@eq_trans Nat (entry b (pfn e1) (index v kn21)) (entry b R2 (index v kn21)) e2 (@eq_congr Nat Nat (pfn e1) R2 (fun (z : Nat) => entry b z (index v kn21)) f1) h2)
          (pl_iff_trans (T2c b k v p e2) (T3c k v p (entry b (pfn e2) (index v kn12))) {T3}
            (pl_iff_tab (permit k e2) (big e2) (Eq Nat p (add (mul (natDiv (pfn e2) kn512) (pow2 kn21)) (natMod v (pow2 kn21)))) (T3c k v p (entry b (pfn e2) (index v kn12))) q2 n2)
            (pl_iff_ent (T3c k v p) {T3} (entry b (pfn e2) (index v kn12)) e3
              (@eq_trans Nat (entry b (pfn e2) (index v kn12)) (entry b R3 (index v kn12)) e3 (@eq_congr Nat Nat (pfn e2) R3 (fun (z : Nat) => entry b z (index v kn12)) f2) h3)
              (pl_iff_refl {T3})))))))
''')
