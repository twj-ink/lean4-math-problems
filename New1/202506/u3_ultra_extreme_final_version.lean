import Mathlib
set_option maxHeartbeats 0
set_option maxRecDepth 200000
/-Theorem: For a prime p > 3 with p ≡ 3 mod 4, the number of integer points (x, y) on the elliptic curve y² ≡ x³ - x mod p is p.-/
theorem quad_thm3 (p: ℕ)(hp: Nat.Prime p)(gp:p>3)(mod_p:p%4=3):Nat.card {(x,y):ℤ × ℤ|0≤y∧y≤p-1∧0≤x∧x≤p-1∧y^2≡ x^3-x [ZMOD p]}=p:=by
  have R_mod(q:ℤ):(q:ZMod p).val≡q [ZMOD p]:=by
    let r := (q : ZMod p).val
    have h : (q : ZMod p).val = r := by
      unfold r
      simp [ZMod.val_intCast]
    rw [h]
    apply Int.modEq_iff_dvd.2
    have t1:NeZero p:=by exact NeZero.of_gt gp
    have h_mod : q % p = r := by rw [ZMod.val_intCast]
    rw [← h_mod,← Int.neg_sub]
    apply Int.dvd_neg.mpr
    exact Int.dvd_emod_sub_self
  -- Decompose the point set into x in {0,1,p-1} and x in [2, p-2].
  have h1:Nat.card {(x,y):ℤ × ℤ|0≤y∧y≤p-1∧0≤x∧x≤p-1∧y^2≡ x^3-x [ZMOD p]}=Nat.card {(x,y):ℤ × ℤ|0≤y∧y≤p-1∧2≤x∧x≤p-2∧y^2≡ x^3-x [ZMOD p]}+Nat.card {(x,y):ℤ × ℤ|0≤y∧y≤p-1∧(x=0∨x=1∨x=p-1)∧y^2≡ x^3-x [ZMOD p]} :=by
    -- Prove finiteness of both subsets
    have t1:Finite ({(x,y):ℤ × ℤ|0≤y∧y≤p-1∧2≤x∧x≤p-2∧y^2≡ x^3-x [ZMOD p]}):=by
      let P:={(x,y):ℤ × ℤ|0≤y∧y≤p-1∧2≤x∧x≤p-2∧y^2≡ x^3-x [ZMOD p]}
      have h_subset : P ⊆ Set.Icc (2:ℤ) (p-2) ×ˢ Set.Icc (0:ℤ) (p-1) := by
        intro ⟨a, b⟩ h
        simp
        obtain⟨h1,h2,h3,h4,h5⟩:=h
        tauto
      have h_finite_prod : Set.Finite (Set.Icc (2 : ℤ) (p-2) ×ˢ Set.Icc (0 : ℤ) (p-1)) := by
        apply Set.Finite.prod
        · exact Set.finite_Icc (2:ℤ) (p-2)
        · exact Set.finite_Icc (0 : ℤ) (p-1)
      exact Set.Finite.subset h_finite_prod h_subset
    have t2:Finite ({(x,y):ℤ × ℤ|0≤y∧y≤p-1∧(x=0∨x=1∨x=p-1)∧y^2≡ x^3-x [ZMOD p]}):=by
      let P:={(x,y):ℤ × ℤ|0≤y∧y≤p-1∧(x=0∨x=1∨x=p-1)∧y^2≡ x^3-x [ZMOD p]}
      have h_subset : P ⊆ Set.Icc (0:ℤ) (p-1) ×ˢ Set.Icc (0:ℤ) (p-1) := by
        intro ⟨a, b⟩ h
        simp
        obtain⟨h1,h2,h3,h4⟩:=h
        split_ands
        cases h3
        linarith
        case intro.intro.intro.refine_1.refine_1.inr H=>
          cases H
          all_goals linarith
        linarith
        cases h3
        linarith
        case intro.intro.intro.refine_2.refine_1.inr H=>
          cases H
          all_goals linarith
        linarith
      have h_finite_prod : Set.Finite (Set.Icc (0 : ℤ) (p-1) ×ˢ Set.Icc (0 : ℤ) (p-1)) := by
        apply Set.Finite.prod
        · exact Set.finite_Icc (0:ℤ) (p-1)
        · exact Set.finite_Icc (0 : ℤ) (p-1)
      exact Set.Finite.subset h_finite_prod h_subset
    -- Establish bijection between original set and disjoint union of subsets
    have h1':Nat.card {(x,y):ℤ × ℤ|0≤y∧y≤p-1∧0≤x∧x≤p-1∧y^2≡ x^3-x [ZMOD p]}=Nat.card ({(x,y):ℤ × ℤ|0≤y∧y≤p-1∧2≤x∧x≤p-2∧y^2≡ x^3-x [ZMOD p]} ⊕ {(x,y):ℤ × ℤ|0≤y∧y≤p-1∧(x=0∨x=1∨x=p-1)∧y^2≡ x^3-x [ZMOD p]}):=by
      apply Nat.card_congr
      let source : Set (ℤ × ℤ) := {(x, y) | 0 ≤ y ∧ y ≤ ↑p - 1 ∧ 0 ≤ x ∧ x ≤ ↑p - 1 ∧ y^2 ≡ x^3 - x [ZMOD ↑p]}
      let target1 : Set (ℤ × ℤ) := {(x, y) | 0 ≤ y ∧ y ≤ ↑p - 1 ∧ 2 ≤ x ∧ x ≤ ↑p - 2 ∧ y^2 ≡ x^3 - x [ZMOD ↑p]}
      let target2 : Set (ℤ × ℤ) := {(x, y) | 0 ≤ y ∧ y ≤ ↑p - 1 ∧ (x = 0 ∨ x = 1 ∨ x = ↑p - 1) ∧ y^2 ≡ x^3 - x [ZMOD ↑p]}
      let f : source → target1 ⊕ target2 := fun point =>
        let x : ℤ := point.val.1
        let y : ℤ := point.val.2
        if h : 2 ≤ x ∧ x ≤ p - 2 then
          Sum.inl (Subtype.mk (x, y) ⟨point.property.1, point.property.2.1, h.1, h.2, point.property.2.2.2.2⟩)
        else
          Sum.inr (Subtype.mk (x, y) ⟨point.property.1, point.property.2.1, by
            have h_bounds : 0 ≤ x ∧ x ≤ p - 1 := ⟨point.property.2.2.1, point.property.2.2.2.1⟩
            have h_not : ¬ (2 ≤ x ∧ x ≤ p - 2) := h
            have : x < 2 ∨ x > p - 2 := by
              by_contra h'
              push_neg at h'
              exact h_not h'
            have : x = 0 ∨ x = 1 ∨ x = p - 1 := by
              cases this with
              | inl hlt =>
                have : 0 ≤ x ∧ x < 2 := ⟨h_bounds.1, hlt⟩
                have : x = 0 ∨ x = 1 := by
                  have : x ≤ 1 := Int.le_of_lt_add_one hlt
                  omega
                omega
              | inr hgt =>
                have : x = p - 1 := by
                  omega
                exact Or.inr (Or.inr this)
            exact this,
            point.property.2.2.2.2⟩)
      -- Prove f is bijective
      have h_bij : Function.Bijective f := by
        constructor
        --Injective
        · intro a b h
          cases a with | mk a_val a_prop =>
          cases b with | mk b_val b_prop =>
          simp only [f] at h
          let x_a := a_val.1
          let y_a := a_val.2
          let x_b := b_val.1
          let y_b := b_val.2
          split_ifs at h with ha hb
          · injection h with hxy
            simp
            simp at hxy
            tauto
          · injection h with hxy
            simp
            simp at hxy
            tauto
        --Surjective
        · intro ab
          simp
          obtain⟨a,b⟩:=ab
          use a.1
          use a.2
          have b_1: (a.1, a.2) ∈ source:=by
            simp[target1] at b
            simp[source]
            obtain⟨x1,x2,x3,x4,x5⟩:=b
            refine⟨x1,x2,by linarith,by linarith,x5⟩
          use b_1
          simp[f]
          simp[target1] at b
          obtain⟨x1,x2,x3,x4,x5⟩:=b
          simp[x3,x4]
          case right.inr H=>
            obtain⟨a,b⟩:=H
            use a.1
            use a.2
            have b_1: (a.1, a.2) ∈ source:=by
              simp[target2] at b
              simp[source]
              obtain⟨x1,x2,x3,x4⟩:=b
              refine⟨x1,x2,?_,?_,x4⟩
              cases x3
              linarith
              case intro.intro.intro.refine_1.inr H=>
                cases H
                all_goals linarith
              cases x3
              linarith
              case intro.intro.intro.refine_2.inr H=>
                cases H
                all_goals linarith
            use b_1
            simp[f]
            simp[target2] at b
            obtain⟨x1,x2,x3,x4⟩:=b
            have t1:¬(2 ≤ a.1 ∧ a.1 ≤ ↑p - 2):=by
              by_contra w
              omega
            simp[t1]
      have equiv : Equiv ↑source (↑target1 ⊕ ↑target2) := Equiv.ofBijective f h_bij
      exact equiv
    rw[h1']
    apply Nat.card_sum
  -- Count points with x ∈ {0, 1, p-1}, showing there are 3 such points.
  have h2 : Nat.card { (x, y) : ℤ × ℤ | 0 ≤ y ∧ y ≤ p - 1∧ (x = 0 ∨ x = 1 ∨ x = p - 1)∧ y^2 ≡ x^3 - x [ZMOD p] } = 3 := by
    let P:={ (x, y) : ℤ × ℤ | 0 ≤ y ∧ y ≤ p - 1∧ (x = 0 ∨ x = 1 ∨ x = p - 1)∧ y^2 ≡ x^3 - x [ZMOD p] }
    let Q:={x:ℤ| x=0∨x=1∨x=p-1 }
    -- Define a bijection from the point set to {0,1,p-1} to count x-values.
    let f:P→Q:=fun x=>(⟨x.val.1,by
      unfold Q
      simp
      unfold P at x
      simp at x
      obtain⟨x,hx1,hx2,hx3,hx4⟩:=x
      simp
      exact hx3⟩)
    --We have P.card=Q.card
    have h2_0:Nat.card P=Nat.card Q:=by
      apply Nat.card_eq_of_bijective f
      -- Prove f is bijective
      unfold Function.Bijective
      constructor
      --Injective
      unfold Function.Injective
      intro a b hab
      unfold f at hab
      simp at hab
      unfold P at a
      unfold P at b
      refine SetCoe.ext ?_
      obtain⟨x,hx1,hx2,hx3,hx4⟩:=a
      obtain⟨y,hy1,hy2,hy3,hy4⟩:=b
      simp at hab
      simp
      --We get x.2%p=0,then x.2=0
      have t1:(p:ℤ )∣x.2:=by
        cases hx3
        case inl H=>
          simp[H] at hx4
          have t2:(p:ℤ)∣x.2^2:=by exact Int.dvd_of_emod_eq_zero hx4
          exact Int.Prime.dvd_pow' hp t2
        case inr H=>
          cases H
          case inl H1=>
            simp[H1] at hx4
            have t2:(p:ℤ)∣x.2^2:=by exact Int.dvd_of_emod_eq_zero hx4
            exact Int.Prime.dvd_pow' hp t2
          case inr H1=>
            simp[H1] at hx4
            ring_nf at hx4
            have t1:↑p * 2 - ↑p ^ 2 * 3 + ↑p ^ 3 ≡0 [ZMOD p]:=by
              refine Int.ModEq.symm (Dvd.dvd.zero_modEq_int ?_)
              have u1:(↑p * 2 - ↑p ^ 2 * 3 + ↑p ^ 3:ℤ)=p*(2-3*p+p^2):=by ring
              rw[u1]
              exact Int.dvd_mul_right (↑p) (2 - 3 * ↑p + ↑p ^ 2)
            have t2:x.2 ^ 2≡0 [ZMOD p]:=by exact Int.ModEq.symm (Int.ModEq.trans (id (Int.ModEq.symm t1)) (id (Int.ModEq.symm hx4)))
            have t3:(p:ℤ)∣x.2^2:=by exact Int.dvd_of_emod_eq_zero t2
            exact Int.Prime.dvd_pow' hp t3
      --We get y.2%p=0,then y.2=0
      have t2:(p:ℤ)∣y.2:=by
        cases hy3
        case inl H=>
          simp[H] at hy4
          have t2:(p:ℤ)∣y.2^2:=by exact Int.dvd_of_emod_eq_zero hy4
          exact Int.Prime.dvd_pow' hp t2
        case inr H=>
          cases H
          case inl H1=>
            simp[H1] at hy4
            have t2:(p:ℤ)∣y.2^2:=by exact Int.dvd_of_emod_eq_zero hy4
            exact Int.Prime.dvd_pow' hp t2
          case inr H1=>
            simp[H1] at hy4
            ring_nf at hy4
            have t1:↑p * 2 - ↑p ^ 2 * 3 + ↑p ^ 3 ≡0 [ZMOD p]:=by
              refine Int.ModEq.symm (Dvd.dvd.zero_modEq_int ?_)
              have u1:(↑p * 2 - ↑p ^ 2 * 3 + ↑p ^ 3:ℤ)=p*(2-3*p+p^2):=by ring
              rw[u1]
              exact Int.dvd_mul_right (↑p) (2 - 3 * ↑p + ↑p ^ 2)
            have t2:y.2 ^ 2≡0 [ZMOD p]:=by exact Int.ModEq.symm (Int.ModEq.trans (id (Int.ModEq.symm t1)) (id (Int.ModEq.symm hy4)))
            have t3:(p:ℤ)∣y.2^2:=by exact Int.dvd_of_emod_eq_zero t2
            exact Int.Prime.dvd_pow' hp t3
      --From t1,t2,we have x.2=y.2=0
      obtain⟨s,hs⟩:=t1
      obtain⟨t,ht⟩:=t2
      have t3:s≥0:=by
        have u1:↑p * s≥0:=by exact le_of_le_of_eq hx1 hs
        have u2:(p:ℤ)>0:=by omega
        nlinarith[u1,u2]
      have t4:s=0:=by
        by_contra w
        have u1:s≥1:=by omega
        have u2:x.2≥p*1:=by rw[hs];nlinarith[u1]
        omega
      have t5:t≥0:=by
        have u1:↑p * t≥0:=by exact le_of_le_of_eq hy1 ht
        have u2:(p:ℤ)>0:=by omega
        nlinarith[u1,u2]
      have t6:t=0:=by
        by_contra w
        have u1:t≥1:=by omega
        have u2:y.2≥p*1:=by rw[ht];nlinarith[u1]
        omega
      have t7:x.2=y.2:=by rw[hs,ht,t4,t6]
      exact Prod.ext hab t7
      --Surjective
      unfold Function.Surjective f
      intro b
      use ⟨(b,0),by
        unfold P
        simp
        split_ands
        linarith
        unfold Q at b
        simp at b
        obtain⟨b,hb⟩:=b
        simp[hb]
        unfold Q at b
        simp at b
        obtain⟨b,hb⟩:=b
        simp
        cases hb
        case refine_2.refine_2.mk.inl H=>
          simp[H]
        case refine_2.refine_2.mk.inr H=>
          cases H
          case inl H1=>
            simp[H1]
          case inr H1=>
            simp[H1]
            ring_nf
            refine Dvd.dvd.zero_modEq_int ?_
            have u1:(↑p * 2 - ↑p ^ 2 * 3 + ↑p ^ 3:ℤ)=p*(2-3*p+p^2):=by ring
            rw[u1]
            exact Int.dvd_mul_right (↑p) (2 - 3 * ↑p + ↑p ^ 2)⟩
    -- Show Q has cardinality 3 by bijecting to {0,1,2}.
    have h2_1:Nat.card Q=3:=by
      have t1:Nat.card Q=Nat.card {x:ℤ|0≤x∧x≤2}:=by
        let f:Q→ {x:ℤ|0≤x∧x≤2}:=fun x=>(
          if H:x=(p:ℤ)-1 then
            ⟨ 2,by simp⟩
          else
            ⟨x,by
              unfold Q at x
              obtain⟨x,hx⟩:=x
              simp[H] at hx
              simp
              omega⟩)
        apply Nat.card_eq_of_bijective f
        -- Prove f is bijective
        unfold Function.Bijective f
        constructor
        --Injective
        unfold Function.Injective
        intro a b hab
        obtain⟨a,ha⟩:=a
        obtain⟨b,hb⟩:=b
        simp at hab
        by_cases H:a=p-1
        by_cases H':b=p-1
        simp[H,H']
        simp[H,H'] at hab
        have t1:b=0∨b=1:=by unfold Q at hb;simp at hb;omega
        omega
        by_cases H':b=p-1
        simp[H,H']
        simp[H,H'] at hab
        have t1:a=0∨a=1:=by unfold Q at ha;simp at ha;omega
        omega
        simp[H,H'] at hab
        simp
        tauto
        --Surjective
        unfold Function.Surjective
        intro b
        obtain⟨b,hb⟩:=b
        simp at hb
        by_cases H:b=2
        use ⟨ (p:ℤ)-1,by unfold Q;simp⟩
        simp
        omega
        use ⟨b,by unfold Q;simp;omega⟩
        simp
        have t1:¬b=(p:ℤ)-1:=by omega
        simp[t1]
      have t2: {x | 0 ≤ x ∧ x ≤ 2}=Set.Icc (0:ℤ) (2:ℤ):=by
        ext k
        simp[Set.Icc]
      rw[t1,t2]
      simp
    rw[h2_0]
    exact h2_1
  -- Decompose middle x-values into y and -y solutions, using symmetry.
  have h3:Nat.card {(x,y):ℤ × ℤ|0≤y∧y≤p-1∧2≤x∧x≤p-2∧y^2≡ x^3-x [ZMOD p]}=Nat.card {x:ℤ|2≤x∧x≤p-2∧∃y,y^2≡ x^3-x [ZMOD p]}+Nat.card {x:ℤ|2≤x∧x≤p-2∧∃y,(-y)^2≡ x^3-x [ZMOD p]}:=by
    have t1:Finite ({x:ℤ|2≤x∧x≤p-2∧∃y,(-y)^2≡ x^3-x [ZMOD p]}):=by
      let P:={x:ℤ|2≤x∧x≤p-2∧∃y,(-y)^2≡ x^3-x [ZMOD p]}
      have h_subset : P ⊆ Set.Icc (2:ℤ) (p-2) := by
        intro a h
        simp
        obtain⟨h1,h2,h3,h4⟩:=h
        tauto
      have h_finite_prod : Set.Finite (Set.Icc (2 : ℤ) (p-2)):= by exact Set.finite_Icc (2:ℤ) (↑p - 2)
      exact Set.Finite.subset h_finite_prod h_subset
    have t2:Finite ({x:ℤ|2≤x∧x≤p-2∧∃y,y^2≡ x^3-x [ZMOD p]}):=by
      let P:={x:ℤ|2≤x∧x≤p-2∧∃y,(y)^2≡ x^3-x [ZMOD p]}
      have h_subset : P ⊆ Set.Icc (2:ℤ) (p-2) := by
        intro a h
        simp
        obtain⟨h1,h2,h3,h4⟩:=h
        tauto
      have h_finite_prod : Set.Finite (Set.Icc (2 : ℤ) (p-2)):= by exact Set.finite_Icc (2:ℤ) (↑p - 2)
      exact Set.Finite.subset h_finite_prod h_subset
    -- Use bijective function to split y into two cases: y ≤ p/2 and y > p/2.
    have h2':Nat.card {(x,y):ℤ × ℤ|0≤y∧y≤p-1∧2≤x∧x≤p-2∧y^2≡ x^3-x [ZMOD p]}=Nat.card ({x:ℤ|2≤x∧x≤p-2∧∃y,y^2≡ x^3-x [ZMOD p]} ⊕ {x:ℤ|2≤x∧x≤p-2∧∃y,(-y)^2≡ x^3-x [ZMOD p]}):=by
      apply Nat.card_congr
      let source : Set (ℤ × ℤ) := {(x, y) | 0 ≤ y ∧ y ≤ ↑p - 1 ∧ 2 ≤ x ∧ x ≤ ↑p - 2 ∧ y^2 ≡ x^3 - x [ZMOD ↑p]}
      let target1 : Set ℤ := {x | 2 ≤ x ∧ x ≤ ↑p - 2 ∧ ∃ y, y^2 ≡ x^3 - x [ZMOD ↑p]}
      let target2 : Set ℤ := {x | 2 ≤ x ∧ x ≤ ↑p - 2 ∧ ∃ y, (-y)^2 ≡ x^3 - x [ZMOD ↑p]}
      let f : ↑source → ↑target1 ⊕ ↑target2 := fun point =>
      let x : ℤ := point.val.1
      let y : ℤ := point.val.2
      if h' : 0 ≤ y ∧ y ≤ (p : ℤ) / 2 then
        Sum.inl (Subtype.mk x ⟨point.property.2.2.1, point.property.2.2.2.1,
          ⟨y, point.property.2.2.2.2⟩⟩)
      else
        Sum.inr (Subtype.mk x ⟨point.property.2.2.1, point.property.2.2.2.1,
          ⟨p - y, by
            have h_y_bounds : 0 ≤ y ∧ y ≤ p - 1 := ⟨point.property.1, point.property.2.1⟩
            have h_not : ¬(0 ≤ y ∧ y ≤ (p : ℤ) / 2) := h'
            simp at h_not
            have h_y_large : y > (p : ℤ) / 2 := by
              omega
            have h_neg_y : (-y)^2 = y^2 := by ring
            have h_p_minus_y_eq_neg_y : (p : ℤ) - y ≡ -y [ZMOD p] := by
              have h_p_zero : (p : ℤ) ≡ 0 [ZMOD p] := by
                simp [Int.ModEq]
              have h_sub : (p : ℤ) - y ≡ 0 - y [ZMOD p] := by
                apply Int.ModEq.sub h_p_zero
                rfl
              simp at h_sub
              exact h_sub
            have h_squared : ((p : ℤ) - y)^2 ≡ (-y)^2 [ZMOD p] := by
              exact Int.ModEq.pow 2 h_p_minus_y_eq_neg_y
            ring_nf
            ring_nf at h_squared
            have hl:y ^ 2≡ -x+x^3 [ZMOD ↑p]:=by
              obtain ⟨_, _, _, _, h_eq⟩ := point.property
              have h_rewrite : x ^ 3 - x = -x + x ^ 3 := by ring
              rw [← h_rewrite]
              exact h_eq
            exact Int.ModEq.trans h_squared hl⟩⟩)
      -- Prove f is bijective
      have h_bij : Function.Bijective f := by
        constructor
        --Injective
        ·
        --Goal: Prove a = b given f(a) = f(b)
          intro a b h_eq
          cases a with | mk a_val a_prop =>
          cases b with | mk b_val b_prop =>
          simp only [f] at h_eq
          let x_a := a_val.1
          let y_a := a_val.2
          let x_b := b_val.1
          let y_b := b_val.2
          split_ifs at h_eq with ha hb

          ·
          -- Case 1: Both in left sum (y ≤ p/2)
            injection h_eq with h_x_eq
            simp at h_x_eq
            have h_y_eq : y_a = y_b := by
              obtain ⟨t1, t2, t3, t4, h_eq⟩ := a_prop
              obtain ⟨s1, s2, s3, s4, h_eq'⟩ := b_prop
              have:a_val.2 ^ 2≡b_val.2 ^ 2[ZMOD ↑p]:=by
                rw[h_x_eq ] at h_eq
                exact Int.ModEq.trans h_eq ((Int.ModEq.symm h_eq'))
              have h_sq_cases : y_a = y_b ∨ y_a = -y_b := by
                have t1:(p:ℤ)∣a_val.2^2-b_val.2^2:=by exact Int.ModEq.dvd (id (Int.ModEq.symm this))
                have t2:a_val.2^2-b_val.2^2=(a_val.2-b_val.2)*(a_val.2+b_val.2):=by ring
                rw[t2] at t1
                have t3:(p:ℤ)∣(a_val.2-b_val.2)∨(p:ℤ)∣ (a_val.2+b_val.2):=by exact Int.Prime.dvd_mul' hp t1
                cases t3
                case inl H=>
                  left
                  by_cases h:a_val.2 - b_val.2≥0
                  case pos=>
                    obtain⟨k,hk⟩:=H
                    have t1:a_val.2-b_val.2<p:=by linarith
                    have t2:(p:ℤ)*k<(p:ℤ)*1:=by linarith
                    have t3:k<1:=by exact lt_of_nsmul_lt_nsmul_right p t2
                    have t4:k≥0:=by nlinarith
                    have t5:k=0:=by omega
                    simp[t5] at hk
                    omega
                  case neg=>
                    obtain⟨k,hk⟩:=H
                    have hk':b_val.2-a_val.2=(p:ℤ)*(-k):=by simp[← hk]
                    have t1:b_val.2-a_val.2<p:=by linarith
                    have t2:(p:ℤ)*(-k)<(p:ℤ)*1:=by linarith
                    have t3:-k<1:=by exact lt_of_nsmul_lt_nsmul_right p t2
                    have t4:-k≥0:=by nlinarith
                    have t5:k=0:=by omega
                    simp[t5] at hk
                    omega
                case inr H=>
                  right
                  obtain⟨k,hk⟩:=H
                  have t1:b_val.2+a_val.2≤ 2*((p:ℤ)/2):=by linarith
                  have t2:((p:ℤ)/2)=(p-1)/2:=by
                    have u1:Odd p:=by refine Nat.Prime.odd_of_ne_two hp (by omega)
                    obtain⟨t,ht⟩:=u1
                    simp[ht]
                    refine (Int.ediv_eq_iff_of_pos ?_).mpr ?_
                    trivial
                    refine⟨by linarith,by linarith⟩
                  simp[t2] at t1
                  have t2':b_val.2+a_val.2< p:=by omega
                  have t3:(p:ℤ)*k<(p:ℤ)*1:=by linarith
                  have t4:k<1:=by exact lt_of_nsmul_lt_nsmul_right p t3
                  have t5:k≥0:=by nlinarith
                  have t6:k=0:=by omega
                  simp[t6] at hk
                  omega
              cases h_sq_cases with
              | inl h_pos =>
                  exact h_pos
              | inr h_neg =>
                  omega
            simp
            exact Prod.ext h_x_eq h_y_eq

          ·
          --Case 2: Both in right sum (y > p/2)
            injection h_eq with h_x_eq
            simp at h_x_eq
            simp
            obtain ⟨t1, t2, t3, t4, h_eq⟩ := a_prop
            obtain ⟨s1, s2, s3, s4, h_eq'⟩ := b_prop
            have:a_val.2 ^ 2≡b_val.2 ^ 2[ZMOD ↑p]:=by
              rw[h_x_eq ] at h_eq
              exact Int.ModEq.trans h_eq ((Int.ModEq.symm h_eq'))
            have h_sq_cases : y_a = y_b ∨ y_a = -y_b := by
                have t1:(p:ℤ)∣a_val.2^2-b_val.2^2:=by exact Int.ModEq.dvd (id (Int.ModEq.symm this))
                have t2:a_val.2^2-b_val.2^2=(a_val.2-b_val.2)*(a_val.2+b_val.2):=by ring
                rw[t2] at t1
                have t3:(p:ℤ)∣(a_val.2-b_val.2)∨(p:ℤ)∣ (a_val.2+b_val.2):=by exact Int.Prime.dvd_mul' hp t1
                cases t3
                case inl H=>
                  left
                  by_cases h':a_val.2 - b_val.2≥0
                  case pos=>
                    obtain⟨k,hk⟩:=H
                    have t1:a_val.2-b_val.2<p:=by linarith
                    have t2:(p:ℤ)*k<(p:ℤ)*1:=by linarith
                    have t3:k<1:=by exact lt_of_nsmul_lt_nsmul_right p t2
                    have t4:k≥0:=by nlinarith
                    have t5:k=0:=by omega
                    simp[t5] at hk
                    omega
                  case neg=>
                    obtain⟨k,hk⟩:=H
                    have hk':b_val.2-a_val.2=(p:ℤ)*(-k):=by simp[← hk]
                    have t1:b_val.2-a_val.2<p:=by linarith
                    have t2:(p:ℤ)*(-k)<(p:ℤ)*1:=by linarith
                    have t3:-k<1:=by exact lt_of_nsmul_lt_nsmul_right p t2
                    have t4:-k≥0:=by nlinarith
                    have t5:k=0:=by omega
                    simp[t5] at hk
                    omega
                case inr H=>
                  right
                  obtain⟨k,hk⟩:=H
                  push_neg at ha
                  have u1:0 ≤ b_val.2 → (p:ℤ) / 2 < b_val.2:=by aesop
                  have u2:0 ≤ b_val.2 :=by omega
                  have u3:0 ≤ a_val.2 :=by omega
                  simp[u2] at u1
                  simp[u3] at ha
                  have t1:b_val.2+a_val.2≥  2*((p:ℤ)/2):=by linarith
                  have t2:((p:ℤ)/2)=(p-1)/2:=by
                    have u1:Odd p:=by refine Nat.Prime.odd_of_ne_two hp (by omega)
                    obtain⟨t,ht⟩:=u1
                    simp[ht]
                    refine (Int.ediv_eq_iff_of_pos ?_).mpr ?_
                    trivial
                    refine⟨by linarith,by linarith⟩
                  simp[t2] at t1
                  have t2':b_val.2+a_val.2> p:=by omega
                  have t3:(p:ℤ)*k>(p:ℤ)*1:=by linarith
                  have t4:k>1:=by exact lt_of_nsmul_lt_nsmul_right p t3
                  have t5:b_val.2+a_val.2<2*p:=by omega
                  have t6:(p:ℤ)*k<(p:ℤ)*2:=by omega
                  have t7:k<2:=by exact lt_of_nsmul_lt_nsmul_right p t6
                  omega
            cases h_sq_cases with
            | inl h_pos =>
              exact Prod.ext h_x_eq h_pos
            | inr h_neg =>
              omega
        --Surjective
        ·
        -- Goal: Find preimage for any target
          intro target_elem
          cases target_elem with
        -- Case 1: Target in left sum (y ≤ p/2)
        | inl x_elem =>
          obtain ⟨x, hx_bounds, hy_exists⟩ := x_elem.property
          obtain ⟨y, hy_eq⟩ := hy_exists
          let y_canonical := if 0 ≤ y%p ∧ y%p ≤ (p : ℤ) / 2 then y%p else p - y%p
          use ⟨(x_elem, y_canonical), by
            simp [source]
            constructor
            ·
              simp [y_canonical]
              split_ifs
              · tauto
              · simp
                have:y % ↑p < ↑p:= Int.emod_lt_of_pos y (by omega)
                linarith
            constructor
            ·
              simp [y_canonical]
              split_ifs
              · have:y % ↑p < ↑p:= Int.emod_lt_of_pos y (by omega)
                linarith
              · have:y % ↑p≥0:= Int.emod_nonneg y (by omega)
                omega
            constructor
            · exact x
            constructor
            · exact hx_bounds
            ·
              simp [y_canonical]
              split_ifs
              · have:(y % ↑p) ^ 2≡y ^ 2[ZMOD ↑p]:= Int.ModEq.pow 2 (Int.mod_modEq y ↑p)
                exact Int.ModEq.trans this hy_eq
              · have:(y % ↑p) ^ 2≡y ^ 2[ZMOD ↑p]:= Int.ModEq.pow 2 (Int.mod_modEq y ↑p)
                have:(↑p - y % ↑p) ^ 2≡y ^ 2[ZMOD ↑p]:=by
                  have t1:(↑p - y % ↑p)^2≡ (y % ↑p)^2 [ZMOD p]:=by
                    ring_nf
                    norm_cast
                    refine Int.ModEq.symm ((fun {a b n} => Int.modEq_iff_add_fac.mpr) ?_)
                    use ((p:ℤ)-2*(y % ↑p))
                    ring_nf
                    norm_cast
                    linarith
                  exact Int.ModEq.trans t1 this
                exact Int.ModEq.trans this hy_eq⟩
          simp [f, y_canonical]
          split_ifs
          · tauto
          case neg H=>
            simp at H
            have t1:y%(p:ℤ)≥0:=by refine Int.emod_nonneg y (by omega)
            have t2:y%(p:ℤ)<p:=by refine Int.emod_lt_of_pos y (by omega)
            simp[t1] at H
            split_ands
            linarith
            omega
        -- Case 2: Target in right sum (y > p/2)
        | inr x_elem =>
          obtain⟨x,hx⟩:=x_elem
          unfold target2 at hx
          obtain⟨x1,x2,y,x4⟩:=hx
          use ⟨(x,if h:(y:ZMod p).val≤ (p:ℤ) / 2 then
             p-(y:ZMod p).val
             else (y:ZMod p).val),by
            unfold source
            simp
            -- Goal: Verify preimage belongs to source set
            split_ands
            -- Check y's lower bound
            case refine_1=>
              by_cases H:↑(↑y:ZMod p).val ≤ (p:ℤ) / 2
              simp[H]
              have t1:NeZero p:=by exact NeZero.of_gt gp
              exact ZMod.val_le (↑y:ZMod p)
              simp[H]
            -- Check y's upper bound
            case refine_2.refine_1=>
              by_cases H:↑(↑y:ZMod p).val ≤ (p:ℤ) / 2
              simp[H]
              have t1:(y:ZMod p).val≥0:=by simp
              have t3:(y:ZMod p).val≠0:=by
                by_contra w
                have r1:(y:ZMod p).val≡y [ZMOD p]:=by exact R_mod y
                simp[w] at r1
                simp at x4
                have t1:(y ^ 2:ZMod p) = x ^ 3 - x:=by norm_cast;exact (ZMod.intCast_eq_intCast_iff' (y ^ 2) (x ^ 3 - x) p).mpr x4
                have w:(y:ZMod p)=0:=by exact (ZMod.val_eq_zero (y:ZMod p)).mp w
                simp[w] at t1
                norm_cast at t1
                have t2:(p:ℤ)∣x^3-x:=by exact (ZMod.intCast_zmod_eq_zero_iff_dvd (x ^ 3 - x) p).mp (id (Eq.symm t1))
                have t3:x^3-x=x*(x^2-1):=by ring
                rw[t3] at t2
                have t4:(p:ℤ )∣x∨(p:ℤ)∣(x^2-1):=by exact Int.Prime.dvd_mul' hp t2
                cases t4
                case inl H=>
                  obtain⟨k,hk⟩:=H
                  have t1:k> 0:=by
                    have t2:(p:ℤ)*k>0:=by linarith
                    have t3:(p:ℤ)>0:=by linarith
                    exact (Int.mul_lt_mul_left t3).mp t2
                  have t2:k≥1:=by omega
                  have t3':(p:ℤ)>0:=by linarith
                  have t3:x≥p*1:=by rw[hk];exact (Int.mul_le_mul_left t3').mpr t1
                  omega
                case inr H=>
                  have t1:x^2-1=(x-1)*(x+1):=by ring
                  rw[t1] at H
                  have t2:(p:ℤ)∣x-1∨(p:ℤ)∣ x+1:=by exact Int.Prime.dvd_mul' hp H
                  cases t2
                  case inl H1=>
                    obtain⟨k,hk⟩:=H1
                    have t1:k> 0:=by
                      have t2:(p:ℤ)*k>0:=by linarith
                      have t3:(p:ℤ)>0:=by linarith
                      exact (Int.mul_lt_mul_left t3).mp t2
                    have t2:k≥1:=by omega
                    have t3':(p:ℤ)>0:=by linarith
                    have t3:x-1≥p*1:=by rw[hk];exact (Int.mul_le_mul_left t3').mpr t1
                    omega
                  case inr H1=>
                    obtain⟨k,hk⟩:=H1
                    have t1:k> 0:=by
                      have t2:(p:ℤ)*k>0:=by linarith
                      have t3:(p:ℤ)>0:=by linarith
                      exact (Int.mul_lt_mul_left t3).mp t2
                    have t2:k≥1:=by omega
                    have t3':(p:ℤ)>0:=by linarith
                    have t3:x+1≥p*1:=by rw[hk];exact (Int.mul_le_mul_left t3').mpr t1
                    omega
              have t2:(y:ZMod p).val>0:=by omega
              omega
              simp[H]
              have t1:NeZero p:=by exact NeZero.of_gt gp
              have t2:(y:ZMod p).val< p:=by exact ZMod.val_lt (↑y:ZMod p)
              omega
            --Pass x's lower bound
            case refine_2.refine_2.refine_1=>
              exact x1
            -- Pass x's upper bound
            case refine_2.refine_2.refine_2.refine_1=>
              exact x2
            -- Goal: Simplify f's definition to confirm mapping
            case refine_2.refine_2.refine_2.refine_2=>
              by_cases H:↑(↑y:ZMod p).val ≤ (p:ℤ) / 2
              simp[H]
              have t1:(↑p - ↑(↑y:ZMod p).val) ≡(- ↑(↑y:ZMod p).val) [ZMOD p] :=by refine Int.ModEq.symm ((fun {a b n} => Int.modEq_iff_add_fac.mpr) (by use 1;ring))
              have t2:-(↑y:ZMod p).val≡- y [ZMOD p]:=by simp;exact R_mod y
              have t3:(↑p - ↑(↑y:ZMod p).val) ≡(- y) [ZMOD p]:=by exact Int.ModEq.trans t1 t2
              have t4:(↑p - ↑(↑y:ZMod p).val)^2≡(- y)^2 [ZMOD p]:=by exact Int.ModEq.pow 2 t3
              exact Int.ModEq.trans t4 x4
              simp[H]
              have t2:(↑y:ZMod p).val≡y [ZMOD p]:=by exact R_mod y
              have t3:((↑y:ZMod p).val)^2≡y^2 [ZMOD p]:=by exact Int.ModEq.pow 2 (R_mod y)
              simp at x4
              exact Int.ModEq.trans t3 x4 ⟩
          unfold f
          simp
          --Goal: Confirm f maps preimage to target
          by_cases H:↑(↑y:ZMod p).val ≤ (p:ℤ) / 2
          case pos=>
            simp[H]
            let y₀ := (y : ZMod p).val
            have hz_false : ¬ (0 ≤ (p : ℤ) - y₀ ∧ (p : ℤ) - y₀ ≤ (p : ℤ) / 2) := by
              intro h'
              obtain ⟨hleft,hright⟩ := h'
              have hodd : p % 2 = 1 := by
                apply Nat.odd_of_mod_four_eq_three at mod_p
                exact mod_p
              have t : Odd p  := by exact Nat.odd_iff.mpr hodd
              obtain ⟨k, hk⟩ := t
              have p_eq : (p : ℤ) = 2 * (k : ℤ) + 1 := by exact congrArg Nat.cast hk
              have hp2 : (p : ℤ) / 2 = k := by
                norm_cast at hk
                simp [hk]
                omega
              rw [hp2] at H
              have hy_ge : y₀ ≥ k + 1 := by
                linarith [hright, p_eq, hp2]
              norm_cast at hy_ge
              linarith
            simp [hz_false] at H
            refine dif_neg ?_
            push_neg
            push_neg at hz_false
            intro h
            all_goals omega
          case neg=>
            simp[H]
      exact Equiv.ofBijective f h_bij
    rw[h2']
    apply Nat.card_sum
  -- Use symmetry to show the two existence sets for y and -y are equal in size.
  have h4:Nat.card {x:ℤ|2≤x∧x≤p-2∧∃y,y^2≡ x^3-x [ZMOD p]}=Nat.card {x:ℤ|2≤x∧x≤p-2∧∃y,(-y)^2≡ x^3-x [ZMOD p]}:=by simp
  -- Establish a bijection between x with solutions and x without solutions.
  have h5:Nat.card {x:ℤ|2≤x∧x≤p-2∧∃y,y^2≡ x^3-x [ZMOD p]}=Nat.card {x:ℤ|2≤x∧x≤p-2∧¬ (∃y,y^2≡ x^3-x [ZMOD p])}:=by
    let P:={x:ℤ|2≤x∧x≤p-2∧∃y,y^2≡ x^3-x [ZMOD p]}
    let Q:={x:ℤ|2≤x∧x≤p-2∧¬ (∃y,y^2≡ x^3-x [ZMOD p])}
    let f:P→ Q:=fun x=>(
    ⟨(p:ℤ)-x,by
      unfold Q
      simp
      unfold P at x
      simp at x
      obtain⟨x,hx⟩:=x
      split_ands
      simp
      linarith
      simp
      linarith
      simp
      intro y
      by_contra w
      have t2:(p:ℤ) - x≡-x [ZMOD (p:ℤ)]:=by
        refine Int.modEq_iff_add_fac.mpr ?_
        use -1
        ring
      have t3:((p:ℤ) - x)^3≡(-x)^3 [ZMOD (p:ℤ)]:=by exact Int.ModEq.pow 3 t2
      have t4:((p:ℤ) - x)^3-((p:ℤ) - x)≡(-x)^3-(-x) [ZMOD (p:ℤ)]:=by exact Int.ModEq.sub t3 t2
      have t5:y ^ 2 ≡(-x) ^ 3 - -x [ZMOD ↑p]:=by exact Int.ModEq.trans w t4
      have t6:(-x) ^ 3 - -x=-(x^3-x):=by ring
      rw[t6] at t5
      obtain⟨x',x1,x2⟩:=hx
      obtain⟨z,hz⟩:=x2
      have t7:-y^2≡- -(x^3-x)  [ZMOD (p:ℤ)]:=by exact Int.neg_modEq_neg.mpr t5
      simp at t7
      have t8:z^2≡-y^2 [ZMOD p]:=by exact Int.ModEq.trans hz (id (Int.ModEq.symm t7))
      have t8':(z^2:ZMod p)=(-y^2:ZMod p):=by norm_cast;exact (ZMod.intCast_eq_intCast_iff' (z ^ 2) (-y ^ 2) p).mpr t8
      have t9':Fact (p.Prime):=by exact { out := hp }
      have t9:(z:ZMod p)≠(0:ZMod p):=by
        by_contra w
        have t1:(z ^ 2:ZMod p) = x ^ 3 - x:=by norm_cast;exact (ZMod.intCast_eq_intCast_iff' (z ^ 2) (x ^ 3 - x) p).mpr hz
        simp[w] at t1
        norm_cast at t1
        have t2:(p:ℤ)∣x^3-x:=by exact (ZMod.intCast_zmod_eq_zero_iff_dvd (x ^ 3 - x) p).mp (id (Eq.symm t1))
        have t3:x^3-x=x*(x^2-1):=by ring
        rw[t3] at t2
        have t4:(p:ℤ )∣x∨(p:ℤ)∣(x^2-1):=by exact Int.Prime.dvd_mul' hp t2
        cases t4
        case inl H=>
          obtain⟨k,hk⟩:=H
          have t1:k> 0:=by
            have t2:(p:ℤ)*k>0:=by linarith
            have t3:(p:ℤ)>0:=by linarith
            exact (Int.mul_lt_mul_left t3).mp t2
          have t2:k≥1:=by omega
          have t3':(p:ℤ)>0:=by linarith
          have t3:x≥p*1:=by rw[hk];exact (Int.mul_le_mul_left t3').mpr t1
          omega
        case inr H=>
          have t1:x^2-1=(x-1)*(x+1):=by ring
          rw[t1] at H
          have t2:(p:ℤ)∣x-1∨(p:ℤ)∣ x+1:=by exact Int.Prime.dvd_mul' hp H
          cases t2
          case inl H1=>
            obtain⟨k,hk⟩:=H1
            have t1:k> 0:=by
              have t2:(p:ℤ)*k>0:=by linarith
              have t3:(p:ℤ)>0:=by linarith
              exact (Int.mul_lt_mul_left t3).mp t2
            have t2:k≥1:=by omega
            have t3':(p:ℤ)>0:=by linarith
            have t3:x-1≥p*1:=by rw[hk];exact (Int.mul_le_mul_left t3').mpr t1
            omega
          case inr H1=>
            obtain⟨k,hk⟩:=H1
            have t1:k> 0:=by
              have t2:(p:ℤ)*k>0:=by linarith
              have t3:(p:ℤ)>0:=by linarith
              exact (Int.mul_lt_mul_left t3).mp t2
            have t2:k≥1:=by omega
            have t3':(p:ℤ)>0:=by linarith
            have t3:x+1≥p*1:=by rw[hk];exact (Int.mul_le_mul_left t3').mpr t1
            omega
      have t10:p%4≠3:=by apply ZMod.mod_four_ne_three_of_sq_eq_neg_sq t9 t8'
      revert t10
      simp
      tauto⟩)
    -- Define bijection f(x) = p - x, using modular arithmetic and quadratic residue properties.
    apply Nat.card_eq_of_bijective f
    -- Key step: Use p ≡ 3 mod 4 to show -1 is a non-residue, enabling the bijection.
    constructor
    --Injective
    case left=>
      unfold Function.Injective
      intro a b hab
      simp[f] at hab
      exact SetCoe.ext hab
    --Surjective
    case right=>
      unfold Function.Surjective
      intro b
      --def b
      use (⟨(p:ℤ)-b,by
        unfold P
        simp
        unfold Q at b
        obtain⟨x,hx1,hx2,hx3⟩:=b
        split_ands
        simp
        linarith
        simp
        linarith
        simp
        have t2:(p:ℤ) - x≡-x [ZMOD (p:ℤ)]:=by
          refine Int.modEq_iff_add_fac.mpr ?_
          use -1
          ring
        have t3:((p:ℤ) - x)^3≡(-x)^3 [ZMOD (p:ℤ)]:=by exact Int.ModEq.pow 3 t2
        have t4:((p:ℤ) - x)^3-((p:ℤ) - x)≡(-x)^3-(-x) [ZMOD (p:ℤ)]:=by exact Int.ModEq.sub t3 t2
        have:∃ y, y ^ 2 ≡ x-x^3 [ZMOD ↑p]:=by
          haveI : Fact (Nat.Prime p) := ⟨hp⟩
          let r:=x-x^3
          have t5:legendreSym p (x^3-x)=-1:=by
            rw[legendreSym.eq_neg_one_iff]
            by_contra w
            obtain⟨y,hy⟩:=w
            apply hx3
            use y.val
            refine (ZMod.intCast_eq_intCast_iff (↑y.val ^ 2) (x^3-x) p).mp ?_
            simp[hy]
            ring_nf
          have t6:legendreSym p (-1)=-1:=by
            refine (legendreSym.eq_neg_one_iff p).mpr ?_
            have t7:IsSquare (-1:ZMod p) ↔ p % 4 ≠ 3:=ZMod.exists_sq_eq_neg_one_iff
            simp
            tauto
          have t7:legendreSym p ((-1)*(x^3-x))=legendreSym p (-1)*legendreSym p (x^3-x):=by
            exact legendreSym.mul p (-1) (x ^ 3 - x)
          simp[t5,t6] at t7
          let r:=x-x^3
          have t8:(r:ZMod p)≠0:=by
            by_contra w
            have r1:legendreSym p r=0:=by apply (legendreSym.eq_zero_iff p r).mpr;tauto
            simp[r] at r1
            omega
          have t9:legendreSym p r=1:= t7
          have h := legendreSym.eq_one_iff p t8
          apply h.mp at t9
          obtain⟨y,hy⟩:=t9
          use y.val
          rw[show x-x^3=r by rfl]
          refine (ZMod.intCast_eq_intCast_iff (↑y.val ^ 2) r p).mp ?_
          simp[hy]
          ring_nf
        obtain⟨y,hy⟩:=this
        use y
        ring_nf at t4
        ring_nf
        exact Int.ModEq.trans hy ((Int.ModEq.symm t4))
        ⟩ )
      unfold f
      simp
  -- Decompose the middle x-values into solution and non-solution sets.
  have h6:Nat.card {x:ℤ|2≤x∧x≤p-2}=Nat.card {x:ℤ|2≤x∧x≤p-2∧∃y,y^2≡ x^3-x [ZMOD p]}+Nat.card {x:ℤ|2≤x∧x≤p-2∧¬ (∃y,y^2≡ x^3-x [ZMOD p])}:=by
    have t1:Finite ({x:ℤ|2≤x∧x≤p-2∧¬ (∃y,y^2≡ x^3-x [ZMOD p])}):=by
      let P:={x:ℤ|2≤x∧x≤p-2∧¬ ∃y,(y)^2≡ x^3-x [ZMOD p]}
      have h_subset : P ⊆ Set.Icc (2:ℤ) (p-2) := by
        intro a h
        simp
        obtain⟨h1,h2,h3⟩:=h
        tauto
      have h_finite_prod : Set.Finite (Set.Icc (2 : ℤ) (p-2)):= by exact Set.finite_Icc (2:ℤ) (↑p - 2)
      exact Set.Finite.subset h_finite_prod h_subset
    have t2:Finite ({x:ℤ|2≤x∧x≤p-2∧∃y,y^2≡ x^3-x [ZMOD p]}):=by
      let P:={x:ℤ|2≤x∧x≤p-2∧∃y,(y)^2≡ x^3-x [ZMOD p]}
      have h_subset : P ⊆ Set.Icc (2:ℤ) (p-2) := by
        intro a h
        simp
        obtain⟨h1,h2,h3⟩:=h
        tauto
      have h_finite_prod : Set.Finite (Set.Icc (2 : ℤ) (p-2)):= by exact Set.finite_Icc (2:ℤ) (↑p - 2)
      exact Set.Finite.subset h_finite_prod h_subset
    -- Use decidability of quadratic residue existence to form a disjoint union.
    have h6':Nat.card {x:ℤ|2≤x∧x≤p-2}=Nat.card ({x:ℤ|2≤x∧x≤p-2∧∃y,y^2≡ x^3-x [ZMOD p]} ⊕ {x:ℤ|2≤x∧x≤p-2∧¬ (∃y,y^2≡ x^3-x [ZMOD p])}):=by
      apply Nat.card_congr
      let source : Set ℤ := {x | 2 ≤ x ∧ x ≤ ↑p - 2}
      let target1 : Set ℤ := {x | 2 ≤ x ∧ x ≤ ↑p - 2 ∧ ∃ y, y^2 ≡ x^3 - x [ZMOD ↑p]}
      let target2 : Set ℤ := {x | 2 ≤ x ∧ x ≤ ↑p - 2 ∧ ¬ (∃ y, y^2 ≡ x^3 - x [ZMOD ↑p])}
      have h_exists_decid : ∀ (x : ℤ), Decidable (∃ y, y^2 ≡ x^3 - x [ZMOD ↑p]) := by
        intro x
        apply Classical.propDecidable
      let f : ↑source → ↑target1 ⊕ ↑target2 := fun point =>
        let x : ℤ := point.val
        if h : ∃ y, y^2 ≡ x^3 - x [ZMOD ↑p] then
          Sum.inl (Subtype.mk x ⟨point.property.1, point.property.2, h⟩)
        else
          Sum.inr (Subtype.mk x ⟨point.property.1, point.property.2, h⟩)
      have h_bij : Function.Bijective f := by
        constructor
        · intro a b h
          cases a with | mk a_val a_prop
          cases b with | mk b_val b_prop
          dsimp [f] at h
          split_ifs at h with ha hb
          ·
            injection h with hval
            simp
            have hxy : a_val = b_val := Subtype.mk.inj hval
            exact hxy
          ·
            injection h with hval
            simp
            have hxy : a_val = b_val := Subtype.mk.inj hval
            exact hxy
        · intro ab
          cases ab with
          | inl l =>
            cases l with
            | mk xv h_prop =>
              have h_source : xv ∈ source := ⟨h_prop.1, h_prop.2.1⟩
              use ⟨xv, h_source⟩
              simp [f]
              apply dif_pos
              exact h_prop.2.2
          | inr r =>
            cases r with
            | mk xv h_prop =>
              have h_source : xv ∈ source := ⟨h_prop.1, h_prop.2.1⟩
              use ⟨xv, h_source⟩
              simp [f]
              apply dif_neg
              exact h_prop.2.2
      have equiv : Equiv ↑source (↑target1 ⊕ ↑target2) := Equiv.ofBijective f h_bij
      exact equiv
    rw[h6']
    apply Nat.card_sum
  -- Calculate the total number of middle x-values as p - 3.
  have h7:Nat.card {x:ℤ|2≤x∧x≤p-2}=p-3:=by
    -- Recognize the set as an interval and compute its cardinality
    have t1:{x: ℤ|2≤x∧x≤p-2}=Set.Icc (2:ℤ) (p-2):=by
      ext x
      simp[Set.Icc]
    rw[t1]
    simp
    omega
  -- Combine all parts: special x (3) + middle x (p-3) = p total points.
  rw[← h5,h7] at h6
  rw[h1,h2,h3,← h4,← h6]
  omega
