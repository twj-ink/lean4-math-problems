import Mathlib
theorem LTE_problems3 (a b : ℕ) (h_1: a > 1 ∧ b > 1) (h_2: b^a ∣ a ^b - 1) : a = 3 ∧ b = 2 := by
  let p:=Nat.minFac b
  have hp:Nat.Prime p:=Nat.minFac_prime (by omega)
  have hp':Fact (Nat.Prime p):={ out := hp }
  let m:=orderOf (a:ZMod p)
  have h1:(a:ZMod p)^b=1:=by
    have abpos:a^b>1:=by refine Nat.one_lt_pow ?_ ?_;all_goals omega
    set e:=a^b-1 with he
    have he':a^b=e+1:=by omega
    have k1:p∣b:=by exact Nat.minFac_dvd b
    have k2:p∣b^a:=by refine Dvd.dvd.pow k1 ?_;omega
    have k3:p∣e:=by exact Nat.dvd_trans k2 h_2
    have k3':(p:ℤ)∣e:=by exact Int.ofNat_dvd.mpr k3
    norm_cast
    rw [he']
    simp
    exact (ZMod.natCast_zmod_eq_zero_iff_dvd e p).mpr k3
  have h2:(a:ZMod p)^(p-1)=1:=by
    have h_ne_zero : (a : ZMod p) ≠ 0 := by
      intro h
      have h1' := h1
      rw [h, zero_pow] at h1'
      · exact zero_ne_one h1'
      · have hb : b ≠ 0 := by omega
        exact hb
    exact ZMod.pow_card_sub_one_eq_one h_ne_zero
  have h1':m∣b:=orderOf_dvd_of_pow_eq_one h1
  have h2':m∣p-1:=orderOf_dvd_of_pow_eq_one h2
  by_cases H:m≠1
  · let q:=Nat.minFac m
    have t1:q≤p-1:=Nat.le_of_dvd (Nat.zero_lt_sub_of_lt (Nat.Prime.one_lt hp)) (Nat.dvd_trans (Nat.minFac_dvd m) h2')
    have t2:p≤q:=Nat.minFac_le_of_dvd (Nat.Prime.two_le (Nat.minFac_prime H)) (Nat.dvd_trans (Nat.minFac_dvd m) h1')
    have t3:p≥2:=Nat.Prime.two_le hp
    omega
  · push_neg at H
    have t1:(a:ZMod p)=1:=orderOf_eq_one_iff.mp H
    have t2:p∣a-1:=by
      have k1:((a-1):ZMod p)=0:=by exact Lean.Grind.CommRing.sub_eq_zero_iff.mpr t1
      have k1':(a:ZMod p)=(1:ℕ):=by simp;exact t1
      have k2:a≡1[MOD p]:=by apply (ZMod.eq_iff_modEq_nat p).mp k1'
      have k3:a%p=1%p:=by exact k2
      have k4:(a-1)%p=0:=by exact Nat.sub_mod_eq_zero_of_mod_eq k2
      exact Nat.dvd_of_mod_eq_zero k4
    have t3:multiplicity p (b^a) ≤ multiplicity p (a^b-1):=(FiniteMultiplicity.multiplicity_le_multiplicity_iff
      (Nat.finiteMultiplicity_iff.mpr (⟨Nat.Prime.ne_one hp,Nat.pow_pos (by omega)⟩)) (Nat.finiteMultiplicity_iff.mpr
      (⟨Nat.Prime.ne_one hp,Nat.zero_lt_sub_of_lt (Nat.one_lt_pow (by omega) h_1.1)⟩))).mpr (by
        intro n hn
        exact Nat.dvd_trans hn h_2)
    have t4:multiplicity p (b^a) =a*(multiplicity p b):=FiniteMultiplicity.multiplicity_pow (Nat.prime_iff.mp hp)
      (Nat.finiteMultiplicity_iff.mpr ⟨Nat.Prime.ne_one hp,by omega⟩)
    have t5(n:ℕ)(hn:n>0):padicValNat p n=multiplicity p n:=padicValNat_def' (Nat.Prime.ne_one hp) hn
    simp[t4,← t5 b (by omega),← t5 (a^b-1) (Nat.zero_lt_sub_of_lt (Nat.one_lt_pow (by omega) (by omega)))] at t3
    by_cases H1:p≠2
    · have t6:padicValNat p (a^b-1^b)=(padicValNat p (a-1))+padicValNat p b:=by
        apply padicValNat.pow_sub_pow (Nat.Prime.odd_of_ne_two hp H1) h_1.1 t2 ?_ (by omega)
        by_contra w
        have w1:p∣a-(a-1):=Nat.dvd_sub w t2
        have w2:a-(a-1)=1:=by omega
        simp[w2] at w1
        have w3:p≥2:=Nat.Prime.two_le hp
        omega
      simp at t6
      simp[t6] at t3
      have t7:(a-1)*padicValNat p b≤padicValNat p (a-1):=Nat.mul_le_add_right.mp (by omega)
      have t8:padicValNat p b≥1:=one_le_padicValNat_of_dvd (by omega) (Nat.minFac_dvd b)
      have t9:p^(padicValNat p (a-1))∣a-1:=pow_padicValNat_dvd
      have t10:p^(padicValNat p (a-1))≤ a-1:=Nat.le_of_dvd (by omega) t9
      have t11:2^(padicValNat p (a-1))≤p^(padicValNat p (a-1)):=Nat.pow_le_pow_left (Nat.Prime.two_le hp) (padicValNat p (a - 1))
      have t12:(padicValNat p (a-1))<2^(padicValNat p (a-1)):=Nat.lt_two_pow_self
      have t13:a-1≤ (a-1)*padicValNat p b:=Nat.le_mul_of_pos_right (a - 1) t8
      omega
    · push_neg at H1
      simp[H1] at t3
      have t4:padicValNat 2 (a^b-1^b)+1=padicValNat 2 (a+1) +padicValNat 2 (a-1) + padicValNat 2 b:=by
        apply padicValNat.pow_two_sub_pow h_1.1 (by simp[H1] at t2;tauto) ?_ (by omega) ?_
        simp[H1] at t2
        obtain⟨k,hk⟩:=t2
        have hk':a=2*k+1:=by omega
        refine Odd.not_two_dvd_nat (odd_iff_exists_bit1.mpr (by use k))
        have r1:p∣ b:=Nat.minFac_dvd b
        simp[H1] at r1
        exact (even_iff_exists_two_nsmul b).mpr r1
      apply congrArg (fun x=>x-1) at t4
      simp at t4
      rw[t4] at t3
      have t5:(a-1)*(padicValNat 2 b)≤(padicValNat 2 (a+1))+(padicValNat 2 (a-1))-1:=Nat.mul_le_add_right.mp (by omega)
      have t6:padicValNat 2 b≥1:=one_le_padicValNat_of_dvd (by omega) (by
        have r1:p∣ b:=Nat.minFac_dvd b
        simp[H1] at r1
        tauto)
      by_cases H2:padicValNat 2 b≥2
      ·
        have t9:2^(padicValNat 2 (a-1))∣a-1:=pow_padicValNat_dvd
        have t10:2^(padicValNat 2 (a-1))≤ a-1:=Nat.le_of_dvd (by omega) t9
        have t12:(padicValNat 2 (a-1))<2^(padicValNat 2 (a-1)):=Nat.lt_two_pow_self
        have t13:(padicValNat 2 (a-1))≤a-2:=by omega
        have t9':2^(padicValNat 2 (a+1))∣a+1:=pow_padicValNat_dvd
        have t10':2^(padicValNat 2 (a+1))≤ a+1:=Nat.le_of_dvd (by omega) t9'
        have t12':(padicValNat 2 (a+1))<2^(padicValNat 2 (a+1)):=Nat.lt_two_pow_self
        have t13':(padicValNat 2 (a+1))≤a:=by omega
        have t5':(a-1)*2≤ (a - 1) * padicValNat 2 b:=Nat.mul_le_mul_left (a - 1) H2
        omega
      ·
        have t7:padicValNat 2 b=1:=by omega
        simp[t7] at t3
        have t9:2^(padicValNat 2 (a-1))∣a-1:=pow_padicValNat_dvd
        have t10:2^(padicValNat 2 (a-1))≤ a-1:=Nat.le_of_dvd (by omega) t9
        have t11:2*((padicValNat 2 (a-1))-1)≤2^((padicValNat 2 (a-1))-1):=Nat.mul_le_pow (by trivial) ((padicValNat 2 (a - 1))-1)
        have t9':2^(padicValNat 2 (a+1))∣a+1:=pow_padicValNat_dvd
        have t10':2^(padicValNat 2 (a+1))≤ a+1:=Nat.le_of_dvd (by omega) t9'
        have t11':2*((padicValNat 2 (a+1))-1)≤2^((padicValNat 2 (a+1))-1):=Nat.mul_le_pow (by trivial) ((padicValNat 2 (a + 1))-1)
        have t12:2*((padicValNat 2 (a-1))-1)*2≤(2^((padicValNat 2 (a-1))-1))*2^1:=by omega
        have t12_0:(padicValNat 2 (a-1))≥1:=by
          rw [H1] at t2
          refine one_le_padicValNat_of_dvd ?_ t2
          omega
        have t12':(2^((padicValNat 2 (a-1))-1))*2^1=2^((padicValNat 2 (a-1))):=by rw[← pow_add];simp;omega
        rw[t12'] at t12
        simp[mul_comm,← mul_assoc] at t12
        have t14':4*((padicValNat 2 (a-1)))≤4+(a-1):=by omega
        have t12':2*((padicValNat 2 (a+1))-1)*2≤(2^((padicValNat 2 (a+1))-1))*2^1:=by omega
        have t12_0':(padicValNat 2 (a+1))≥1:=by
          have a_odd : Odd a := by
            rw [H1] at t2
            have k1':Even (a-1):=by exact (even_iff_exists_two_nsmul (a - 1)).mpr t2
            refine Nat.odd_iff.mpr ?_
            have k1'':(a-1)%2=0:=by exact Nat.even_iff.mp k1'
            omega
          have even_a_plus_one : Even (a + 1) := a_odd.add_one
          refine one_le_padicValNat_of_dvd ?_ ?_
          omega
          have k1:(a+1)%2=0:=by exact Nat.even_iff.mp even_a_plus_one
          exact Nat.dvd_of_mod_eq_zero k1
        have t12'':(2^((padicValNat 2 (a+1))-1))*2^1=2^((padicValNat 2 (a+1))):=by rw[← pow_add];simp;omega
        rw[t12''] at t12'
        simp[mul_comm,← mul_assoc] at t12'
        have t14':4*((padicValNat 2 (a+1)))≤a+5:=by omega
        have t15:4*a≤4+(a-1)+(a+5):=by omega
        by_cases H':a>3
        ·
          have u1:a=4:=by omega
          simp[H1,u1] at t2
        ·
          have u1:a=2∨a=3:=by omega
          cases u1
          case neg.inl K=>
            simp[K,H1] at t2
          case neg.inr K=>
            have u2:2∣b:=(Nat.minFac_eq_two_iff b).mp H1
            obtain⟨k,hk⟩:=u2
            have u3:multiplicity 2 b=(multiplicity 2 2)+multiplicity 2 k:=by
              rw[hk];
              refine multiplicity_mul (by refine Nat.prime_iff.mp (by trivial)) (Nat.finiteMultiplicity_iff.mpr (⟨by omega,by omega⟩))
            have t5''(n:ℕ)(hn:n>0):padicValNat 2 n=multiplicity 2 n:=padicValNat_def' (Nat.Prime.ne_one (by trivial)) hn
            simp[← t5'' b (by omega),← t5'' k (by omega),t7] at u3
            have u4:k≠ 0:=by omega
            simp[u4] at u3
            let q:=Nat.minFac k
            let n:=orderOf (3:ZMod q)
            have q1:q∣k:=by exact Nat.minFac_dvd k
            have q2:q∣b:=by rw[hk];exact Nat.dvd_mul_left_of_dvd q1 2
            have q3:q∣b^a:=by refine Dvd.dvd.pow q2 (by omega)
            have q4:q∣a^b-1:=by exact Nat.dvd_trans q3 h_2
            simp[K] at q4
            have q5:(3:ZMod q)^b=1:=by
              have b3pos:3^b>1:=by refine Nat.one_lt_pow ?_ ?_;all_goals omega
              set e:=3^b-1 with he
              have he':3^b=e+1:=by omega
              have k1:p∣b:=by exact Nat.minFac_dvd b
              have k2:p∣b^3:=by refine Dvd.dvd.pow k1 ?_;omega
              rw [K] at h_2
              have k3:p∣e:=by exact Nat.dvd_trans k2 h_2
              have k3':(p:ℤ)∣e:=by exact Int.ofNat_dvd.mpr k3
              norm_cast
              rw [he']
              simp
              exact (ZMod.natCast_zmod_eq_zero_iff_dvd e q).mpr q4
            have q6:(3:ZMod q)^(q-1)=1:=by
              sorry
            have hn:n>0:=by refine IsOfFinOrder.orderOf_pos (isOfFinOrder_iff_pow_eq_one.mpr (by
              use b
              refine ⟨by omega,q5⟩))
            have q5':n∣b:=by exact orderOf_dvd_of_pow_eq_one q5
            have q6':n∣q-1:=by exact orderOf_dvd_of_pow_eq_one q6
            have q7:q>2:=by
              by_contra qneg
              interval_cases q
              omega
              --q=1
              sorry
              omega
            by_cases P:n>2
            ·
              sorry
            · have u1:n=1∨n=2:=by omega
              have Q:q=2:=by

                sorry
              omega
