import Mathlib

set_option maxHeartbeats 500000

/-
Theorem: For natural numbers a > 1 and b > 1, if b^a divides a^b - 1, then a = 3 and b = 2.
-/

theorem LTE_problems3 (a b : ℕ) (h_1: a > 1 ∧ b > 1) (h_2: b^a ∣ a ^b - 1) : a = 3 ∧ b = 2 := by
  -- Let p be the smallest prime factor of b
  let p:=Nat.minFac b
  have hp:Nat.Prime p:=Nat.minFac_prime (by omega)
  have hp':Fact (Nat.Prime p):={ out := hp }
  -- Let m be the order of a in ZMod p
  let m:=orderOf (a:ZMod p)

  -- First show that a^b ≡ 1 mod p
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

  -- By Fermat's Little Theorem, a^(p-1) ≡ 1 mod p
  have h2:(a:ZMod p)^(p-1)=1:=by
    have h_ne_zero : (a : ZMod p) ≠ 0 := by
      intro h
      have h1' := h1
      rw [h, zero_pow] at h1'
      · exact zero_ne_one h1'
      · have hb : b ≠ 0 := by omega
        exact hb
    exact ZMod.pow_card_sub_one_eq_one h_ne_zero

  -- Since order divides any exponent that yields 1, m divides both b and p-1
  have h1':m∣b:=orderOf_dvd_of_pow_eq_one h1
  have h2':m∣p-1:=orderOf_dvd_of_pow_eq_one h2
  -- Case analysis on whether m = 1
  by_cases H:m≠1
  · -- Case when m ≠ 1: Let q be the smallest prime factor of m
    let q:=Nat.minFac m
    -- Establish inequalities between q and p
    have t1:q≤p-1:=Nat.le_of_dvd (Nat.zero_lt_sub_of_lt (Nat.Prime.one_lt hp)) (Nat.dvd_trans (Nat.minFac_dvd m) h2')
    have t2:p≤q:=Nat.minFac_le_of_dvd (Nat.Prime.two_le (Nat.minFac_prime H)) (Nat.dvd_trans (Nat.minFac_dvd m) h1')
    have t3:p≥2:=Nat.Prime.two_le hp
    -- These inequalities force p = 2 and q = 2, leading to contradiction
    omega
  · -- Case when m = 1
    push_neg at H
    have t1:(a:ZMod p)=1:=orderOf_eq_one_iff.mp H
    have t2:p∣a-1:=by
      have k1:((a-1):ZMod p)=0:=by exact Lean.Grind.CommRing.sub_eq_zero_iff.mpr t1
      have k1':(a:ZMod p)=(1:ℕ):=by simp;exact t1
      have k2:a≡1[MOD p]:=by apply (ZMod.eq_iff_modEq_nat p).mp k1'
      have k3:a%p=1%p:=by exact k2
      have k4:(a-1)%p=0:=by exact Nat.sub_mod_eq_zero_of_mod_eq k2
      exact Nat.dvd_of_mod_eq_zero k4
    -- Compare p-adic valuations of both sides of the divisibility
    have t3:multiplicity p (b^a) ≤ multiplicity p (a^b-1):=(FiniteMultiplicity.multiplicity_le_multiplicity_iff
      (Nat.finiteMultiplicity_iff.mpr (⟨Nat.Prime.ne_one hp,Nat.pow_pos (by omega)⟩)) (Nat.finiteMultiplicity_iff.mpr
      (⟨Nat.Prime.ne_one hp,Nat.zero_lt_sub_of_lt (Nat.one_lt_pow (by omega) h_1.1)⟩))).mpr (by
        intro n hn
        exact Nat.dvd_trans hn h_2)
    -- Simplify the multiplicity expressions
    have t4:multiplicity p (b^a) =a*(multiplicity p b):=FiniteMultiplicity.multiplicity_pow (Nat.prime_iff.mp hp)
      (Nat.finiteMultiplicity_iff.mpr ⟨Nat.Prime.ne_one hp,by omega⟩)
    have t5(n:ℕ)(hn:n>0):padicValNat p n=multiplicity p n:=padicValNat_def' (Nat.Prime.ne_one hp) hn
    simp[t4,← t5 b (by omega),← t5 (a^b-1) (Nat.zero_lt_sub_of_lt (Nat.one_lt_pow (by omega) (by omega)))] at t3
    -- Case analysis on whether p = 2
    by_cases H1:p≠2
    · -- Case when p is an odd prime
      have t6:padicValNat p (a^b-1^b)=(padicValNat p (a-1))+padicValNat p b:=by
        apply padicValNat.pow_sub_pow (Nat.Prime.odd_of_ne_two hp H1) h_1.1 t2 ?_ (by omega)
        by_contra w
        have w1:p∣a-(a-1):=Nat.dvd_sub w t2
        have w2:a-(a-1)=1:=by omega
        simp[w2] at w1
        have w3:p≥2:=Nat.Prime.two_le hp
        omega
      simp at t6
      simp[t6] at t3
      -- Derive inequalities leading to contradiction
      have t7:(a-1)*padicValNat p b≤padicValNat p (a-1):=Nat.mul_le_add_right.mp (by omega)
      have t8:padicValNat p b≥1:=one_le_padicValNat_of_dvd (by omega) (Nat.minFac_dvd b)
      have t9:p^(padicValNat p (a-1))∣a-1:=pow_padicValNat_dvd
      have t10:p^(padicValNat p (a-1))≤ a-1:=Nat.le_of_dvd (by omega) t9
      have t11:2^(padicValNat p (a-1))≤p^(padicValNat p (a-1)):=Nat.pow_le_pow_left (Nat.Prime.two_le hp) (padicValNat p (a - 1))
      have t12:(padicValNat p (a-1))<2^(padicValNat p (a-1)):=Nat.lt_two_pow_self
      have t13:a-1≤ (a-1)*padicValNat p b:=Nat.le_mul_of_pos_right (a - 1) t8
      omega
    · -- Case when p = 2
      push_neg at H1
      simp[H1] at t3
      -- Special handling for p=2 using the 2-adic valuation formula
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
      -- Subcase analysis based on the 2-adic valuation of b
      by_cases H2:padicValNat 2 b≥2
      · -- When v_2(b) ≥ 2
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
      · -- When v_2(b) = 1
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

        -- Final case analysis on a's value
        by_cases H':a>3
        · -- a > 3 leads to contradiction
          have u1:a=4:=by omega
          simp[H1,u1] at t2
        · -- Only possible solutions are a=2 or a=3
          have u1:a=2∨a=3:=by omega
          cases u1
          case neg.inl K=>
            -- a=2 case leads to contradiction
            simp[K,H1] at t2
          case neg.inr K=>
            -- a=3 case: prove b must be 2
            have u2:2∣b:=(Nat.minFac_eq_two_iff b).mp H1
            obtain⟨k,hk⟩:=u2
            have u3:multiplicity 2 b=(multiplicity 2 2)+multiplicity 2 k:=by
              rw[hk];
              refine multiplicity_mul (by refine Nat.prime_iff.mp (by trivial)) (Nat.finiteMultiplicity_iff.mpr (⟨by omega,by omega⟩))
            have t5''(n:ℕ)(hn:n>0):padicValNat 2 n=multiplicity 2 n:=padicValNat_def' (Nat.Prime.ne_one (by trivial)) hn
            simp[← t5'' b (by omega),← t5'' k (by omega),t7] at u3
            have u4:k≠ 0:=by omega
            simp[u4] at u3

            -- Case analysis on k (where b = 2k)
            by_cases k_case: k = 1
            · -- Case k = 1: then b = 2, a = 3, so we're done
              exact ⟨K, by simp [k_case, hk]⟩
            · -- Case k > 1: proceed with the q argument
              have k_ne_one: k ≠ 1 := k_case
              let q:=Nat.minFac k
              let n:=orderOf (3:ZMod q)
              -- q divides k and thus b
              have q1:q∣k:=by exact Nat.minFac_dvd k
              have q2:q∣b:=by rw[hk];exact Nat.dvd_mul_left_of_dvd q1 2
              have q3:q∣b^a:=by refine Dvd.dvd.pow q2 (by omega)
              have q4:q∣a^b-1:=by exact Nat.dvd_trans q3 h_2
              simp[K] at q4
              -- Thus 3^b ≡ 1 mod q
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
              -- Since k > 1 and odd, we have k ≥ 3, so b = 2k ≥ 6
              have h_q_ne_3:q≠3:=by
                intro h
                simp_all [h]
                have eq_1: (3:ZMod 3)^b = 0:=by
                  calc (3:ZMod 3)^b = (0:ZMod 3)^b := by exact rfl
                  _ = (0:ℕ) := by
                    have h_pos_b:b>0:=by omega
                    apply zero_pow
                    omega
                have eq_2: (3:ZMod 3)^b = 1:=by
                  rw [h] at q5
                  rw [←q5]
                  exact congrArg (HPow.hPow 3) hk
                have: (0: ZMod 3) ≠ (1: ZMod 3):=by norm_num
                exact this (eq_1.symm.trans eq_2)

              have h_q_prime:Nat.Prime q:= by exact Nat.minFac_prime (by omega)

              have h_q_ge_5:q≥5:= by
                have h_q_ne_4:q≠4:=by
                  intro h
                  rw [h] at h_q_prime
                  have : ¬Nat.Prime 4 := by norm_num
                  exact this h_q_prime
                have h_q_ne_2:q≠2:=by
                  intro h
                  have q1:q∣k:=by exact Nat.minFac_dvd k
                  have h_2_div_k:2∣k:=by rw [←h]; exact q1
                  have h1 : k % 2 = 1 := u3
                  have h2 : k % 2 = 0 := Nat.mod_eq_zero_of_dvd h_2_div_k
                  rw [h2] at h1
                  exact Nat.zero_ne_one h1
                have : q ≥ 5 := by
                  have q_ge_2 : q ≥ 2 := Nat.Prime.two_le h_q_prime
                  omega
                omega
              -- 3 is nonzero mod q
              have h_3_ne_0 :(3:ZMod q) ≠ 0:= by
                  intro h_3_eq_0
                  have q_dvd : q ∣ 3:=by
                    exact (ZMod.natCast_zmod_eq_zero_iff_dvd _ _).mp h_3_eq_0
                  have : q ≤ 3 := Nat.le_of_dvd (by norm_num) q_dvd
                  omega
              -- Helper lemma for extracting odd prime factors
              have sdiff_nonempty_of_ne_singleton
                : ∀ fin_set : Finset ℕ, (hne : fin_set ≠ {2}) → (hne' : fin_set.Nonempty) →
                  (fin_set \ {2}).Nonempty := by
                intro fin_set hne hne'
                -- Case 1: `fin_set` is a singleton `{x}`
                by_cases h1 : ∃ x, fin_set = {x}
                · rcases h1 with ⟨x, rfl⟩
                  -- `{x} ≠ {2}` so `x ≠ 2` and hence `x ∈ {x} \ {2}`
                  have x_ne : x ≠ 2 := by simpa using hne
                  exact ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_singleton_self x, Finset.notMem_singleton.mpr x_ne⟩⟩

                -- Case 2: `fin_set` is not a singleton
                ·
                  -- from nonempty we know `fin_set.card ≠ 0`
                  have nz : fin_set.card ≠ 0 := fin_set.card_ne_zero.mpr hne'
                  -- from ¬∃ x, fin_set = {x} we get `fin_set.card ≠ 1`
                  have ne1 : fin_set.card ≠ 1 := by
                    intro hcard1
                    rcases Finset.card_eq_one.mp hcard1 with ⟨x, rfl⟩
                    exact h1 ⟨x, rfl⟩
                  -- now `1 < fin_set.card`
                  have card_gt : 1 < fin_set.card :=
                    Nat.one_lt_iff_ne_zero_and_ne_one.mpr ⟨nz, ne1⟩
                  -- pick some `x ∈ fin_set` with `x ≠ 2`
                  rcases fin_set.exists_mem_ne card_gt 2 with ⟨x, hx_mem, hx_ne⟩
                  exact ⟨x, Finset.mem_sdiff.mpr ⟨hx_mem, Finset.notMem_singleton.mpr hx_ne⟩⟩


              haveI : Fact (Nat.Prime q) := ⟨h_q_prime⟩

              -- By Fermat's Little Theorem, 3^(q-1) ≡ 1 mod q
              have q6: (3:ZMod q)^(q-1)=1:= by
                exact ZMod.pow_card_sub_one_eq_one h_3_ne_0

              -- Thus the order n divides both q-1 and b
              have q7:n∣q-1:=by
                exact orderOf_dvd_of_pow_eq_one q6
              have q8:n∣(2*k):=by
                have h_n_div_b: n∣b:=by exact orderOf_dvd_of_pow_eq_one q5
                have h_n_div_2k: n∣2*k:=by
                  rw [hk] at h_n_div_b
                  exact h_n_div_b
                exact h_n_div_2k

              -- Therefore q divides 3^n - 1
              have q9: q ∣ 3^n - 1:=by
                have : (3 : ZMod q)^n = 1 := pow_orderOf_eq_one (3 : ZMod q)
                have h_n_mod_q: ((3^n - 1:ℕ): ZMod q) = 0 := by simp [this]
                exact (ZMod.natCast_zmod_eq_zero_iff_dvd (3^n - 1) q).mp h_n_mod_q

              have h_n_pos: n > 0 := by
                  haveI : Fact (Nat.Prime q) := ⟨h_q_prime⟩
                  have h_finite_order: IsOfFinOrder (3 : ZMod q) := by
                    refine isOfFinOrder_iff_pow_eq_one.mpr ?_
                    use q-1
                    exact ⟨by omega, q6⟩
                  have h_pos_oder: 0 < orderOf (3 : ZMod q):= orderOf_pos_iff.mpr h_finite_order
                  omega

              -- Case analysis on n's value
              cases Nat.lt_trichotomy n 1 with
              | inl h =>
                -- n < 1, so n = 0 (impossible since n > 0)
                exfalso
                have : n = 0 := by omega
                rw [this] at h_n_pos
                exact Nat.lt_irrefl 0 h_n_pos
              | inr h =>
                cases h with
                | inl h =>
                  -- n = 1 implies q divides 2
                  have h_q_div: q ∣ 2:=by
                    calc q ∣ 3^n - 1:=q9
                    _ = 3^1 - 1:=by simp only [h]
                    _ = 2 := by norm_num
                  -- But q ≥ 5, contradiction
                  have: q ≤ 2 := Nat.le_of_dvd (by norm_num) h_q_div
                  linarith
                | inr h =>
                  -- n > 1
                  cases Nat.lt_trichotomy n 2 with
                  | inl h' =>
                    -- n < 2, but n > 1, impossible
                    omega
                  | inr h' =>
                    cases h' with
                    | inl h' =>
                      -- n = 2 implies q divides 8
                      have h_q_div: q ∣ 8:=by
                        calc q ∣ 3^n - 1:=q9
                        _ = 3^2 - 1:=by simp only [h']
                        _ = 8 := by norm_num
                      -- But q ≥ 5, check possible cases
                      have: q ≤ 8 := Nat.le_of_dvd (by norm_num) h_q_div
                      interval_cases q
                      · -- q = 5: contradiction since 5 ∤ 8
                        norm_num at h_q_div
                      · -- q = 6: contradiction since 6 is not prime
                        norm_num at h_q_prime
                      · -- q = 7: contradiction since 7 ∤ 8
                        norm_num at h_q_div
                      · -- q = 8: contradiction since 8 is not prime
                        norm_num at h_q_prime

                    | inr h' =>
                       -- n > 2
                      have n_has_prime_factor: n.primeFactors.Nonempty:= Nat.nonempty_primeFactors.mpr (by linarith)

                      have eq_prod_primeFactors : ∀ (m : ℕ), m ≠ 0 → m = ∏ p ∈ m.primeFactors, p ^ m.factorization p := by
                        intro m hm
                        rw [← Nat.prod_factorization_eq_prod_primeFactors]
                        exact (Nat.factorization_prod_pow_eq_self hm).symm

                      -- Show n cannot have only 2 as prime factor
                      have n_has_odd_prime_factor: n.primeFactors ≠ {2}:= by
                        by_contra h
                        let m := n.factorization 2
                        have h_pow_2: n = 2 ^ m := by
                           calc n = ∏ p ∈ n.primeFactors, p ^ n.factorization p := eq_prod_primeFactors n (by omega)
                           _ = 2 ^ n.factorization 2 := by
                             rw [h, Finset.prod_singleton]
                           _ = 2 ^ m := by simp [m]

                        -- Since n ∣ 2k and k is odd, n must be ≤ 2
                        have h_fin: FiniteMultiplicity 2 (2 * k):= by exact Nat.finiteMultiplicity_iff.mpr (⟨by omega,by omega⟩)
                        have h_div_2k: 2 ^ m ∣ 2 * k:= by
                          rw [h_pow_2] at q8
                          exact q8
                        have h_2adic_ineq: m ≤ multiplicity 2 (2 * k) := by exact (FiniteMultiplicity.pow_dvd_iff_le_multiplicity h_fin).mp (by omega)
                        have: m ≤ 1 := by
                          calc
                            m ≤ multiplicity 2 (2 * k) := h_2adic_ineq
                            _ = multiplicity 2 2 + multiplicity 2 k := multiplicity_mul (Nat.Prime.prime (by decide)) h_fin
                            _ = 1 + multiplicity 2 k := by simp
                            _ ≤ 1 + 0:= by
                              simp [u3]
                              refine multiplicity_eq_zero.mpr ?_
                              exact Nat.two_dvd_ne_zero.mpr u3
                        -- But n > 2 contradicts n ≤ 2
                        have: n ≤ 2 := by
                          calc
                            n = 2 ^ m := h_pow_2
                            _ ≤ 2 ^ 1 := by
                              exact Nat.pow_le_pow_right (by omega) this
                            _ = 2 := by simp

                        omega

                      -- Now obtain an odd prime factor p₀ of n
                      let odd_prime_factors := (n.primeFactors \ {2})
                      have : odd_prime_factors.Nonempty := sdiff_nonempty_of_ne_singleton n.primeFactors n_has_odd_prime_factor n_has_prime_factor
                      have h_n_has_odd_prime_factor : ∃ x, x ∈ odd_prime_factors := Finset.Nonempty.exists_mem this
                      obtain ⟨p₀, hp₀⟩ := h_n_has_odd_prime_factor
                      have h_p₀_prime_factor: p₀ ∈ n.primeFactors:=
                         (Finset.mem_sdiff.mp hp₀).1
                      have h_p₀_prime: Nat.Prime p₀ := Nat.prime_of_mem_primeFactors h_p₀_prime_factor

                      -- p₀ divides n which divides 2k
                      have h_p₀_dvd_2k: p₀ ∣ 2*k:= by
                        have h_p₀_dvd_n: p₀ ∣ n := Nat.dvd_of_mem_primeFactors h_p₀_prime_factor
                        exact Nat.dvd_trans h_p₀_dvd_n q8
                      -- p₀ is odd (since it's in the odd factors)
                      have h_p₀_not_dvd_2: ¬p₀ ∣ 2:= by
                        have p₀_ge_2: 2 ≤ p₀ := Nat.Prime.two_le h_p₀_prime
                        have h_p₀_ne_2: p₀ ≠ 2 := Finset.notMem_singleton.mp (Finset.mem_sdiff.mp hp₀).2
                        have h_ge_3: p₀ ≥ 3 := by omega
                        exact Nat.not_dvd_of_pos_of_lt (by norm_num) h_ge_3
                      -- Thus p₀ must divide k
                      have h_p₀_dvd_k: p₀ ∣ k:= by
                        have h_div_2_factor :  p₀ ∣ 2 ∨ p₀ ∣ k:= (Prime.dvd_mul (Nat.Prime.prime h_p₀_prime)).mp h_p₀_dvd_2k
                        have : ¬p₀ ∣ 2:=h_p₀_not_dvd_2
                        simp[this] at h_div_2_factor
                        exact h_div_2_factor
                      -- p₀ divides q-1 since n divides q-1
                      have h_p₀_dvd_q_minus_1: p₀ ∣ q - 1:= by
                        calc p₀ ∣ n:= by exact Nat.dvd_of_mem_primeFactors h_p₀_prime_factor
                        _ ∣ q - 1:= by exact q7
                     -- This implies p₀ < q
                      have h_p₀_le_q_minus_1: p₀ < q:= by
                         have h_le: p₀ ≤ q - 1 := Nat.le_of_dvd (Nat.zero_lt_sub_of_lt (Nat.Prime.one_lt h_q_prime)) h_p₀_dvd_q_minus_1
                         omega

                      -- But q is the minimal prime factor of k, so p₀ ≥ q
                      have h_p₀_ge_q: p₀ ≥ q:= by
                        apply Nat.minFac_le_of_dvd
                        . exact Nat.Prime.two_le h_p₀_prime
                        . exact h_p₀_dvd_k

                      -- Contradiction: p₀ < q and p₀ ≥ q
                      omega
