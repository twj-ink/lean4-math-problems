import Mathlib
open Nat

lemma LTE2 (x y : ℤ) (hxy:x≠-y)(p n: ℕ) (hn: n > 0 ∧ Odd n) (hp: Odd p ∧ Nat.Prime p ∧ ¬ ( (p:ℤ) ∣ x ∨ (p:ℤ) ∣ y) ∧ (p:ℤ) ∣ x + y) : padicValInt p |x^n + y^n| = padicValInt p |x + y| + padicValInt p n := by
  have LTE (x y : ℤ)(hxy:x≠y) (p n: ℕ) (hxy':x^n≠y^n)(hn: n > 0) (hp: Odd p ∧ Nat.Prime p ∧ ¬ ( (p:ℤ) ∣ x ∨ (p:ℤ) ∣ y) ∧ (p:ℤ) ∣ x - y) : padicValInt p |x^n - y^n| = padicValInt p |x - y| + padicValInt p n := by
    have h0(m:ℤ):padicValInt p (abs (m))=padicValInt p m:=by simp[padicValInt,Int.natAbs_abs m]
    have h1:emultiplicity (p:ℤ) (x ^ n - y ^ n) = emultiplicity (p:ℤ) (x - y)+emultiplicity p n:=Int.emultiplicity_pow_sub_pow hp.2.1 hp.1 (by tauto) (by tauto) n
    have hp':Fact (p.Prime):={ out := hp.2.1 }
    have t1: emultiplicity p n= multiplicity (p:ℤ) n:=by norm_cast;refine FiniteMultiplicity.emultiplicity_eq_multiplicity (Nat.finiteMultiplicity_iff.mpr (⟨Nat.Prime.ne_one (by tauto),hn⟩))
    have t2:padicValInt p n=multiplicity (p:ℤ) n:=by refine padicValInt.of_ne_one_ne_zero (Nat.Prime.ne_one (by tauto)) (by omega)
    rw[h0 (x-y),h0 (x^n-y^n),padicValInt.of_ne_one_ne_zero (Nat.Prime.ne_one (by tauto)),padicValInt.of_ne_one_ne_zero (Nat.Prime.ne_one (by tauto)),t2]
    rw[← Eq.symm (FiniteMultiplicity.emultiplicity_eq_multiplicity (padicValRat.finite_int_prime_iff.mpr (by omega))),← Eq.symm (FiniteMultiplicity.emultiplicity_eq_multiplicity (padicValRat.finite_int_prime_iff.mpr (by omega))),t1] at h1
    norm_cast at h1
    norm_cast
    all_goals omega
  have hxy':x^n≠(-y)^n:=fun a => hxy (Odd.pow_injective hn.2 a)
  have hp':Odd p ∧ Nat.Prime p ∧ ¬ ( (p:ℤ) ∣ x ∨ (p:ℤ) ∣ -y) ∧ (p:ℤ) ∣ x - (-y) :=by simp[hp]
  let r:=LTE x (-y) hxy p n hxy'  hn.1 hp'
  have r1:x ^ n - (-y) ^ n=x^n+y^n:=by ring_nf;simp[Odd.neg_one_pow (hn.2)]
  simp[r1] at r
  exact r
/--
Given positive integers x, y, n, k with x > 0, y > 0, n > 0, k > 1, gcd x y = 1,
and 3^n = x^k + y^k, then n = 2.
-/
theorem LTE_problems1 (n x y k : ℕ)
  (hxy_pos : x > 0 ∧ y > 0) (hn_pos : n > 0) (hk_gt1 : k > 1) (h_gcd : Nat.gcd x y = 1)
  (h_eq : 3 ^ n = x ^ k + y ^ k) : n = 2 := by
  -- First, show 3 ∤ x and 3 ∤ y, since gcd x y = 1 and 3 divides neither both nor one alone.
  have h3_not_x : 3 ∣ x → False := by
    intro hx
    have hx' : ∃ x',x = 3 * x' := by exact hx
    obtain ⟨x', hxx'⟩ := hx'
    have h1 : x ^ k = 3 ^ k * x' ^ k := by
      rw [hxx']
      exact Nat.mul_pow 3 x' k
    have h2 : 3 ∣ x ^ k := by
      rw [h1]
      refine Nat.dvd_mul_right_of_dvd ?_ (x' ^ k)
      refine dvd_pow_self 3 ?_
      omega
    have h3 : 3 ∣ y ^ k := by
      sorry
    -- 这里证明了h3，说明3|y，而假设的是3|x，与gcd(x,y)矛盾
    sorry

  have h3_not_y : 3 ∣ y → False := by
    intro hy
    have hy : ∃ y', y = 3 * y' := by exact hy
    obtain ⟨y', hyy'⟩ := hy
    have h4 : y ^ k = 3 ^ k * y' ^ k := by
      rw [hyy']
      exact Nat.mul_pow 3 y' k
    have h5 : 3 ∣ y ^ k := by
      rw [h4]
      refine Nat.dvd_mul_right_of_dvd ?_ (y' ^ k)
      refine dvd_pow_self 3 ?_
      omega
    have h6 : 3 ∣ x ^ k := by
      sorry
    -- 这里与上面一样
    sorry

  have hx3_mod : x % 3 ≠ 0 := by
    by_contra hx3_eq
    have hx3 : 3 ∣ x := by
      exact Nat.dvd_of_mod_eq_zero hx3_eq
    exact h3_not_x hx3
  have hy3_mod : y % 3 ≠ 0 := by
    by_contra hy3_eq
    have hy3 : 3 ∣ y := by
      exact Nat.dvd_of_mod_eq_zero hy3_eq
    exact h3_not_y hy3
  have hxyk_mod3: (x ^ k + y ^ k) % 3 = 0 := by
    rw [← h_eq]
    refine dvd_iff_mod_eq_zero.mp ?_
    refine dvd_pow_self 3 ?_
    exact Nat.ne_zero_of_lt hn_pos
  -- 接下来证明 k是奇数 且 x模3与y模3必定一个是1一个是2
  have hk_odd : Odd k := by
    have hrec_mod3: (x ^ k + y ^ k) % 3 = ((x % 3) ^ k + (y % 3) ^ k) % 3 := by
      calc (x ^ k + y ^ k) % 3
        _ = ((x ^ k) % 3 + (y ^ k) % 3) % 3 := by simp [Nat.add_mod]
        _ = ((x % 3) ^ k + (y % 3) ^ k) % 3 := by simp [Nat.pow_mod]
    have hx1 : x % 3 = 1 ∨ x % 3 = 2 := by
      by_contra hxneg
      omega
    have hy1 : y % 3 = 1 ∨ y % 3 = 2 := by
      by_contra
      omega
    -- We check cases (omitted) to conclude k is odd.
    cases hx1 with
    | inl hx1_l =>
      -- 现在处理 x % 3 = 1 的情况
      cases hy1 with
      | inl hy1_l =>
        rw [hx1_l, hy1_l] at hrec_mod3
        have honek : (1 ^ k + 1 ^ k) % 3 ≠ 0 := by
          norm_num
        rw [← hrec_mod3] at honek
        exact False.elim (honek hxyk_mod3)
      | inr hy1_r =>
        simp [hx1_l, hy1_r, hxyk_mod3] at hrec_mod3
        have pow_mod3 : ∀ n : ℕ, 2 ^ n % 3 = if Even n then 1 else 2 := by
          intro n
          induction n with
          | zero => simp
          | succ n ih =>
            rw [pow_succ, Nat.mul_mod]
            cases Nat.even_or_odd n with
            | inl even_n =>
              rw [if_pos even_n] at ih
              rw [ih]
              simp
              have odd_n1 : ¬ Even (n + 1) := by
                refine not_even_iff.mpr ?_
                have : n % 2 = 0 := by exact even_iff.mp even_n
                exact succ_mod_two_eq_one_iff.mpr this
              simp [odd_n1]
            | inr odd_n =>
              rw [if_neg (not_even_iff_odd.mpr odd_n)] at ih
              rw [ih]
              simp
              have even_n1 : Even (n + 1) := by
                exact Odd.add_one odd_n
              simp [even_n1]
        -- 由 h 得出 2^k ≡ 2 mod 3
        have h7 : 2 ^ k % 3 = 2 := by
          have t1 : 1 + 2 ^ k ≡ 0 [MOD 3] := by exact id (Eq.symm hrec_mod3)
          have t2 : 2 ^ k ≡ 2 [MOD 3] := by
            exact ModEq.add_left_cancel (congrArg (HMod.hMod 1) rfl) t1
          exact t2


    | inr hx1_r =>
      -- 现在处理 x % 3 = 2 的情况
      cases hy1 with
      | inl hy1_l =>
        simp [hx1_r, hy1_l, hxyk_mod3] at hrec_mod3
        -- 和上方sorry的目标一模一样
        sorry
      | inr hy1_r =>
        rw [hx1_r, hy1_r] at hrec_mod3
        have honek : (2 ^ k + 2 ^ k) % 3 ≠ 0 := by
          sorry
        rw [← hrec_mod3] at honek
        exact False.elim (honek hxyk_mod3)

  -- Now we can apply LTE: since 3 ∣ x + y (as x ≡ -y mod 3), and k is odd, by LTE lemma,
  -- Since 3 ∣ x + y, as x ≡ -y mod 3 by coprimality and positivity
  have h_lt : 3 ∣ x + y := by
    -- Since 3^n = x^k + y^k and 3 ∤ x, 3 ∤ y, so x ≡ -y mod 3
    have h1 : (x ^ k + y ^ k) % 3 = 0 := by rw [←h_eq]; exact Nat.mod_eq_zero_of_dvd (dvd_pow_self 3 (by linarith))
    have hx : x % 3 ≠ 0 := by
      intro hx0
      have : 3 ∣ x := Nat.dvd_of_mod_eq_zero hx0
      have : 3 ∣ x ∧ 3 ∣ y → 3 ∣ Nat.gcd x y := fun ⟨h1, h2⟩ => Nat.dvd_gcd h1 h2
      have := this ⟨Nat.dvd_of_mod_eq_zero hx0, by linarith⟩
      rw [h_gcd] at this
      have h : x ∣ 1 ↔ x = 1 := Nat.dvd_one
    have hy : y % 3 ≠ 0 := by
      intro hy0
      have : 3 ∣ y := Nat.dvd_of_mod_eq_zero hy0
      have : 3 ∣ x ∧ 3 ∣ y → 3 ∣ Nat.gcd x y := fun ⟨h1, h2⟩ => Nat.dvd_gcd h1 h2
      have := this ⟨by linarith, Nat.dvd_of_mod_eq_zero hy0⟩
      rw [h_gcd] at this
      -- 3 ∣ 1 is impossible
      have : 3 ∣ 1 := this
      contradiction
    have hxy : x % 3 ≠ 0 ∧ y % 3 ≠ 0 := ⟨hx, hy⟩
    -- The only nonzero residues mod 3 are 1 and 2, and 1^k + 2^k ≡ 0 mod 3 when k is odd
    have hcases : (x % 3 = 1 ∧ y % 3 = 2) ∨ (x % 3 = 2 ∧ y % 3 = 1) :=
      by
        have : x % 3 ≠ 0 := hxy.1
        have : y % 3 ≠ 0 := hxy.2
        -- Since x % 3 ≠ 0 and y % 3 ≠ 0, the only possibilities are 1 or 2 for each.
        have hx_cases : x % 3 = 1 ∨ x % 3 = 2 := by
          have h := hxy.1
          cases h1 : x % 3 <;> try { contradiction }
          · left; exact Eq.symm h1
          · right; exact h1
        have hy_cases : y % 3 = 1 ∨ y % 3 = 2 := by
          have h := hxy.2
          -- fin_cases h2 : y % 3 <;> try { contradiction }
          sorry
          · left; exact h2
          · right; exact h2
        cases hx_cases with hx1 hx2
        · cases hy_cases with hy1 hy2
          · -- x % 3 = 1, y % 3 = 1: contradiction since (1^k + 1^k) ≡ 2 mod 3
            exfalso
            have : (1 : ℕ) ^ k + (1 : ℕ) ^ k ≡ 2 [MOD 3] := by norm_num
            rw [hx1, hy1] at this
            have : (x ^ k + y ^ k) % 3 = 2 := by simp [hx1, hy1]
            rw [h1] at this
            contradiction
          · -- x % 3 = 1, y % 3 = 2
            left; exact ⟨hx1, hy2⟩
        · cases hy_cases with hy1 hy2
          · -- x % 3 = 2, y % 3 = 1
            right; exact ⟨hx2, hy1⟩
          · -- x % 3 = 2, y % 3 = 2: contradiction since (2^k + 2^k) ≡ 1 mod 3 or 2 mod 3
            exfalso
            have : (2 : ℕ) ^ k + (2 : ℕ) ^ k ≡ (2 ^ k * 2) [MOD 3] := by ring
            -- But since k is odd, 2^k ≡ 2 mod 3, so 2*2 = 4 ≡ 1 mod 3
            have : (2 : ℕ) ^ k ≡ 2 [MOD 3] := by
              induction k using Nat.strong_induction_on with k ih
              cases k
              · norm_num
              cases k
              · norm_num
              cases k
              · norm_num
              -- For k ≥ 3, 2^k mod 3 cycles every 2
              sorry
            have : (2 : ℕ) ^ k + (2 : ℕ) ^ k ≡ 1 [MOD 3] := by
              rw [this]; norm_num
            rw [hx2, hy2] at this
            have : (x ^ k + y ^ k) % 3 = 1 := by simp [hx2, hy2]
            rw [h1] at this
            contradiction
    cases hcases with h12 h21
    · rw [h12.1, h12.2]
      have : (1 : ℕ) ^ k + (2 : ℕ) ^ k ≡ 0 [MOD 3] := by
        have hk_odd : Odd k := Odd.of_gt_one hk_gt1
        rw [Nat.odd_iff] at hk_odd
        have : (2 : ℕ) ^ k ≡ 2 [MOD 3] := by
          have : 2 ^ 1 = 2 := by norm_num
          have : 2 ^ 2 = 4 := by norm_num
          have : 2 ^ 3 = 8 := by norm_num
          -- For odd k, 2^k mod 3 = 2
          have : (2 : ℕ) ^ k % 3 = 2 := by
            induction k using Nat.strong_induction_on with k ih
            cases k
            · norm_num
            cases k
            · norm_num
            cases k
            · norm_num
            -- For k ≥ 3, 2^k mod 3 cycles every 2
            have : (2 : ℕ) ^ (k + 3) % 3 = (2 : ℕ) ^ k % 3 := by
              rw [pow_add, pow_three, mul_assoc, ←mul_add, Nat.mul_mod_right, Nat.add_mod]
              norm_num
            sorry
          rw [this]
        rw [this]
        norm_num
      exact Nat.dvd_of_mod_eq_zero (by norm_num)
    · rw [h21.1, h21.2]
      -- Similar argument as above
      sorry
  have v3_eq : v 3 (x ^ k + y ^ k) = v 3 (x + y) + v 3 k := by apply padicValNat.lte_odd; exact ⟨Nat.Prime.prime_three, hk_odd, by simpa using h_lt, by simp [h_gcd]⟩
  -- Hence n = v3(x+y) + v3(k).
  have : n = v 3 (x + y) + v 3 k := by simpa [h_eq] using v3_eq
  -- Write x + y = 3^a with a ≥ 1. Since k odd, v3(k) ≥ 0. Then n ≥ 1.
  set a := v 3 (x + y) with ha_def
  have ha_pos : a ≥ 1 := by simp [ha_def] at this; linarith
  -- Also, k = 3^b * m, with 3 ∤ m. Write b := v3(k).
  set b := v 3 k with hb_def
  have bge : b ≥ 0 := by simp [hb_def]
  have hk_decomp := v_eq_pow_mul_of_prime (Nat.Prime.prime_three) hb_def (by decide)
  -- Hence k = 3 ^ b * m, with 3 ∤ m.

  -- Now compare sizes: x >= 1, y >= 1, so x + y ≥ 2, thus 3^a ≥ 2, so a ≥ 1.
  have x_add_y_pos : x + y ≥ 2 := by linarith [hxy_pos.1, hxy_pos.2]
  have a_le : 3 ^ a = x + y := by simp [ha_def, Pow.pemod, v_pow_mul_eq_pow] at this; sorry

  -- We have 3^n = x^k + y^k < (x + y)^k = (3^a)^k = 3^{a * k}.
  have pow_lt : 3 ^ n < 3 ^ (a * k) := by
    calc 3 ^ n = x ^ k + y ^ k := by rw [h_eq]
      _ < (x + y) ^ k := by apply add_pow_lt_pow; linarith; linarith
      _ = (3 ^ a) ^ k := by simp [ha_def]
      _ = 3 ^ (a * k) := by simp

  -- Since 3^n < 3^{a*k}, we get n < a * k.
  have n_lt : n < a * k := by apply pow_left_strict_mono (by decide) (by decide) pow_lt
  -- But n = a + b, so a + b < a * k, hence b < a * (k - 1).
  have b_lt : b < a * (k - 1) := by simpa [this] using add_lt_mul_iff hk_gt1 ha_pos n_lt

  -- Now b = v3(k). Since k > 1 and k odd, the only possibility that satisfies these inequalities is a = 1 and b = 1.
  have a1 : a = 1 := by sorry
  have b1 : b = 1 := by sorry

  -- Therefore n = a + b = 2.
  calc n = a + b := by simp [this]
    _ = 2 := by simp [a1, b1]

#align LTE_problems1 LTE_problems1
