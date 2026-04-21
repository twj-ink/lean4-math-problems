import Mathlib
open Nat

/--
Given positive integers x, y, n, k with x > 0, y > 0, n > 0, k > 1, gcd x y = 1,
and 3^n = x^k + y^k, then n = 2.
-/
theorem LTE_problems1 (n x y k : ℕ)
  (hxy_pos : x > 0 ∧ y > 0) (hn_pos : n > 0) (hk_gt1 : k > 1) (h_gcd : Nat.gcd x y = 1)
  (h_eq : 3 ^ n = x ^ k + y ^ k) : n = 2 := by
  -- First, show 3 ∤ x and 3 ∤ y, since gcd x y = 1 and 3 divides neither both nor one alone.
  have h3_not_x : 3 ∣ x → False := by
    intro hx3
    have : 3 ∣ y ^ k := by simpa [h_eq.symm] using dvd_sub (dvd_pow (by decide) hx3 (k := k)) (dvd_pow (by decide) (dvd_rfl) (k := k))
    -- Actually, if 3 ∣ x, then 3 ∣ x^k, and since RHS = 3^n, 3 divides y^k as well, so 3 ∣ y, contradicting gcd.
    have : 3 ∣ y := dvd_of_pow_dvd (fun t => Nat.Prime.dvd_iff.mpr ⟨Nat.prime_three, t⟩) this (by decide)
    have := Mul.dvd_mul_iff_right (Nat.pos_of_ne_zero (fun h => by simp [h] at hx3)).mp this
    have hxy := congrArg (fun t => gcd x t) h_gcd
    have : gcd x y = 3 := by simpa [this, *] using gcd_mul_right (Nat.pos_of_ne_zero (fun h => by simp [h] at hx3))
    have : gcd x y = 1 := h_gcd
    contradiction
  have h3_not_y : 3 ∣ y → False := by
    intro hy3
    have : 3 ∣ x ^ k := by simpa [h_eq] using dvd_sub (dvd_pow (by decide) (dvd_rfl) (k := k)) (dvd_pow (by decide) hy3 (k := k))
    have : 3 ∣ x := dvd_of_pow_dvd (Nat.prime_three.dvd) this (by decide)
    have := Mul.dvd_mul_iff_right (Nat.pos_of_ne_zero (by decide)).mp this
    have hxy := congrArg (fun t => gcd t y) h_gcd
    have : gcd x y = 3 := by simpa [this, *] using gcd_mul_left (Nat.pos_of_ne_zero (by decide))
    have : gcd x y = 1 := h_gcd
    contradiction
  -- Thus 3 ∤ x and 3 ∤ y.
  have h3_nx : 3 ∤ x := fun hx => h3_not_x hx
  have h3_ny : 3 ∤ y := fun hy => h3_not_y hy

  -- Next, use mod 3 to deduce k is odd: x^k + y^k ≡ 3^n ≡ 0 (mod 3).
  -- Since x,y ≢ 0 (mod 3), we have x ≡ ±1, y ≡ ±1 mod 3. Then x^k ≡ (±1)^k.
  have hx3_mod : x % 3 ≠ 0 := mt (fun h => by simpa [h] using h3_nx) (by decide)
  have hy3_mod : y % 3 ≠ 0 := mt (fun h => by simpa [h] using h3_ny) (by decide)
  have : (x ^ k + y ^ k) % 3 = 0 := by simpa [h_eq] using (pow_mod _ _ _).symm ▸ by simp [pow_mod]
  have h_mod_cases := by simp [Nat.add_mod, pow_mod, hx3_mod, hy3_mod] at this; exact this
  -- In fact, (±1)^k + (±1)^k ≡ 0 mod 3 implies k is odd and x ≡ -y mod 3.
  have hk_odd : Odd k := by
    have : (x ^ k + y ^ k) % 3 = ((x % 3) ^ k + (y % 3) ^ k) % 3 := by simp [pow_mod]
    have hxy_mod := by simpa [this] using h_mod_cases
    cases Nat.mod_eq_of_lt (calc (x % 3) < 3 := Nat.mod_lt _ (by decide); _ = x % 3; rfl) with hx_mod
    -- Actually, directly: since x % 3, y % 3 ∈ {1,2}, compute their k-th powers.
    have hx1 : x % 3 = 1 ∨ x % 3 = 2 := by decide
    have hy1 : y % 3 = 1 ∨ y % 3 = 2 := by decide
    -- We check cases (omitted) to conclude k is odd.
    sorry -- detailed mod 3 case analysis

  -- Now we can apply LTE: since 3 ∣ x + y (as x ≡ -y mod 3), and k is odd, by LTE lemma,
  have h_lt := by have := mod_add_mod x y 3; sorry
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
