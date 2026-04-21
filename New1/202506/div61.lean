import Mathlib
set_option maxRecDepth 500000
set_option maxHeartbeats 500000

/-
We show that for every nonnegative integer j,  61 ∣ 2^(888 + 3660·j) − (888 + 3660·j).
Equivalently, if we set N_j = 888 + 3660·j, then  2^N_j ≡ N_j  (mod 61).
-/
theorem pow888_3660j_sub_888_3660j_div61 (j : ℕ) :
  ((2 ^ (888 + 3660 * j) - (888 + 3660 * j))) % 61 = 0 := by
  -- Step 1: Rewrite 3660*j as 61*(60*j)
  have h3660 : 3660 * j = 61 * (60 * j) := by
    rw [← mul_assoc]
    norm_num  -- 3660 = 61*60

  -- Step 2: Rewrite 888 as 61*14 + 34
  have h888 : 888 = 61 * 14 + 34 := by
    norm_num
  have h888mod : 888 % 61 = 34 := by simp
  have h3660mod : 3660 % 61 = 0 := by simp
  rw [h3660, h888]
  have hsum : 61 * 14 + 34 + 61 * (60 * j) = 61 * (14 + 60 * j) + 34 := by
    ring
  rw [hsum]
  let k := 14 + 60 * j
  -- Step 3: Split 2^(61*k + 34) into 2^(61*k)*2^34.
  have hpow_add : 2 ^ (61 * k + 34) = 2 ^ (61 * k) * 2 ^ 34 := by
    simp [pow_add]

  -- Step 4: Rewrite `2 ^ (61*k) = (2 ^ 61)^k`.
  have hpow_mul : 2 ^ (61 * k) = (2 ^ 61) ^ k := by
    simp [pow_mul]
  have hpow_combo :
    2 ^ (61 * k + 34) - (61 * k + 34)
      = (2 ^ 61) ^ k * 2 ^ 34 - (61 * k + 34) := by
    simp [hpow_add, hpow_mul]

  -- Step 5: Split the difference into two pieces:
  have hsplit :
    ( (2 ^ 61) ^ k * 2 ^ 34 - (61 * k + 34) )
      = ( (2 ^ 61) ^ k * 2 ^ 34 - 2 ^ 34 ) +  2 ^ 34 - (61 * k + 34) := by
    norm_num
    simp

    sorry

  rw [hsplit] at hpow_combo
  -- Now we show each of the two big summands is divisible by 61.
  -- (a) Show 61 ∣ (2^61)^k * 2^34 - 2^34.
  have hpart1 :
    (2 ^ 61) ^ k * 2 ^ 34 - 2 ^ 34 = 2 ^ 34 * ((2 ^ 61) ^ k - 1) := by
    simp
    omega
  -- (b) Show 61 ∣ 2^34 - 34 by direct computation mod 61.
  have hpart2 : (2 ^ 34) % 61 = 45 := by
    simp
  have hdiv2 : (2 ^ 34 - 34) % 61 = 11 := by
    simp

  -- (c) Show 61 ∣ (2^61)^k - 1 using Fermat’s Little Theorem:
  have hmod2pow : 2 ^ 14 % 61 = 36 := by simp
  have hmod_cycle : 2 ^ (k % 60) % 61 = 2 ^ 14 % 61 := by
    have : k % 60 = 14 := by
      simp [k]
    simpa using congrArg (fun m => 2 ^ m % 61) this
  have hfer1 : (2 ^ 60) % 61 = 1 := by simp
  have hfer2 : (2 ^ 61) % 61 = 2 := by simp
  have kmod60: k % 60 = 14 := by omega
  have hpow61k_mod61 :
    ((2 ^ 61) ^ k - 1) % 61
      = ((2 ^ 61) ^ k) % 61 - 1 := by
    sorry
  have hpow61k_mod :
    ((2 ^ 61) ^ k) % 61 = (((2 ^ 61) % 61) ^ k) % 61 := by
    sorry

  have hpow61k_mod61' :
    ((2 ^ 61) ^ k) % 61
      = 36 := by
    rw [hpow61k_mod]
    rw [hfer2]

    sorry

  have h1 : ((2 ^ 61) ^ k - 1) % 61
    = (2 ^ (k % 60) % 61) - 1 % 61 := by
    omega
  have h2 : (2 ^ (k % 60) % 61) - 1 % 61 = 35 := by
    rw [hmod_cycle]
    rw [hmod2pow]
  have hdiv1 : ((2 ^ 61) ^ k - 1) % 61 = 35 := by
    -- `Nat.mod_eq_zero.mp : a % 61 = 0 ↔ 61 ∣ a`
    rw [h2] at h1
    exact h1
  have h3 : ((2 ^ 34) * ((2 ^ 61) ^ k - 1)) % 61 = (2 ^ 34 % 61 * (35 % 61)) % 61 := by

    sorry

  have h4 : (2 ^ 34 - 34) % 61 = 11 := by simp
  have h5 : 61 ∣ 61 * k := dvd_mul_right 61 k

  -- Decompose the expression
  have h_decomp :
    2 ^ (61 * k + 34) - (61 * k + 34) =
    2 ^ 34 * ((2 ^ 61) ^ k - 1) + (2 ^ 34 - 34) := by
    sorry

  -- Compute Part 1 mod 61
  have h_part1_mod : 2 ^ 34 * ((2 ^ 61) ^ k - 1) % 61 = 50 := by
    sorry
    -- rw [hpart2, hdiv1]  -- 2^34 ≡ 45, (2^61)^k - 1 ≡ 35
    -- norm_num
    -- -- Compute 45 * 35 mod 61
    -- have : 45 * 35 = 1575 := by norm_num
    -- have : 1575 % 61 = 50 := by
    --   rw [Nat.mod_eq_sub_mul_div]
    --   have : 61 * 25 = 1525 := by norm_num
    --   have : 1575 - 1525 = 50 := by norm_num
    --   simp [this]
    -- simp [this]
  -- Compute Part 2 mod 61
  have h_part2_mod : (2 ^ 34 - 34) % 61 = 11 := by exact hdiv2
  -- Combine results
  rw [h_decomp]
  have hfinal :
  sorry
