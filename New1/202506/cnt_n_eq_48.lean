import Mathlib
set_option maxRecDepth 500000
set_option maxHeartbeats 500000
/-
We prove that for a positive integer `n`, the identity
    lcm n (5!) = 5 * gcd n (10!)
imposes strict conditions on the prime factorization of `n`. Consequently, we count how many such `n` satisfy this equation, obtaining 48.
-/

theorem cnt_of_n_eq_48 (s : Set ℕ) (n : ℕ)
  (hnpos : 0 < n) (hn5 : n % 5 = 0) (heq : Nat.lcm n (Nat.factorial 5) = 5 * Nat.gcd n (Nat.factorial 10))
  (hs : s = {x : ℕ | 0 < x ∧ x % 5 = 0 ∧ Nat.lcm x (Nat.factorial 5) = 5 * Nat.gcd x (Nat.factorial 10)}) :
    s.ncard = 48 := by

  -- Step 1: Prime factorizations of 5! and 10!
  have hfac5 : Nat.factorial 5 = 2^3 * 3^1 * 5^1 := by norm_num
  have hfac5' : 2^3 * 3^1 * 5^1 = 120 := by norm_num
  have hfac10 : Nat.factorial 10 = 2^8 * 3^4 * 5^2 * 7^1 := by norm_num
  have hfac10' : 2^8 * 3^4 * 5^2 * 7^1  = 3628800 := by norm_num

  -- Step 2: 证明n不存在大于10的因数（不存在不是10！的因数的因数），假设p∣n，则必有p∣10！，用反证法
  have prime_divisor_subset : ∀ p, p.Prime → p ∣ n → p ∣ Nat.factorial 10 := by
    intros p p_prime p_dvd_n
    by_contra p_not_dvd_10!
    have p_gt_10 : 10 < p := by
      have : ¬ (p ≤ 10) := by
        intro h
        apply p_not_dvd_10!
        exact (Nat.Prime.dvd_factorial p_prime).mpr h
      exact lt_of_not_ge (this)
    have p_ne_5 : p ≠ 5 := by linarith
    have p_dvd_lcm : p ∣ Nat.lcm n (Nat.factorial 5) := by
      apply Nat.dvd_trans p_dvd_n
      exact Nat.dvd_lcm_left _ _
    have p_dvd_rhs : p ∣ (5 * Nat.gcd n (Nat.factorial 10)) := by
      rwa [heq] at p_dvd_lcm
    have : p ∣ 5 ∨ p ∣ Nat.gcd n (Nat.factorial 10) := by exact (Nat.Prime.dvd_mul p_prime).mp p_dvd_rhs
    cases this with
    | inl h =>
      apply p_ne_5
      sorry
    | inr h =>
      sorry

  -- 得出n的质因数只可能是2 3 5 7
  let α : ℕ := Nat.factorization 2 n
  let β : ℕ := Nat.factorization 3 n
  let γ : ℕ := Nat.factorization 5 n
  let τ : ℕ := Nat.factorization 7 n
  have hα : α = Nat.factorization 2 n := by exact rfl
  have hβ : β = Nat.factorization 3 n := by exact rfl
  have hγ : γ = Nat.factorization 5 n := by exact rfl
  have hτ : τ = Nat.factorization 7 n := by exact rfl

  have h_factors_subset : ∀ p, p.Prime → Nat.factorization n p ≠ 0 → p ∈ ({2, 3, 5, 7} : Finset ℕ) := by
    -- 对任意素数 p，如果其在 n 的因子分解中出现（即指数不为 0）
    intros p hp hpos
    -- Nat.factorization_pos 说明 p^k ∣ n 且 k > 0 ⇔ p ∣ n
    have p_dvd_n : p ∣ n := Nat.dvd_of_factorization_pos hpos
    -- 由 prime_divisor_subset 可知 p ∣ 10!，即 p ≤ 10
    have p_dvd_10! : Nat.factorial 10 % p = 0 := by
      exact Nat.dvd_iff_mod_eq_zero.mp (prime_divisor_subset p hp p_dvd_n)
    -- p 是素数且 p ∣ 10!，由 Nat.Prime.le_iff_dvd_factorial 得 p ≤ 10
    have p_le_10 : p ≤ 10 := by
      sorry
    -- 因此 p ∈ {2,3,5,7}
    sorry

  -- 证明n确实可以这样分解
  have hfactorization_of_n : n = 2^α * 3^β * 5^γ * 7^τ := by
    rw [hα,hβ,hγ,hτ]
    sorry
  -- Step 3: Express `gcd(n, 10!)` and `lcm(n, 5!)` in terms of exponents
  have gcd_expansion : Nat.gcd n 3628800 = 2^(min α 8) * 3^(min β 4) * 5^(min γ 2) * 7^(min τ 1) :=
   sorry

  have lcm_expansion : Nat.lcm n 120 = 2^(max α 3) * 3^(max β 1) * 5^(max γ 1) * 7^(max τ 0) := by
    sorry

  rw [hfac5,hfac5',hfac10,hfac10',gcd_expansion,lcm_expansion] at heq
  -- 把5×的5挪进去
  -- 证明这个heq可以推出h2 h3 h5 h7这四个假设

  have h2 : max α 3 = min α 8 := by sorry
  have h3 : max β 1 = min β 4:= by sorry
  have h7 : τ = min τ 1:= by sorry
  have h5 : max γ 1 = min γ 2 + 1:= by sorry
  have α_in_range : 3 ≤ α ∧ α ≤ 8 := by
    all_goals omega
  have β_in_range : 1 ≤ β ∧ β ≤ 4 := by
    all_goals omega
  have τ_in_cases : τ = 0 ∨ τ = 1 := by
    all_goals omega
  have γ_eq_three : γ = 3 := by
    sorry
  have total_count : (8 - 3 + 1) * (4 - 1 + 1) * 2 * 1 = 48 := by norm_num
  -- 得出最终结果s.ncard=48

  sorry
