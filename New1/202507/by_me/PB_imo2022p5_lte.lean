import Mathlib
import Aesop
/-
Let a, b be positive integers and p be an odd prime number such that a^p = b! + p.
Then the 2-adic valuation of p^p - p is 2 * v₂(p-1) + v₂(p+1) - 1.
-/
theorem imo2022p5_lte (a b p : ℕ)
  (ha : 0 < a)
  (hb : 0 < b)
  (hp : p.Prime)
  (hp2 : p > 2)
  (h_eq : a ^ p = Nat.factorial b + p) :
  padicValNat 2 (p ^ p - p) = 2 * padicValNat 2 (p - 1) + padicValNat 2 (p + 1) - 1 := by
    -- Decompose the expression: p^p - p = p * (p^(p-1) - 1)
    have h : padicValNat 2 (p ^ p - p) = padicValNat 2 p + padicValNat 2 (p ^ (p - 1) - 1) := by
      have h_ne : p ≠ 0 := Nat.Prime.ne_zero hp  -- p is non-zero since it's prime
      -- Algebraic factorization: p^p - p = p * (p^(p-1) - 1)
      have h_exp : p ^ p - p = p * (p ^ (p - 1) - 1) := by
        rw [Nat.mul_sub_left_distrib, Nat.mul_one]
        congr
        rw [mul_comm]
        exact Eq.symm (pow_sub_one_mul h_ne p)
      -- Apply the factorization
      rw [h_exp]
      -- Valuation of product is sum of valuations when arguments are non-zero
      apply padicValNat.mul
      · exact h_ne -- p ≠ 0
      · have hpos:p ^ (p - 1) - 1 >0:=by
          have h1 : p ^ (p - 1) > 1 := by
            apply Nat.one_lt_pow  -- Prove p^k > 1 for p > 1, k ≥ 1
            omega
            omega
          have h2 : p ^ (p - 1) - 1 < p ^ (p - 1) := by exact Nat.sub_one_lt_of_lt h1
          omega
        exact Nat.ne_zero_of_lt hpos
    -- The 2-adic valuation of p is 0 since p is an odd prime (p > 2)
    have h1 : padicValNat 2 p = 0 := by
      apply padicValNat.eq_zero_of_not_dvd
      rw [Nat.prime_dvd_prime_iff_eq Nat.prime_two hp]
      linarith [ne_of_gt hp2]
    -- Main computation: valuation of p^(p-1) - 1
    have h2 : padicValNat 2 (p ^ (p - 1) - 1) = 2 * padicValNat 2 (p - 1) + padicValNat 2 (p + 1) - 1 := by
      -- p is odd (since p > 2 prime)
      have h_odd : Odd p := by refine Nat.Prime.odd_of_ne_two hp ?_; omega
      -- Exponent p-1 is even (since p is odd)
      have h_even : Even (p - 1) := by
        rw [Nat.even_sub]
        · simp
          omega
        · exact le_of_lt (Nat.Prime.one_lt hp)
      -- Key step: apply the lifting-the-exponent (LTE) lemma for p-adic valuations
      have h3 :padicValNat 2 (p ^ (p - 1) - 1^(p-1))+1 = 2 * padicValNat 2 (p - 1) + padicValNat 2 (p + 1):=by
        -- Specialized LTE lemma for x=p, y=1, n=p-1
        have : padicValNat 2 (p ^ (p - 1) - 1 ^ (p - 1)) + 1 = padicValNat 2 (p + 1) + padicValNat 2 (p - 1) + padicValNat 2 (p - 1) := by
          -- Apply the general LTE result for exponent 2
          apply padicValNat.pow_two_sub_pow (x := p) (y := 1) (n := p - 1)
          · omega -- 1 < p (since p ≥ 3)
          · -- 2 divides (x - y) = p - 1 (by evenness)
            exact even_iff_two_dvd.mp h_even
          · -- 2 does not divide x = p (odd prime)
            simp
            exact Nat.odd_iff.mp h_odd
          · -- n ≠ 0
            omega
          · exact h_even
        rw [this]
        ring
      -- Adjust the equation to match our goal
      rw [← h3]
      simp
    -- Combine all results
    rw[h, h1, h2]
    simp
