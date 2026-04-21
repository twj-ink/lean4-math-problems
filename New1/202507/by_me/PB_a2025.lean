import Mathlib

/-
Knowing that the sequence $ {a_n} $satisfies:
$ a_1=1,a_{n 1}=/dfrac{1 a_n}{1-3a_n} (n ∈ ℕ) $,
find the value of $ a_{2025} $.
-/

theorem value_of_a_2025
    (a : ℕ → ℝ)
    (ha1 : a 1 = 1)
    (han : ∀ n, 0 < n → a (n + 1) = (1 + a n) / (1 - 3 * a n)) :
    a 2025 = 0 := by
  -- Step 1: calculate the first few value of a
  have h2 : a 2 = -1 := by
    rw [han 1 (by norm_num), ha1]
    norm_num
  have h3 : a 3 = 0 := by
    rw [han 2 (by norm_num), h2]
    norm_num
  have h4 : a 4 = 1 := by
    rw [han 3 (by norm_num), h3]
    norm_num

  -- Step 2: prove that all values of a_n lie in set {1, -1, 0}
  have h_val : ∀ n, 1 ≤ n → a n ∈ ({1, -1, 0} : Set ℝ) := by
    intro n hn
    induction' n with n ih
    · linarith  -- n = 0, which is impossible
    · cases' n with n
      ·  -- succ.zero
        rw [ha1]
        simp
      ·  -- succ.succ (n≥2)
        have hn1 : 1 ≤ n + 1 := by linarith
        have hprev:= ih hn1
        have hpos : 0 < n + 1 := by linarith
        rw [han (n + 1) hpos]
        simp at hprev
        -- Split the hprev
        cases' hprev with hprev1 hrest
        · rw [hprev1]
          norm_num
        cases' hrest with hprev2 hprev3
        · rw [hprev2]
          norm_num
        · rw [hprev3]
          norm_num

  -- Step 3: prove the denominator in the general term formula is non-zero
  have h_denom : ∀ n, 1 ≤ n → 1 - 3 * a n ≠ 0 := by
    intro n hn
    have := h_val n hn
    simp at this
    -- Iterate over the three values
    cases' this with h1 hrest
    · rw [h1]
      norm_num
    cases' hrest with h2 h3
    · rw [h2]
      norm_num
    · rw [h3]
      norm_num

  -- Step 4: proof periodicity: a(n3) = a(n)
  have h_period : ∀ n ≥ 1, a (n + 3) = a n := by
    intro n hn
    induction' n using Nat.strong_induction_on with n ih
    · cases' n with n
      · linarith  -- n = 0, which is impossible
      · cases' n with n
        ·  -- n=1
          simp
          rw [ha1,h4]-- a₄ = a₁
        ·  -- n≥1
          have H := ih (n + 1) (by linarith) (by linarith)
          have h5 : a (n + 2 + 3) = a (n + 5) := by ring
          rw [h5]
          have : a (n + 5) = (1 + a (n + 4)) / (1 - 3 * a (n + 4)) := by
            apply han (n + 4) (by linarith)
          rw [H] at this -- unfold a (n + 5) to a (n + 4) and use ih to transfer to a (n + 1)
          rw [han (n + 1) (by linarith)] -- unfold a (n + 2) to a (n + 1)
          exact this

  -- Step 5: prove that the multiple term of 3 is equal to a₃
  have h_3k : ∀ k ≥ 1, a (3 * k) = a 3 := by
    intro k hk
    induction' k with k ih
    · linarith  -- k = 0, which is impossible
    · cases' k with k
      ·  -- k=1
        simp
      ·  -- k≥1
        have : 3 * (k + 2) = 3 * (k + 1) + 3 := by ring
        rw [this, h_period (3 * (k + 1)) (by linarith)]
        apply ih
        linarith

  -- Step 6: calculate a₂₀₂₅
  have : 2025 = 3 * 675 := by norm_num
  rw [this, h_3k 675 (by norm_num), h3]
