import Mathlib

/-
Given an arithmetic sequence {a_n} and integer m ≥ 3 satisfying:
First term a₁ = 1, m-th term aₘ = 2, and Sum from k=1 to m-1 of 1/(aₖ·aₖ₊₁) = 3
Find the sum S = a₁ + a₂ + ... + aₘ.
-/

theorem arithmetic_series_sum
    (m : ℕ) (hm : m ≥ 3)
    (a : ℕ → ℝ)
    (ha1 : a 1 = 1)
    (ham : a m = 2)
    (hd : ∃ d, ∀ n ≥ 1, a (n + 1) = a n + d)  -- The definition of the arithmetic sequence
    (hsum : ∑ i ∈ Finset.Icc 1 (m - 1), 1 / (a i * a (i + 1)) = 3) :
    ∑ i ∈ Finset.Icc 1 m, a i = 21 / 2 := by

  -- Obtain tolerance d
  rcases hd with ⟨d, hd⟩

  -- Proof of the General Term Formula (n≥1)
  have han : ∀ n ≥ 1, a n = 1 + (n - 1) * d := by
    intro n hn
    induction n,hn using Nat.le_induction with
    | base => -- n = 1
      rw [ha1]
      simp
    | succ k hk ih => -- n > 1
      have hk1 : 1 ≤ k := by linarith
      rw [hd k hk1, ih]
      rw [add_assoc]
      simp -- Target: (↑k - 1) * d + d = ↑k * d
      ring

  -- Calculate the relationship between the number of a_1 and a_m terms
  have key_eq : 1 + (m - 1) * d = 2 := by
    rw [← ham, han m (by linarith)]

  -- Prove that d is not 0
  have hdpos: d ≠ 0:=by
    by_contra d0
    simp [d0] at key_eq

  -- Proof d is strictly greater than 0
  have hdpos':d > 0:=by
    by_contra dneg
    push_neg at dneg
    have dneg':d<0:=by exact lt_of_le_of_ne dneg hdpos
    have t1: 0<(m-1:ℝ):=by
      have m1:(2:ℕ)≤(m:ℕ):=by omega
      have m2:(1:ℝ)<(m:ℝ):=by simp;exact m1
      have m3:(0:ℝ)<(m-1:ℝ):=by exact sub_pos.mpr m2
      exact m3
    have t2: (m-1:ℝ)*d<0:=by exact mul_neg_of_pos_of_neg t1 dneg'
    linarith

  -- Prove that ∀ i ≥ 1: a i > 0
  have haipos : ∀ i, i ≥ 1 → a i > 0 := by
    intro i hi
    rw [han i hi]
    have t1: (i - 1 : ℝ) ≥ 0:=by norm_cast;omega
    have t2: (i - 1 : ℝ) * d ≥ 0:=by exact (mul_nonneg_iff_of_pos_right hdpos').mpr t1
    linarith

  have haine0 : ∀ i, i ≥ 1 → a i ≠ 0 := by exact fun i a_1 ↦ Ne.symm (ne_of_lt (haipos i a_1))

  -- Apply split-term elimination method
  have term_eq : ∀ i, 1 ≤ i → i < m → 1 / (a i * a (i + 1)) = (1 / d) * (1 / a i - 1 / a (i + 1)) := by
    intro i hi hi_m

    have step : a (i + 1) = a i + d := hd i hi

    -- Step-by-step calculation
    calc
      1 / (a i * a (i + 1))
        = 1 / (a i * (a i + d)) := by rw [step]
      _ = (1/d) * (d / (a i * (a i + d))) := by field_simp [hdpos]
      _ = (1/d) * ( (a i + d) - a i) / (a i * (a i + d)) := by ring
      _ = (1/d) * ( (a (i + 1) - a i) / (a i * a (i + 1))) := by rw [← step]; field_simp
      _ = (1/d) * (1/a i - 1/a (i + 1)) := by
        rw [sub_div]
        field_simp [haine0 i, haine0 (i + 1)]

  -- Calculate sums (i=1 to m-1)
  have sum_eq : ∑ i ∈ Finset.Ico 1 m, 1 / (a i * a (i + 1)) = (1 / d) * (1 / a 1 - 1 / a m) := by
    -- Convert to Telescoping Sum
    rw [Finset.sum_congr (by exact rfl) (fun i hi => term_eq i (Finset.mem_Ico.1 hi).1 (Finset.mem_Ico.1 hi).2)]

    -- Prove that ∑(1/a_i - 1/a_{i+1}) = 1/a_1 - 1/a_m
    have telescope : ∑ i ∈ Finset.Ico 1 m, (1 / a i - 1 / a (i + 1)) = 1 / a 1 - 1 / a m := by
      let f : ℕ → ℝ := fun j => 1 / a (j + 1) -- Reindex: i = j + 1
      have : ∑ i ∈ Finset.Ico 1 m, (1 / a i - 1 / a (i + 1)) = ∑ j ∈ Finset.range (m - 1), (f j - f (j + 1)) := by
        rw [Finset.sum_Ico_eq_sum_range]
        simp_rw [f]
        congr with j
        ring_nf
      rw [this]

      -- Lemma: classic telescope sum
      have telescope_lemma : ∀ n, ∑ j ∈ Finset.range n, (f j - f (j + 1)) = f 0 - f n := by -- f j - f (j + 1) > 0
        intro n
        induction' n with n ih
        · simp [Finset.sum_range_zero]
        · rw [Finset.sum_range_succ, ih]
          ring

      -- Apply the lemma and simplify
      rw [telescope_lemma (m - 1)]
      simp [f]
      have : m - 1 + 1 = m := by omega
      rw [this]

    -- Apply the telescope sum
    rw [← telescope]
    exact Eq.symm (Finset.mul_sum (Finset.Ico 1 m) (fun i ↦ 1 / a i - 1 / a (i + 1)) (1 / d))

  -- Transfer Finset.Ico to Finset.Icc
  have sum_eq' :  ∑ i ∈ Finset.Icc 1 (m - 1), 1 / (a i * a (i + 1)) = 1 / d * (1 / a 1 - 1 / a m) := by exact sum_eq

  -- Simplify hsum and get the equation about d
  rw [sum_eq', ha1, ham] at hsum
  field_simp at hsum
  norm_num at hsum
  apply_fun (· / 6) at hsum
  rw [← mul_assoc, mul_right_comm] at hsum
  norm_num at hsum

  -- Precisely calculate the value of d and m
  have d_val : d = 1/6 := by exact id (Eq.symm hsum)
  have m_val : m = 7 := by
    rw [d_val] at key_eq

    -- Both sides of the equation are subtracted by 1 at the same time
    apply_fun (· - 1) at key_eq

    -- Simplify
    field_simp at key_eq
    norm_num at key_eq

    -- Both sides of the equation are added by 1 at the same time
    apply_fun (· + 1) at key_eq

    -- Simplify
    field_simp at key_eq
    norm_num at key_eq
    norm_cast at key_eq

  -- Calculate the sum from a₁ to a₇
  rw [m_val]

  -- For convenience, first calculate the form of Finset.range
  have sum_formula : ∑ i ∈ Finset.range 7, a (i + 1) = 7 * (a 1 + a 7) / 2 := by
    simp_rw [fun i => han (i + 1) (Nat.succ_pos i), d_val]
    norm_num

  -- Finally to Finset.Icc
  have sum_formula'':∑ i ∈ Finset.Icc 1 7, a i = 7 * (a 1 + a 7) / 2 := by exact sum_formula
  rw [sum_formula'', ha1]

  -- Finish the proof
  have : a 7 = 2:=by rw [m_val] at ham; exact ham
  rw [this]
  norm_num
