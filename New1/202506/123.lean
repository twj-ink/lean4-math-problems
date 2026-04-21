import Mathlib
set_option maxHeartbeats 0
/-
Chinese Mathematical Olympiad 2022, Problem 1:
Given strictly positive real sequences {aₙ} and {bₙ} satisfying:
  aₙ₊₁ = aₙ - 1/(1 + ∑_{i=1}ⁿ 1/aᵢ)
  bₙ₊₁ = bₙ + 1/(1 + ∑_{i=1}ⁿ 1/bᵢ)
Prove:
  (1) If a₁₀₀b₁₀₀ = a₁₀₁b₁₀₁, then a₁ - b₁ = 199
  (2) If a₁₀₀ = b₉₉, then a₁₀₀ + b₁₀₀ > a₁₀₁ + b₁₀₁
-/
theorem cmo_2022_1
  (a b: ℕ → ℝ)
  (h: ∀ n, a n > 0 ∧ b n > 0)  -- Both sequences are strictly positive
  (ha: ∀ n, a (n + 1) = (a n) - 1 / (1 + ∑ i ∈ Finset.Icc 1 n, 1 / (a i)))  -- Recursive definition for a
  (hb: ∀ n, b (n + 1) = (b n) + 1 / (1 + ∑ i ∈ Finset.Icc 1 n, 1 / (b i))):  -- Recursive definition for b
  ((a 100) * (b 100) = (a 101) * (b 101) → (a 1) - (b 1) = 199) ∧  -- First claim: product equality implies difference of initials
  (a 100 = b 99 → (a 100) + (b 100) > (a 101) + (b 101)) :=  -- Second claim: equality implies sum decreases
by
  -- Helper lemma: Sum expansion for interval [1, n+1]
  have sum_on_finset_icc_one_succ {α n} { f : ℕ -> α } [ AddCommMonoid α ]:
    ∑ i ∈ Finset.Icc 1 n.succ, f i = (∑ i ∈ Finset.Icc 1 n, f i) + f (n.succ)  := by
    refine Finset.sum_Icc_succ_top ?_ f; simp only [le_add_iff_nonneg_left, zero_le]  -- Uses library lemma with boundary condition

  constructor  -- Split into two subproofs
  ·  -- PROOF OF FIRST CLAIM: a₁ - b₁ = 199 when products equal
    -- Show a(n+1) ≠ a(n) using recursive definition
    have h0 : ∀ n, a (n + 1) - a n ≠ 0 := by
      intro n
      refine sub_ne_zero_of_ne ?_
      refine Ne.symm (LT.lt.ne' ?_)
      rw [ha n]  -- Expand recursive definition
      simp only [one_div, sub_lt_self_iff, inv_pos]
      refine Right.add_pos_of_pos_of_nonneg ?_ ?_; simp only [zero_lt_one]  -- First term positive
      refine Finset.sum_nonneg ?_; intro i _  -- Sum is non-negative
      refine inv_nonneg_of_nonneg ?_
      refine le_of_lt ?_; exact h i |>.left  -- Each term 1/aᵢ > 0

    -- Express reciprocal difference as cumulative sum
    have h1 : ∀ n, 1 / (a n - a (n + 1)) = 1 + ∑ i ∈ Finset.Icc 1 n, 1 / a i := by
      simp [ha]  -- Directly from definition of a(n+1)

    -- Recursive relation for reciprocal differences (n ≥ 2)
    have h2 : ∀ n ≥ 2, 1 / (a n - a (n + 1)) = 1 / (a (n - 1) - a n) + 1 / a n := by
      intro n hn
      let r := h1 (n - 1)
      rw [show n - 1 + 1 = n by omega] at r  -- Index shift
      simp only [ha, one_div, sub_sub_cancel, div_inv_eq_mul, one_mul, r]  -- Simplify fractions
      simp only [add_assoc, add_right_inj]
      nth_rw 1 [show n = (n - 1).succ by simp only [Nat.succ_eq_add_one]; omega]  -- Rewrite index
      rw [sum_on_finset_icc_one_succ]  -- Apply sum lemma
      simp only [Nat.succ_eq_add_one, add_right_inj, inv_inj]  -- Match terms
      congr 1; omega

    -- Key identity: a(n-1)a(n+1) = a(n)² for n ≥ 2
    have h3 : ∀ n ≥ 2, (a (n - 1)) * (a (n + 1)) = (a n)^2 := by
      intro n hn
      specialize h2 n hn
      -- Lemma: 1/(x-y) + 1/y = x/(y(x-y))
      have t1 : (1 / (a (n - 1) - a n)) + (1 / a n) = a (n - 1) / ((a (n - 1) - a n) * a n) := by
        refine Eq.symm (div_eq_of_eq_mul ?_ ?_)
        simp
        constructor
        ·  -- Denominator ≠ 0
          specialize h0 (n - 1)
          rw [show n - 1 + 1 = n by omega] at h0
          rw [show a (n - 1) - a n = (-1)*(a n - a (n - 1)) by simp]
          push_neg
          refine (mul_ne_zero_iff_right h0).mpr (by linarith)
        ·  -- a(n) ≠ 0
          by_contra w; specialize h n; simp [w] at h
        rw [add_mul, ← mul_assoc, mul_comm (a (n - 1) - a n) (a n), ← mul_assoc]
        simp only [one_div]
        rw [inv_mul_cancel₀, inv_mul_cancel₀]
        ring
        haveI := h n |>.left; clear * - this; exact Ne.symm (ne_of_lt this)
        haveI := h0 (n - 1); clear * - this hn
        by_contra nh; rw [show 0 = (-0:ℝ) by ring, ← nh, show n - 1 + 1 = n by omega] at this
        ring_nf at this
        simp only [ne_eq, not_true_eq_false] at this
      rw [t1] at h2
      -- Cross-multiply fractions: 1 * [denom] = a(n-1) * [other denom]
      have t2 : 1 * ((a (n - 1) - a n) * a n) = a (n - 1) * (a n - a (n + 1)) := by
        refine Eq.symm (mul_eq_mul_of_div_eq_div (a (n - 1)) 1 ?_ ?_ (id (Eq.symm h2)))
        simp
        constructor
        ·  -- Denominator ≠ 0
          specialize h0 (n - 1)
          rw [show n - 1 + 1 = n by omega] at h0
          rw [show a (n - 1) - a n = (-1)*(a n - a (n - 1)) by simp]
          push_neg
          refine (mul_ne_zero_iff_right h0).mpr (by linarith)
        ·  -- a(n+1) ≠ 0
          by_contra w; specialize h n; simp [w] at h
        specialize h0 n  -- a(n+1) - a(n) ≠ 0
        rw [show a n - a (n + 1) = (-1)*(a (n + 1) - a n) by simp]
        refine (mul_ne_zero_iff_right h0).mpr (by linarith)
      ring_nf at t2; simp at t2
      rw [t2]; ring_nf  -- Rearrange to desired identity

    -- Prove ratio a(n+1)/a(n) is constant = a₁/(1 + a₁)
    have h4 : ∀ n ≥ 1, (a (n + 1)) / (a n) = a 1 / (1 + a 1) := by
      intro n hn
      induction n with
      | zero => simp at hn  -- n=1 case
      | succ k hk =>
        by_cases H : k = 0
        ·  -- Base case k=0 (n=1)
          simp [H]
          specialize ha 1; simp at ha
          simp [ha]; field_simp
          -- Simplify 1/(1 + 1/a₁)
          have t1 : 1 / (1 + 1 / a 1) = a 1 / (1 + a 1) := by
            refine (div_eq_div_iff_comm 1 (1 + 1 / a 1) (a 1)).mpr ?_
            field_simp
            refine Eq.symm (div_eq_of_eq_mul ?_ ?_)
            specialize h 1; linarith
            ring_nf; simp [add_comm]
            refine Eq.symm (CommGroupWithZero.mul_inv_cancel (a 1) ?_)
            specialize h 1; linarith
          rw [t1]
          -- Simplify a₁ - a₁/(1+a₁)
          have t2 : a 1 - a 1 / (1 + a 1) = (a 1)^2 / (1 + a 1) := by
            have r1 : 1 + a 1 ≠ 0 := by specialize h 1; linarith
            field_simp; ring_nf
          rw [t2]
          have r1 : 1 + a 1 ≠ 0 := by specialize h 1; linarith
          have r2 : a 1 ≠ 0 := by specialize h 1; linarith
          field_simp; ring_nf  -- Verify ratio equality
        ·  -- Induction step
          have H : k ≥ 1 := by omega
          specialize hk H
          specialize h3 (k + 1) (by omega)
          simp [pow_two] at h3
          -- Use identity a(k+1)² = a(k)a(k+2)
          have t1 : a (k + 1 + 1) / a (k + 1) = a (k + 1) / a k := by
            refine (div_eq_div_iff ?_ ?_).mpr ?_
            specialize h (k + 1); linarith  -- a(k+1) ≠ 0
            specialize h k; linarith        -- a(k) ≠ 0
            simp [← h3]; ring_nf  -- Apply identity
          rw [t1, hk]  -- Apply induction hypothesis

    -- ANALOGOUS RESULTS FOR SEQUENCE b
    have h1' : ∀ n, 1 / (b (n + 1) - b n) = 1 + ∑ i ∈ Finset.Icc 1 n, 1 / b i := by
      simp [hb]  -- Direct from definition

    have h2' : ∀ n ≥ 2, 1 / (b (n + 1) - b n) = 1 / (b n - b (n - 1)) + 1 / b n := by
      intro n hn
      let r := h1' (n - 1)
      rw [show n - 1 + 1 = n by omega] at r
      simp [hb, r]
      refine Eq.symm (Mathlib.Tactic.Ring.add_pf_add_lt 1 ?_)  -- Ring theory simplification
      rw [show n = (n - 1).succ by refine Eq.symm (Nat.sub_one_add_one_eq_of_pos (by linarith))]
      simp [sum_on_finset_icc_one_succ]  -- Apply sum lemma

    -- Closed form for b ratio: bₙ/(bₙ₊₁ - bₙ) = 1 + 2(n-1) + b₁
    have h3' : ∀ n ≥ 2, b n / (b (n + 1) - b n) = 1 + 2 * (n - 1) + b 1 := by
      clear ha h0 h1 h2 h3 h4 h1'  -- Clean context
      -- Lemma: Expression increases by 2 each step
      have h3_1 : ∀ n ≥ 2, b n / (b (n + 1) - b n) = b (n - 1) / (b n - b (n - 1)) + 2 := by
        intro n hn
        haveI := h2' n hn
        replace this := congrArg (· * b n) this  -- Multiply both sides by bₙ
        dsimp only at this
        rw [add_mul, one_div (b n), inv_mul_cancel₀] at this
        on_goal 2 => exact Ne.symm (ne_of_lt <| h n |>.2)  -- bₙ ≠ 0
        rw [show 1 / (b (n + 1) - b n) * b n = b n / (b (n + 1) - b n) by field_simp] at this
        rw [this]
        rw [show 1 / (b n - b (n - 1)) * b n = b n / (b n - b (n - 1)) by field_simp]
        clear this
        rw [show b (n - 1) / (b n - b (n - 1)) + 2 = b (n - 1) / (b n - b (n - 1)) + 1 + 1 by ring]; simp only [add_left_inj]        -- Algebraic manipulation: bₙ = bₙ₋₁ + (bₙ - bₙ₋₁)
        nth_rw 1 [show b n = b (n - 1) + (b n - b (n - 1)) by ring]
        rw [add_div]; simp only [add_right_inj]
        match n with
        | 0 => contradiction
        | n' + 1 =>
          simp only [add_tsub_cancel_right]
          refine (div_eq_one_iff_eq ?_).mpr rfl  -- Simplify fraction to 1
          refine sub_ne_zero_of_ne ?_
          refine ne_of_gt ?_
          rw [hb n']; simp only [one_div, lt_add_iff_pos_right, inv_pos]
          refine Right.add_pos_of_pos_of_nonneg ?_ ?_; simp only [zero_lt_one]  -- Constant term
          refine Finset.sum_nonneg ?_; intro i _  -- Sum term non-negative
          refine inv_nonneg_of_nonneg ?_
          refine le_of_lt ?_; exact h i |>.right  -- Each 1/bᵢ > 0
      -- Prove by induction from n=2 upwards
      intro n hn
      induction n, hn using Nat.le_induction with
      | base =>  -- n=2 case
        rw [h3_1 2 (by decide)]; simp only [Nat.add_one_sub_one, Nat.cast_ofNat]
        ring_nf
        rw [show b 2 = b (1 + 1) by rfl, hb 1]  -- Expand b(2)
        simp only [Finset.Icc_self, one_div, Finset.sum_singleton, neg_add_cancel_left, inv_inv]
        rw [mul_one_add, mul_inv_cancel₀]  -- Simplify fractions
        on_goal 2 => exact Ne.symm (ne_of_lt <| h 1 |>.2)  -- b₁ ≠ 0
        ring
      | succ n' hn ih =>  -- Induction step
        rw [h3_1]
        simp only [add_tsub_cancel_right, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
        rw [ih]  -- Apply induction hypothesis
        ring
        exact Nat.le_add_right_of_le hn

    -- SPECIALIZE TO n=100 FOR BOTH SEQUENCES
    specialize h3' 100 (by linarith)  -- n=100 ≥ 2
    simp at h3'
    specialize h4 100 (by linarith)  -- n=100 ≥ 1
    simp at h4
    intro p  -- Assume a₁₀₀ * b₁₀₀ = a₁₀₁ * b₁₀₁

    -- TRANSFORM b RATIO EXPRESSION
    rw [show 1 + 2 * (100 - 1) + b 1 = (1 + 2 * (100 - 1) + b 1) / 1 by simp] at h3'
    simp only [div_eq_div_iff_comm] at h3'
    have t : b 100 ≠ 0 := by specialize h 100; linarith
    -- Rewrite as b₁₀₁/b₁₀₀ - 1
    rw [show (b 101 - b 100) / b 100 = b 101 / b 100 - 1 by field_simp] at h3'
    have : b 101 / b 100 = 1 + 1 / (1 + 2 * (100 - 1) + b 1) := by linarith

    -- CONNECT TO a RATIOS USING PRODUCT EQUALITY
    have t1 : b 101 / b 100 = a 100 / a 101 := by
      refine (div_eq_div_iff t ?_).mpr ?_
      specialize h 101; linarith  -- a₁₀₁ ≠ 0
      rw [p]  -- Use product equality assumption
      ring_nf  -- a₁₀₀b₁₀₀ = a₁₀₁b₁₀₁ implies b₁₀₁/b₁₀₀ = a₁₀₀/a₁₀₁

    -- VERIFY NON-ZERO CONDITIONS
    have t2 : 198 + b 1 ≠ 0 ∧ a 1 ≠ 0 := by
      specialize h 1
      constructor <;> linarith  -- Both denominators non-zero

    -- SUBSTITUTE AND SOLVE FOR a₁ - b₁
    rw[show a 100 / a 101 = 1 / (a 101 / a 100) by exact Eq.symm (one_div_div (a 101) (a 100)),this,h4,show 1 + (2:ℝ) * (100 - 1) = 199 by norm_num,
      show 1 / (a 1 / (1 + a 1)) = (a 1 + 1) / a 1 by refine (div_eq_div_iff_comm (a 1 / (1 + a 1)) 1 (a 1)).mp (by simp[add_comm]),
      show (a 1 + 1) / a 1 = 1 + 1 / a 1 by refine same_add_div (by tauto)] at t1
    simp at t1
    simp [← t1]  -- Derive a₁ - b₁ = 199: 1 + 1/a₁ = 1 + 1/(199 + b₁) ⇒ a₁ = 199 + b₁

  ·  -- PROOF OF SECOND CLAIM: Sum decreases when a₁₀₀ = b₉₉
    intro heq  -- Assume a₁₀₀ = b₉₉
    suffices h1 : (a 100 + b 100) - (a 101 + b 101) > 0 by linarith

    -- EXPRESS DIFFERENCE USING RECURSIVE DEFINITIONS
    have h2 : a 100 + b 100 - (a 101 + b 101)
            = 1/(1 + ∑ i ∈ Finset.Icc 1 100, 1/a i) - 1/(1 + ∑ i ∈ Finset.Icc 1 100, 1/b i) := by
      rw [ha 100, hb 100]; ring_nf  -- Direct substitution

    -- DEFINE CUMULATIVE SUMS
    set A := ∑ i ∈ Finset.Icc 1 100, 1 / a i
    set B := ∑ i ∈ Finset.Icc 1 100, 1 / b i

    -- PROVE CUMULATIVE SUMS POSITIVE
    have hA₀ : 0 < A := by
      simp only [one_div, A]
      refine Finset.sum_pos ?_ ?_
      intro i _; haveI := h i |>.left; positivity  -- Each 1/aᵢ > 0
      use 1; simp only [Finset.mem_Icc, le_refl, Nat.one_le_ofNat, and_self]  -- Non-empty sum
    have hB₀ : 0 < B := by
      simp only [one_div, B]
      refine Finset.sum_pos ?_ ?_
      intro i _; haveI := h i |>.right; positivity
      use 1; simp only [Finset.mem_Icc, le_refl, Nat.one_le_ofNat, and_self]

    -- KEY STEP: SHOW A < B
    have h3 : A < B := by
      simp only [one_div, A, B]

      -- Prove a is strictly decreasing (anti-monotonic)
      have ha' : StrictAnti a := by
        refine strictAnti_nat_of_succ_lt ?_
        intro n; rw [ha n]
        simp only [one_div, sub_lt_self_iff, inv_pos]
        refine Right.add_pos_of_pos_of_nonneg ?_ ?_; simp only [zero_lt_one]  -- Constant term
        refine Finset.sum_nonneg ?_; intro i _  -- Sum term non-negative
        refine inv_nonneg_of_nonneg ?_
        refine le_of_lt ?_; exact h i |>.left

      -- Prove b is strictly increasing (monotonic)
      have hb' : StrictMono b := by
        refine strictMono_nat_of_lt_succ ?_
        intro n; rw [hb n]
        simp only [one_div, lt_add_iff_pos_right, inv_pos]
        refine Right.add_pos_of_pos_of_nonneg ?_ ?_; simp only [zero_lt_one]  -- Constant term
        refine Finset.sum_nonneg ?_; intro i _  -- Sum term non-negative
        refine inv_nonneg_of_nonneg ?_
        refine le_of_lt ?_; exact h i |>.right

      -- Expand sums to 100 = 99 + 1 and 99 = 98 + 1
      simp only [@sum_on_finset_icc_one_succ ℝ 99,  -- ∑_{i=1}^{100} = ∑_{i=1}^{99} + 1/a₁₀₀ + 1/b₁₀₀
                @sum_on_finset_icc_one_succ ℝ 98]  -- ∑_{i=1}^{99} = ∑_{i=1}^{98} + 1/a₉₉ + 1/b₉₉
      simp only [Nat.succ_eq_add_one, Nat.reduceAdd, gt_iff_lt, add_assoc]

      -- Show ∀i≤99, bᵢ < aᵢ using monotonicity and a₁₀₀ = b₉₉
      have h3_0 : ∀ i ∈ Finset.Icc 1 99, b i < a i := by
        clear * - heq ha' hb'
        have h1 : ∀ i ∈ Finset.Icc 1 99, a i > a 100 := by  -- a decreasing ⇒ aᵢ > a₁₀₀ for i<100
          intro i hi
          refine (StrictAnti.lt_iff_lt ha').mpr ?_
          simp only [Finset.mem_Icc] at hi
          linarith  -- i ≤ 99 < 100
        have h2 : ∀ i ∈ Finset.Icc 1 99, b 99 ≥ b i := by  -- b increasing ⇒ bᵢ ≤ b₉₉ for i≤99
          intro i hi
          simp only [Finset.mem_Icc] at hi
          exact hb'.monotone (show i ≤ 99 from hi.2)
        intro i hi
        replace h1 := h1 i hi
        replace h2 := h2 i hi
        rw [heq] at h1  -- a₁₀₀ = b₉₉
        linarith  -- bᵢ ≤ b₉₉ = a₁₀₀ < aᵢ

      -- Compare last two terms: 1/a₉₉ + 1/a₁₀₀ < 1/b₉₉ + 1/b₁₀₀
      have h3_1 : (a 99)⁻¹ + (a 100)⁻¹ < (b 99)⁻¹ + (b 100)⁻¹ := by
        simp only [heq, add_comm (a 99)⁻¹, add_lt_add_iff_left]  -- Use a₁₀₀ = b₉₉
        refine (inv_lt_inv₀ (h 99).1 (h 100).2).mpr ?_  -- Equivalent to b₁₀₀ < a₉₉?
        -- Expand a₉₉ and b₉₉ using recursions
        rw [show a 99 = a 100 + 1 / (1 + ∑ i ∈ Finset.Icc 1 99, 1 / a i) by rw [ha 99]; ring]
        rw [heq, hb 99]; simp only [one_div, add_lt_add_iff_left]  -- Set a₁₀₀ = b₉₉
        -- Compare denominators: ∑1/aᵢ < ∑1/bᵢ for i=1 to 99
        refine (inv_lt_inv₀ ?_ ?_).mpr ?_  -- Equivalent to denominator of b < denominator of a
        · refine Right.add_pos_of_pos_of_nonneg ?_ ?_; simp only [zero_lt_one]
          refine Finset.sum_nonneg ?_; intro i _
          refine inv_nonneg_of_nonneg ?_
          refine le_of_lt ?_; exact h i |>.right
        · refine Right.add_pos_of_pos_of_nonneg ?_ ?_; simp only [zero_lt_one]
          refine Finset.sum_nonneg ?_; intro i _
          refine inv_nonneg_of_nonneg ?_
          refine le_of_lt ?_; exact h i |>.left
        simp only [add_lt_add_iff_left]
        -- Compare sums term-by-term
        refine Finset.sum_lt_sum ?_ ?_
        intro i hi
        refine (inv_le_inv₀ (h i).1 (h i).2).mpr ?_  -- Equivalent to bᵢ ≤ aᵢ
        haveI := h3_0 i hi; exact le_of_lt this  -- From earlier result
        -- Strict inequality at i=1
        use 1; simp only [Finset.mem_Icc, le_refl, Nat.one_le_ofNat, and_self, true_and]
        refine (inv_lt_inv₀ (h 1).1 (h 1).2).mpr ?_
        exact h3_0 1 (by simp)  -- b₁ < a₁

      -- Compare sum of first 98 terms: ∑_{i=1}^{98} 1/aᵢ < ∑_{i=1}^{98} 1/bᵢ
      have h3_2 : ∑ x ∈ Finset.Icc 1 98, (a x)⁻¹ < ∑ x ∈ Finset.Icc 1 98, (b x)⁻¹ := by
        refine Finset.sum_lt_sum ?_ ?_
        intro i hi
        refine (inv_le_inv₀ (h i).1 (h i).2).mpr ?_  -- Equivalent to bᵢ ≤ aᵢ
        haveI := h3_0 i (by simp only [Finset.mem_Icc] at *; constructor <;> linarith [hi.2])
        exact le_of_lt this
        -- Strict inequality at i=1
        use 1; simp only [Finset.mem_Icc, le_refl, Nat.one_le_ofNat, and_self, true_and]
        refine (inv_lt_inv₀ (h 1).1 (h 1).2).mpr ?_
        exact h3_0 1 (by simp)

      -- Combine comparisons: total sum difference
      linear_combination h3_1 + h3_2  -- A = [sum98 a] + 1/a₉₉ + 1/a₁₀₀ < [sum98 b] + 1/b₉₉ + 1/b₁₀₀ = B

    -- FINAL INEQUALITY CHAIN
    rw [h2]
    simp only [one_div, gt_iff_lt, sub_pos]  -- Goal: first fraction > second fraction
    -- Equivalent to: 1 + B < 1 + A (since denominators positive)
    refine (inv_lt_inv₀ ?_ ?_).mpr ?_; repeat positivity
    simp only [add_lt_add_iff_left, h3]  -- Use A < B to finish
