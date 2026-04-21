import Mathlib
lemma helper_le' (a b : ℝ) (h : ∃x:ℕ,∀ (n : ℕ) (hn:n≥x), ⌊(2^n : ℝ) * a⌋ =- (1+⌊(2^n : ℝ) * b⌋)) : a ≥ -b := by
  -- 反证法：假设 a < -b
  by_contra h_neg
  push_neg at h_neg
  obtain ⟨X, hX⟩ := h

  -- 定义 d = -(a + b) > 0
  set d := -(a + b) with hd_def
  have hd_pos : 0 < d := by
    rw [hd_def]
    linarith  -- 因为 a < -b，所以 a + b < 0，故 d > 0

  -- 选取足够大的 n 使得 2^n * d > 1
  have : ∃ n, 2^n * d > 1 := by
    have : ∃ k, 2^k > 1/d := pow_unbounded_of_one_lt (1/d) (by linarith)
    obtain ⟨k, hk⟩ := this
    use X + k
    rw [pow_add, mul_assoc]
    have d_pos : 0 < d := by linarith
    have powX_pos : 0 < (2:ℝ)^X := by exact_mod_cast Nat.two_pow_pos X
    have step1 :1< d * (2:ℝ)^k := by
      exact (div_lt_iff₀' hd_pos).mp hk
    have : d * (2:ℝ)^X * (2:ℝ)^k = d * (2:ℝ)^(X + k) := by rw [mul_assoc, ←pow_add]
    simp [this]
    -- d * 2^(X+k) > 1 follows from d * 2^k > 1 and 2^X ≥ 1
    have : 1≤ (2:ℝ)^X  := by refine one_le_pow₀ ?_;simp
    rw [← mul_assoc]
    have trans:2 ^ X * 2 ^ k * d=d*2^k*2^X:=by ring
    rw [trans]
    refine one_lt_mul_of_lt_of_le step1 this

  obtain ⟨n, hn, hnX⟩ : ∃ n, 2^n * d > 1 ∧ n ≥ X := by
    obtain ⟨m, hm⟩ := this
    use max m X
    constructor
    · apply lt_of_lt_of_le hm
      ring
      apply mul_le_mul_of_nonneg_left
      · refine (pow_le_pow_iff_right₀ ?_).mpr ?_
        simp
        simp
      · linarith
    · exact le_max_right m X

  -- 应用假设关系
  have hn_rel := hX n hnX

  -- 定义 A = 2^n * a, B = 2^n * b
  set A := (2^n : ℝ) * a
  set B := (2^n : ℝ) * b

  -- 由关系式得 ⌊A⌋ + ⌊B⌋ = -1
  have floor_sum : ⌊A⌋ + ⌊B⌋ = -1 := by
    rw [hn_rel, neg_add, add_comm]
    simp

  -- 下界：⌊A + B⌋ ≥ ⌊A⌋ + ⌊B⌋ = -1
  have floor_lower : ⌊A + B⌋ ≥ -1 := by
    rw [ge_iff_le]
    calc -1 = ⌊A⌋ + ⌊B⌋ := by rw [floor_sum]
        _ ≤ ⌊A + B⌋ := by exact Int.le_floor_add A B

  -- 上界：A + B = 2^n * (a + b) = -2^n * d < -1
  have AB_sum : A + B = - (2^n : ℝ) * d := by
    rw [hd_def]
    ring

  have AB_lt : A + B < -1 := by
    rw [AB_sum]
    simp
    exact hn

  -- 因此 ⌊A + B⌋ ≤ -2
  have floor_upper : ⌊A + B⌋ ≤ -2 := by
        -- 用 floor_lt_iff: floor z < k ↔ z < k
    have hlt : ⌊A + B⌋ < -1 := by
      rw [Int.floor_lt]
      norm_num
      exact AB_lt
    -- 整数若 < -1，则 ≤ -2
    exact Int.le_iff_lt_add_one.mpr hlt

  -- 矛盾：-2 ≥ ⌊A + B⌋ ≥ -1
  have : ⌊A + B⌋ ≤ -2 ∧ ⌊A + B⌋ ≥ -1 := ⟨floor_upper, floor_lower⟩
  linarith
