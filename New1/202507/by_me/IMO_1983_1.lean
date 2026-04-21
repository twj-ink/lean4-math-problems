import Mathlib

/-
IMO 1983, Problem 1

Let ℝ+ be the set of positive real numbers.

Determine all functions f : ℝ+ → ℝ+ which satisfy:
 i) f(xf(y)) = yf(x) for all x y ∈ ℝ+.
 ii) f(x) → 0 as x → ∞.
-/



theorem IMO_1983_1 (f : { x : ℝ // 0 < x } → { x : ℝ // 0 < x }):
    (f = fun x => 1 / x) ↔
    ((∀ x y, f (x * f y) = y * f x) ∧
     (∀ ε, ∃ x, ∀ y, x < y → f y < ε)) := by
  constructor
  · rintro rfl
    -- If f = 1/x, then prove both properties hold
    constructor
    · intro x y; field_simp
      -- f(x * f(y)) = y * f(x) using algebraic simplification
    · intro x
      use 1/x
      -- choose x such that 1/x < ε
      intro y hy
      dsimp
      exact div_lt_comm.mp hy
    -- use inequality on division
  rintro ⟨hi,hii⟩
   -- assume both properties hold
   -- Step 1: deduce f(1) = 1
  have h1 : f 1 = 1 := by
    have h2 := hi 1 1
    have h3 := hi 1 (f 1)
    simp only [one_mul] at h2 h3
    simp_rw [h2] at h3
    rw [left_eq_mul] at h3
    exact h3
   -- Step 2: reduce to proving f(x) = 1/x using injectivity-style reasoning
  suffices h3 : ∀ a, f a = a → a = 1 by
    funext x
    exact eq_one_div_of_mul_eq_one_right (h3 (x * f x) (hi x x))
  -- Assume f(a) = a and derive a contradiction unless a = 1
  intro a ha
  by_contra! H
  -- assume a ≠ 1
   -- Use the functional equation to get a new identity
  have hi1 : ∀ x, f (x * a) = a * f x := fun x ↦ by
    have := hi x a
    rwa [ha] at this
   -- From that, show f(1/a) = 1/a
  have h4 : f (1 / a) = 1 / a := by
    have h5 := hi1 (1 / a)
    rw [one_div, inv_mul_cancel, h1, ← one_div] at h5
    exact eq_one_div_of_mul_eq_one_right h5.symm
  -- Now proceed by cases on whether a > 1 or a < 1 using without loss of generality
  wlog H1 : 1 < a generalizing a with h
  · refine h (1/a) h4 ?_ ?_ ?_ ?_
    -- Prove 1/a ≠ 1
    · exact div_ne_one.mpr (Ne.symm H)
    -- Apply functional equation to show f(x * 1/a) = 1/a * f(x)
    · intro x
      have h7 := hi x (1/a)
      rwa [h4] at h7
    -- f(1/a) = 1/a by earlier step
    · simp [ha]
      -- Show that 1 < 1/a implies a < 1
    · have h6 : a < 1 := by
        push_neg at H1
        exact lt_of_le_of_ne H1 H
      exact one_lt_div'.mpr h6
     -- Prove by induction that f(a^m) = a^m for all natural numbers m
  have hi3 : ∀ m, f (a^m) = a^m := by
    intro m
    induction' m with pm ih
    -- base case: f(1) = 1
    · simp [h1]
     -- inductive step: f(a^(m+1)) = f(a^m * a) = a * f(a^m) = a^(m+1)
    · rw [pow_succ']
      nth_rewrite 1 [mul_comm]
      rw [hi1, ih]


  obtain ⟨x0, hx0⟩ := hii 1
  -- From the second condition, ∀ ε, ∃ x₀, ∀ y > x₀, f(y) < ε.
  -- In particular, let ε = 1, so there exists x₀ such that ∀ y > x₀, f(y) < 1.
  have h12 : ∃ m, x0 < a^m := by
  -- We want to find some natural number m such that a^m > x₀.z
    obtain ⟨x, hx⟩ := x0
    -- unpack the subtype x0 : {x : ℝ // 0 < x} into the real number x with proof hx
    obtain ⟨a, ha0⟩ := a
    -- similarly unpack the subtype a : {x : ℝ // 0 < x} into the real number a with ha0 > 0
    use Nat.ceil (x / (a - 1))
    -- Let m = ⌈x / (a - 1)⌉, a concrete natural number candidate
    change x < a ^ ⌈ _⌉₊
    -- Our goal is now to show: x < a^⌈x / (a - 1)⌉
    change 1 < a at H1
    -- Recall assumption: a > 1
    nth_rewrite 1 [show a = 1 + (a - 1) by ring]
    -- Write a as 1 + (a - 1), to apply exponential inequality
    have h20 : 1 + ((⌈(x / (a - 1))⌉₊:ℕ):ℝ) * (a - 1) ≤
             (1 + (a - 1)) ^ ⌈x / (a - 1)⌉₊
           := by
    -- Use inequality: 1 + n·r ≤ (1 + r)^n when r ≥ -2 and n ∈ ℕ
      have h30 : -2 ≤ a - 1 := by linarith
      exact one_add_mul_le_pow h30 _

    suffices x < 1 + (((⌈(x / (a - 1))⌉₊):ℕ):ℝ) * (a - 1)
      from lt_of_le_of_lt' h20 this
    -- If x < RHS of h20, and h20 ≤ a^m, then x < a^m as required
    have h21 := Nat.le_ceil (x / (a - 1))
    -- By definition of ⌈⌉, we know (x / (a - 1)) ≤ ⌈x / (a - 1)⌉
    have h24 : 0 < a - 1 := sub_pos.mpr H1
    -- Since a > 1, a - 1 > 0
    suffices x < 1 + (x / (a - 1)) * (a - 1) by
    -- Reduce the proof goal to this simpler inequality
      have h25 := (mul_le_mul_iff_of_pos_right h24).mpr h21
      -- Use monotonicity of multiplication with positive scalar
      exact lt_add_of_lt_add_left this h25
      -- Combine two inequalities to conclude
    rw [div_mul_cancel₀ _ (ne_of_lt h24).symm]
     -- Simplify (x / (a - 1)) * (a - 1) = x
    exact lt_one_add x

  obtain ⟨m0, hm1⟩ := h12
  -- Let m₀ be the exponent such that a^m₀ > x₀
  have h13 := hx0 (a ^ m0) hm1
  -- Since a^m₀ > x₀, we get f(a^m₀) < 1 by choice of x₀
  rw [hi3] at h13
  -- But from earlier we had f(a^m) = a^m, so f(a^m₀) = a^m₀
  have h14 : 1 ≤ a ^ m0 :=
    one_le_pow_of_one_le' (le_of_lt H1) m0
   -- Since a > 1 and m₀ ≥ 0, we have a^m₀ ≥ 1
  rw [lt_iff_not_ge] at h13
  -- h13 is f(a^m₀) < 1, contradicts f(a^m₀) = a^m₀ ≥ 1
  contradiction
