import Mathlib

/-
IMO 2015, Problem 5

Determine all functions f : ℝ → ℝ that satisfy
  f(x + f(x + y)) + f(xy) = x + f(x + y) + yf(x)
for all x,y.
-/

theorem IMO_2015_5 (f : ℝ → ℝ) :
    ((f = fun x => x) ∨ (f = fun x => 2 - x)) ↔
    ∀ x y, f (x + f (x + y)) + f (x * y) = x + f (x + y) + y * f x := by
  -- Forward direction: verify both candidate solutions
  constructor
  · rintro (rfl | rfl) x y <;> ring
  -- Reverse direction: assume the functional equation holds
  intro hf

  -- Define the set S of fixed points of f
  let S : Set ℝ := {t | f t = t}

  -- First, show f(f 0) = 0 by plugging x=0,y=0
  have h1 : f (f 0) = 0 := by
    have := hf 0 0
    simp only [add_zero, zero_add, mul_zero, zero_mul, add_eq_right] at this
    exact this

  -- Next, show f 0 is either 0 or 2 by plugging y = f 0
  have h2 : f 0 = 2 ∨ f 0 = 0 := by
    have h3 := hf 0 (f 0)
    simp only [zero_add, h1, zero_mul] at h3
    -- rearrange to get f 0 * (f 0 - 2) = 0
    have h4 : f 0 * (f 0 - 2) = 0 := by linarith only [h3]
    obtain h5 | h5 := mul_eq_zero.mp h4
    -- cases: f 0 = 0 or f 0 = 2
    · right; exact h5
    · left; linarith only [h5]

  -- Show that for each x, x + f(x+1) is a fixed point
  have h3 : ∀ x, x + f (x + 1) ∈ S := fun x ↦ by
    have h4 := hf x 1
    simp only [mul_one, one_mul] at h4
    rw [add_right_cancel_iff] at h4
    exact h4

  -- Case: f 0 = 2, now prove f(x)=2-x
  obtain h4 | h4 := h2
  · right
    -- Among fixed points S, the only element is 1
    have h7 : ∀ t ∈ S, t = 1 := fun t ht ↦ by
      simp only [S, Set.mem_setOf_eq] at ht
      have h6 := hf 0 t
      simp only [zero_add, zero_mul, ht, h4] at h6
      linarith only [h6]
    -- deduce x + f(x+1) = 1 for all x
    have h8 : ∀ x, x + f (x + 1) = 1 := fun x ↦ by
      have h9 := h3 x
      exact h7 _ h9
    -- conclude f(x) = 2 - x
    ext x
    have h10 := h8 (x - 1)
    rw [sub_add_cancel] at h10
    linarith only [h10]

  -- Case: f 0 = 0, now prove f(x)=x
  left
  -- show f is odd: f(-x) = -f(x)
  have h5 : ∀ x, f (-x) = - f x := fun x ↦ by
    -- derive two equations from hf at (1,-1) and (-1,1)
    have h6 := hf 1 (-1)
    have h7 := hf (-1) 1
    simp only [add_neg_cancel, mul_neg, mul_one, neg_mul,
               one_mul, h4, add_zero] at h6
    simp only [neg_add_cancel, mul_one, one_mul, add_left_inj, h4, add_zero] at h7
    rw [h7] at h6
    replace h6 : f 1 = 1 := by linarith only [h6]
    -- next, show x + f x is a fixed point
    have h8 : ∀ x, x + f x ∈ S := fun x ↦ by
      have h9 := hf x 0
      simp only [add_zero, mul_zero, zero_mul, h4] at h9
      exact h9
    -- show x - 1 + f x is fixed
    have h9 : ∀ x, x - 1 + f x ∈ S := fun x ↦ by
      have h10 := hf (x - 1) 1
      simp only [sub_add_cancel, mul_one, one_mul, add_left_inj] at h10
      exact h10
    -- show x + 1 + f x is fixed
    have h10 : ∀ x, x + 1 + f x ∈ S := fun x ↦ by
      have h11 := hf 1 (f x + x - 1)
      have h12 := h8 x
      simp only [Set.mem_setOf_eq, S] at h12 ⊢
      rw [add_comm] at h12
      have h13 := h9 x
      simp only [Set.mem_setOf_eq, S] at h13
      rw [show x - 1 + f x = f x + x - 1 by ring] at h13
      simp only [add_sub_cancel, one_mul, h12, h13, h6, mul_one] at h11
      rw [show 1 + (f x + x) = x + 1 + f x by ring] at h11
      linarith only [h11]
    -- now compare hf at (x,-1) and (-x,x)
    have h11 := hf x (-1)
    have h12 := h10 (x + -1)
    simp only [neg_add_cancel_right, S, Set.mem_setOf_eq] at h12
    simp only [mul_neg, mul_one, neg_mul, one_mul, h12,
               add_left_cancel_iff] at h11
    exact h11

  -- Final step: prove f(x)=x by evaluating at y=-x
  ext x
  have h11 := hf x (-x)
  simp only [add_neg_cancel, h4, add_zero, mul_neg, neg_mul, h5] at h11
  have h12 := hf (-x) x
  simp only [neg_add_cancel, h4, add_zero, neg_mul, h5] at h12
  linarith
