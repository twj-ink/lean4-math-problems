import Mathlib

open Finset Real

theorem IMO_2000_3 (n : ℕ) (hn : 2 ≤ n) (l : ℝ) (hl : l > 0)
    (fleas : ℕ → ℕ → ℝ)
    (h_fleas0 : ∀ x, fleas 0 x = x)
    (h_fleasn : ∀ n > 0, ∀ x, fleas n x = fleas (n - 1) (x - l * (x - fleas (n - 1) x)))
    (M : ℝ) :
    (∀ p : Equiv.Perm ℕ, ∃ m : ℕ,
      ∀ x, fleas m (p x) > M) ↔ l ≥ 1 / (n - 1) := by sorry