import Mathlib

/-
IMO 1986, Problem 1

Let d be any positive integer not equal to 2, 5 or 13.
Show that one can find distinct a, b in the set {2, 5, 13, d} such that ab - 1
is not a perfect square.
-/
theorem IMO_1986_1 (d : ℤ) (_hdpos : 1 ≤ d) (h2 : d ≠ 2) (h5 : d ≠ 5) (h13 : d ≠ 13) :
    ∃ a b : ({2, 5, 13, d} : Finset ℤ),
      (a ≠ b) ∧ ¬ ∃ z, z^2 = (a * (b : ℤ) - 1) := by
  -- We prove by contradiction that not all three products 2d-1, 5d-1, 13d-1 can be squares.
  have helper_lemma (d : ℤ):
      ¬ ((IsSquare (2 * d - 1)) ∧ (IsSquare (5 * d - 1)) ∧ (IsSquare (d * 13 - 1))) := by
    -- Assume all three are squares: 2d-1 = p^2, 5d-1 = q^2, 13d-1 = r^2
    rintro ⟨⟨p, hp⟩, ⟨q, hq⟩, ⟨r, hr⟩⟩
    -- Rewrite these as p^2 = 2d - 1 etc.
    rw [← pow_two] at hp hq hr

    -- From p^2 = 2d-1 we deduce p is odd, since the RHS is odd.
    have hpodd : Odd p := (Int.odd_pow' two_ne_zero).mp (by use d - 1; rw [← hp]; ring)

    -- Express p = 2k+1 for some k
    cases' hpodd with k hk
    have hp := hp.symm
    -- Now substitute back to solve for d in terms of k
    have hdp : d  = 2*(k + k^2) + 1 := by
      rw [hk, ←(add_left_inj 1), sub_add_cancel _] at hp
      ring_nf at hp
      have h422 : (4 : ℤ) = 2 * 2 := by norm_num
      simp only [h422,  ← mul_assoc] at hp
      nth_rw 1 [← one_mul 2] at hp
      rw [← add_mul, ← add_mul, mul_left_inj' two_ne_zero] at hp
      rw [← hp]
      ring

    -- Hence d is odd
    have hdodd : Odd d := by use k + k ^ 2

    -- Also show d - 1 is even
    have hd_sub_one : Even (d - 1) := by use (k + k ^ 2); rw [hdp]; ring

    -- Next from 5d-1 = q^2, deduce q is even
    have hqeven : Even q := by
      refine (Int.even_pow' two_ne_zero).mp ?_
      have heq : 5 * d - 1 = 5 * (d - 1) + 4 := by ring_nf
      rw [← hq, heq]
      exact Even.add (Even.mul_left hd_sub_one 5) (by use 2; rfl)

    -- Similarly from 13d-1 = r^2, deduce r is even
    have hreven : Even (r : ℤ) := by
      refine (Int.even_pow' two_ne_zero).mp ?_
      have heq : d * 13 - 1 = 13*(d - 1) + 12 := by
        rw [mul_comm]
        ring_nf
      rw [← hr, heq]
      exact Even.add (Even.mul_left hd_sub_one 13) (by use 6; rfl)

    -- Write q = 2n, r = 2m
    cases' hqeven with n hqeven'
    cases' hreven with m hreven'

    -- Compare r^2 - q^2 = 13d-1 - (5d-1) = 8d
    have h8d : d * 8 = 4*m^2 - 4*n^2 := by
      calc d * 8 = (d * 13 - 1) - (5 * d - 1) := by ring
            _ = r^2 - q^2 := by rw [hr, hq]
            _ = (m + m)^2 - (n + n)^2 := by rw [hqeven', hreven']
            _ = 4*m^2 - 4*n^2 := by ring

    -- Simplify to get 4*(2d) = 4*(m^2 - n^2)
    have h4d : 4 * (2 * d) = 4 * (m^2 - n^2) := by ring_nf; rw [h8d]; ring_nf

    -- Cancel the factor 4: 2d = (m+n)*(m-n)
    have hnm' : 2*d = (m + n)*(m - n) := by
      rw [← pow_two_sub_pow_two]
      refine (mul_right_inj' ?_).mp h4d
      decide

    -- Conclude (m+n)*(m-n) is even
    have h2d : Even ((m + n) * (m - n)) := by use d; rw [← two_mul, hnm']

    -- Deduce parity relations between m and n
    have hnm_parity : (Even m ↔ Even n) := by
      cases' Int.even_mul.mp h2d with hmneven hmneven
      · exact Int.even_add.mp hmneven
      · exact Int.even_sub.mp hmneven

    -- Hence both m+n and m-n are even
    have hnm_sub : Even (m - n) := Int.even_sub.mpr hnm_parity
    have hnm_add : Even (m + n) := Int.even_add.mpr hnm_parity

    -- Finally show d is even, contradicting Odd d
    have hdeven : Even d := by
      cases' hnm_sub with v hnm_sub
      cases' hnm_add with w hnm_add
      simp only [hnm_sub, hnm_add, ← two_mul] at hnm'
      rw [mul_assoc,  mul_right_inj' two_ne_zero, ← mul_assoc, mul_comm w, mul_assoc, two_mul] at hnm'
      exact ⟨w * v, hnm'⟩

    -- Contradiction: d cannot be both odd and even
    exact Int.not_odd_iff_even.mpr hdeven hdodd

  -- Now assume for contradiction that every pair in {2,5,13,d} makes ab-1 a square.
  by_contra h
  -- Unfold the finset membership and existence in one big simp
  simp only [ne_eq, Subtype.exists, Finset.mem_singleton, Finset.mem_insert,
    exists_and_right, Subtype.mk.injEq, exists_prop, exists_eq_or_imp, exists_eq_left,
    not_or, not_exists, not_and, not_forall, not_not, and_imp, forall_eq_or_imp,
    IsEmpty.forall_iff, forall_eq, true_and, not_true, and_true] at h

  -- From h we extract p,q,r witnessing each of the three products is a square
  have := h.1.2.2 h2.symm
  cases' this with p hp
  have := h.2.1.2.2 h5.symm
  cases' this with q hq
  have := h.2.2.2.2.2 h13
  cases' this with r hr

  -- Bundle the three `IsSquare` facts
  have : (IsSquare (2 * d - 1)) ∧ (IsSquare (5 * d - 1)) ∧ (IsSquare (d * 13 - 1)) := by
    refine ⟨?_, ?_, ?_⟩
    · use p; rw [← pow_two]; exact hp.symm
    · use q; rw [← pow_two]; exact hq.symm
    · use r; rw [← pow_two]; exact hr.symm

  -- Finally contradict the helper lemma
  exact helper_lemma d this
