import Mathlib

/-
IMO 2014, Problem 1

Let a₀ < a₁ < a₂ < ... be an infinite sequence of positive integers.
Prove that there exists a unique integer n ≥ 1 such that

  aₙ < (a₀ + a₁ + ... + aₙ)/n ≤ aₙ₊₁.
-/
theorem IMO_2014_1 (a : ℕ → ℤ) (apos : ∀ i, 0 < a i) (ha : ∀ i, a i < a (i + 1)) :
    ∃! n : ℕ, 0 < n ∧
              n * a n < (∑ i ∈ Finset.range (n + 1), a i) ∧
              (∑ i ∈ Finset.range (n + 1), a i) ≤ n * a (n + 1) := by
  -- helper_lemma0 translates a unique solution for "p (n+1)" into one with "0 < n ∧ p n"
  have helper_lemma0 {p : ℕ → Prop} (h : ∃! n, p (n + 1)) : (∃! n, 0 < n ∧ p n) := by
    obtain ⟨n, hn1, hn2⟩ := h
    use n + 1
    refine ⟨⟨Nat.succ_pos n, hn1⟩, ?_⟩
    rintro m ⟨hm1, hm2⟩
    have hm3 := hn2 (m - 1)
    dsimp only at hm3
    -- cancel the subtraction assuming m>0
    rw [Nat.sub_add_cancel hm1] at hm3
    exact Nat.eq_add_of_sub_eq hm1 (hm3 hm2)

  -- helper_lemma1 finds the unique i such that s i < z ≤ s (i+1)
  have helper_lemma1 (s : ℕ → ℤ) (hs : ∀ i, s i < s (i + 1)) (z : ℤ) (hs0 : s 0 < z) :
      ∃! i, s i < z ∧ z ≤ s (i + 1) := by
    -- monotonicity from the successor condition
    have hmono : StrictMono s := strictMono_nat_of_lt_succ hs
    let S := { i | z ≤ s (i + 1) }
    -- show S is nonempty by bounding s(i)
    have h3 : ∃ j, j ∈ S := by
      have h5 : ∀ i, s 0 + i ≤ s i := fun i ↦ by
        induction' i with i ih
        · simp
        · have h10 : (Nat.succ i : ℤ) = (i : ℤ) + 1 := by norm_cast
          rw [h10, ←add_assoc]
          exact add_le_of_add_le_right (hs i) ih
      -- pick j large enough using toNat of z - s 0
      use Int.toNat (z - s 0)
      rw [Set.mem_setOf_eq]
      -- rewrite ineq in ℤ back to Nat bound
      have h8 := h5 (Int.toNat (z - s 0))
      have h6 : 0 ≤ z - s 0 := by omega
      have h7 : ((Int.toNat (z - s 0)) :ℤ) = z - s 0 := Int.toNat_of_nonneg h6
      rw [h7] at h8
      rw [add_sub_cancel] at h8
      have h12 : s (Int.toNat (z - s 0)) < s (Int.toNat (z - s 0) + 1) := hs _
      omega
    -- minimal element of S gives the unique i
    use Nat.find h3
    dsimp [S]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · -- show s i < z by minimality
      have h4 := Nat.find_min h3 (m := (Nat.find h3 - 1))
      cases' Nat.eq_zero_or_pos (Nat.find h3) with h5 h5
      · rwa [h5]
      · have h6 : Nat.find h3 - 1 < Nat.find h3 := Nat.sub_one_lt_of_le h5 Nat.le.refl
        have h7 := h4 h6
        rw [Set.mem_setOf_eq] at h7; push_neg at h7
        rwa [Nat.sub_add_cancel h5] at h7
    · -- show z ≤ s (i+1)
      exact Nat.find_spec h3
    · -- uniqueness: any other m leads to contradiction by minimality
      rintro m ⟨hm1, hm2⟩
      symm
      rw [Nat.find_eq_iff]
      refine ⟨hm2, ?_⟩
      intro k hk hkk
      have h9 : s (k + 1) ≤ s m := (StrictMono.le_iff_le hmono).mpr hk
      simp only [Set.mem_setOf_eq] at hkk
      omega

  -- define b(i) = ∑_{j < i} (a_i - a_{j+1}), so b(i) = i*a_i - ∑_{j < i} a_{j+1}
  let b : ℕ → ℤ := fun i ↦ ∑ j ∈ Finset.range i, (a i - a (j + 1))
  have hb : ∀ i, b i = i * a i - ∑ j ∈ Finset.range i, a (j + 1) := by intro i; simp [b]
  have hb1 : b 1 = 0 := by norm_num [b]
  -- show b is strictly increasing for positive i
  have hm : ∀ i, 0 < i → b i < b (i + 1) := by
    intro i hi0; rw [hb, hb, Finset.sum_range_succ]
    have hi := ha i
    push_cast
    nlinarith

  -- rephrase the mean inequality in terms of b:
  -- n * a_n < ∑_{j ≤ n} a_j ≤ n * a_{n+1}  ↔  b n < a₀ ≤ b (n+1)
  have h1 : ∀ j,
    (0 < j ∧ j * a j < ∑ i ∈ Finset.range (j + 1), a i ∧
                   ∑ i ∈ Finset.range (j + 1), a i ≤ j * a (j + 1)) ↔
    (0 < j ∧ b j < a 0 ∧ a 0 ≤ b (j + 1)) := fun j ↦ by
    rw [hb, hb]; constructor
    · rintro ⟨hj0, hj1, hj2⟩; refine ⟨hj0, ?_, ?_⟩
      · suffices H : ↑j * a j < ∑ i ∈ Finset.range j, a (i + 1) + a 0 by
          exact Int.sub_left_lt_of_lt_add H
        rwa [Finset.sum_range_succ'] at hj1
      · rw [Finset.sum_range_succ'] at hj2; rw [Finset.sum_range_succ]
        push_cast; linarith
    · rintro ⟨hj0, hj1, hj2⟩; refine ⟨hj0, ?_, ?_⟩
      · have H := Int.lt_add_of_sub_left_lt hj1; rwa [Finset.sum_range_succ']
      · rw [Finset.sum_range_succ']; rw [Finset.sum_range_succ] at hj2; push_cast at hj2; linarith

  -- prepare the shifted monotonicity for helper_lemma1
  have hm' : ∀ i, b (i + 1) < b (i + 2) := fun i ↦ hm (i + 1) (Nat.succ_pos _)

  -- apply helper_lemma1 to find unique k with b(k+1) < a0 ≤ b(k+2)
  have h3 : ∃! n, b (n + 1) < a 0 ∧ a 0 ≤ b (n + 2) :=
    helper_lemma1 (fun i ↦ b (i + 1)) hm' (a 0) (hb1.trans_lt (apos 0))

  -- shift index and enforce positivity constraint
  replace h3 := helper_lemma0 (p := fun n ↦ b n < a 0 ∧ a 0 ≤ b (n + 1)) h3

  -- finally, transport the existence and uniqueness back to the original statement
  exact (existsUnique_congr h1).mpr h3
