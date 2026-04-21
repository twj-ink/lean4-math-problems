import Mathlib

/-
Show that there exists a set A of positive integers with the following property:
  For any infinite set S of primes there exist two positive integers m ∈ A and n ∉ A
  each of which is a product of k distinct elements of S for some k ≥ 2.
-/

-- Definition of set A: products composed of an even number of distinct primes -/
def A : Set ℕ := {n | ∃ (k : ℕ) (p : Fin k → ℕ),
  (∀ i, Nat.Prime (p i)) ∧
  (∀ i j, i ≠ j → p i ≠ p j) ∧
  n = ∏ i, p i ∧
  Even k}

theorem IMO_1994_6 : ∃ A : Set ℕ, ∀ (S : Set ℕ),
  (∀ p ∈ S, Nat.Prime p) → Infinite S →
  ∃ m n, m ∈ A ∧ n ∉ A ∧
    (∃ k ≥ 2, ∃ (t : Finset ℕ), ↑t ⊆ S ∧ t.card = k ∧ m = ∏ x ∈ t, x) ∧
    (∃ k ≥ 2, ∃ (t : Finset ℕ), ↑t ⊆ S ∧ t.card = k ∧ n = ∏ x ∈ t, x) := by
  -- Use the set A we defined
  use A
  intro S hS_prime hS_infinite

  -- Select two different primes from the infinite prime set S
  obtain ⟨p₁, hp₁⟩ := hS_infinite.nonempty
  obtain ⟨p₂, hp₂, hp₂_ne⟩ : ∃ p₂ ∈ S, p₂ ≠ p₁ := by
      have hS_set_infinite : Set.Infinite S := Set.infinite_coe_iff.mp hS_infinite
      by_contra h_not_exists
      push_neg at h_not_exists
      have h_subset : S ⊆ ({p₁} : Set ℕ) := by
        intro x hx
        simp [Set.mem_singleton_iff]
        exact h_not_exists x hx
      have h_singleton_subset : ({p₁} : Set ℕ) ⊆ S := by
        simp [Set.singleton_subset_iff]
        exact hp₁
      have h_eq : S = ({p₁} : Set ℕ) := Set.eq_of_subset_of_subset h_subset h_singleton_subset
      have h_finite : ({p₁} : Set ℕ).Finite := Set.finite_singleton p₁
      have h_S_finite : S.Finite := by
        rw [h_eq]
        exact h_finite
      exact hS_set_infinite h_S_finite

  -- Select a third distinct prime
  obtain ⟨p₃, hp₃, hp₃_ne⟩ :∃ p₃ ∈ S, p₃ ≠ p₁ ∧ p₃ ≠ p₂ := by
      let t : Finset (Subtype S) :=
      {⟨p₁, hp₁⟩, ⟨p₂, hp₂⟩}
      obtain ⟨p₃, hp₃_not_mem⟩ := hS_infinite.exists_notMem_finset t
      let p₃_val := p₃.val
      have hp₃_mem : p₃_val ∈ S := p₃.property
      refine ⟨p₃_val, hp₃_mem, ?_, ?_⟩
      ·
        intro h_eq
        let p₁_sub : Subtype S := ⟨p₁, hp₁⟩
        have h_eq_sub : p₃ = p₁_sub := Subtype.ext h_eq
        have h_mem : p₁_sub ∈ t := by
          simp [t, Finset.mem_insert, Finset.mem_singleton]
          exact Or.symm (Or.inr rfl)
        have : p₃ ∈ t := by rwa [h_eq_sub]
        exact hp₃_not_mem this
      ·
        intro h_eq
        let p₂_sub : Subtype S := ⟨p₂, hp₂⟩
        have h_eq_sub : p₃ = p₂_sub := Subtype.ext h_eq
        have h_mem : p₂_sub ∈ t := by
          simp [t, Finset.mem_insert, Finset.mem_singleton, hp₂_ne]
          exact Or.inr rfl
        have : p₃ ∈ t := by rwa [h_eq_sub]
        exact hp₃_not_mem this

  -- Construct m = p₁ * p₂ (even number of primes)
  let t₂ : Finset ℕ := {p₁, p₂}
  have hcard₂ : t₂.card = 2 := by exact Finset.card_pair (id (Ne.symm hp₂_ne))
  have hsub₂ : ↑t₂ ⊆ S := by
      intro x hx
      simp [t₂] at hx
      cases hx with
      | inl h => rw [h]; exact hp₁
      | inr h => rw [h]; exact hp₂
  let m := ∏ x ∈ t₂, x

  -- Construct n = p₁ * p₂ * p₃ (odd number of primes)
  let t₃ : Finset ℕ := {p₁, p₂, p₃}
  have hcard₃ : t₃.card = 3 := by
    refine Finset.card_eq_three.mpr ?_
    use p₁; use p₂; use p₃
    split_ands
    exact hp₂_ne.symm
    exact hp₃_ne.1.symm
    exact hp₃_ne.2.symm
    unfold t₃; rfl
  have hsub₃ : ↑t₃ ⊆ S := by
      intro x hx
      simp [t₃] at hx
      cases hx with
      | inl h => rw [h]; exact hp₁
      | inr h =>
        cases h with
        | inl h => rw [h]; exact hp₂
        | inr h => rw [h]; exact hp₃
  let n := ∏ x ∈ t₃, x

  -- Verify m ∈ A
  have hmA : m ∈ A := by
    use 2, ![p₁, p₂]
    have hm : m = ∏ x ∈ t₂, x := rfl
    constructor
    · -- Prove ∀ (i : Fin 2), Nat.Prime (![p₁, p₂] i)
      intro i
      fin_cases i
      · -- Case i = 0
        simp [Matrix.cons_val]
        exact hS_prime p₁ hp₁
      · -- Case i = 1
        simp [Matrix.cons_val]
        exact hS_prime p₂ hp₂
    constructor
    · -- Prove ∀ (i j : Fin 2), i ≠ j → ![p₁, p₂] i ≠ ![p₁, p₂] j
      intro i j hij
      fin_cases i <;> fin_cases j
      · -- Case i = 0, j = 0
        contradiction
      · -- Case i = 0, j = 1
        simp [Matrix.cons_val]
        exact hp₂_ne.symm
      · -- Case i = 1, j = 0
        simp [Matrix.cons_val]
        exact hp₂_ne
      · -- Case i = 1, j = 1
        contradiction
    constructor
    · -- Prove m = ∏ i, ![p₁, p₂] i
      simp [hm, t₂]
      have h_eq : {p₁, p₂} = (Finset.univ : Finset (Fin 2)).image (![p₁, p₂]) := by
        ext x
        simp [Finset.mem_image]
        constructor
        · intro hx
          cases' hx with h h
          · use 0
            simp [Matrix.cons_val, h]
          · use 1
            simp [Matrix.cons_val, h]
        · intro ⟨i, hi⟩
          fin_cases i
          · simp [Matrix.cons_val] at hi
            left
            exact hi.symm
          · simp [Matrix.cons_val] at hi
            right
            exact hi.symm
      rw [h_eq, Finset.prod_image]
      · simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.prod_univ_two, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      · intro i _ j _ hij
        fin_cases i <;> fin_cases j
        · simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.zero_eta, Fin.isValue]
        · simp [Matrix.cons_val]
          simp at hij
          exact hp₂_ne (id (Eq.symm hij))
        · simp [Matrix.cons_val]
          simp at hij
          exact hp₂_ne hij
        · simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.mk_one, Fin.isValue]
    · -- Prove Even 2
      use 1

  -- Verify n ∉ A
  have hnA : n ∉ A := by
    intro hnA
    rcases hnA with ⟨k, p', hprime, hne, hprod, heven⟩
    -- n is non-zero (since it's a product of primes)
    have hn0 : n ≠ 0 := by
      rw [hprod]
      intro h
      rw [Finset.prod_eq_zero_iff] at h
      simp at h
      rcases h with ⟨i, hi⟩
      exact (hprime i).ne_zero hi

    -- Create finite set s composed of elements from p'
    let s : Finset ℕ := Finset.image p' Finset.univ
    -- Since p' elements are distinct, cardinality of s equals k
    have h_s_card : s.card = k := by
      rw [Finset.card_image_of_injective]
      · exact Finset.card_fin k
      · intro i j heq
        by_contra w
        push_neg at w
        apply hne at w
        contradiction
    -- n is the product of elements in s
    have h_prod_s : ∏ i ∈ s, i = n := by
      rw [hprod]
      apply Finset.prod_image
      intro i hi j hj heq
      by_contra w
      push_neg at w
      exact (hne i j w) heq
    -- All elements in s are primes
    have hprime_s : ∀ x ∈ s, Nat.Prime x := by
      intro x hx
      rcases Finset.mem_image.1 hx with ⟨i, _, rfl⟩
      exact hprime i
    -- Prove that s must equal {p₁, p₂, p₃}
    have h_s_eq : s = {p₁, p₂, p₃} := by
      apply Finset.ext
      intro q
      constructor
      · intro hq
        have hq_prime := hprime_s q hq
        have hq_dvd_n : q ∣ n := by
          rw [← h_prod_s]
          apply Finset.dvd_prod_of_mem
          exact hq
        simp only [n] at hq_dvd_n
        have hq_prime' : Prime q := by exact Nat.prime_iff.mp (hprime_s q hq)
        rw [Prime.dvd_finset_prod_iff hq_prime'] at hq_dvd_n
        rcases hq_dvd_n with ⟨x, hx, hxq⟩
        simp [t₃] at hx
        simp only [Finset.mem_insert, Finset.mem_singleton, n, t₂, t₃]
        rcases hx with (h1 | h2 | h3)
        . rw [h1] at hxq
          have hp₁_prime : Nat.Prime p₁ := by exact Prime.nat_prime (Nat.prime_iff.mp (hS_prime p₁ hp₁))
          have : q=p₁:=by apply (Nat.prime_dvd_prime_iff_eq hq_prime hp₁_prime).mp hxq
          left; exact this
        . rw [h2] at hxq
          have hp₂_prime : Nat.Prime p₂ := by exact Prime.nat_prime (Nat.prime_iff.mp (hS_prime p₂ hp₂))
          have : q = p₂ := by
            apply (Nat.prime_dvd_prime_iff_eq hq_prime hp₂_prime).mp hxq
          right; left; exact this
        . rw [h3] at hxq
          have hp₃_prime : Nat.Prime p₃ := by exact Prime.nat_prime (Nat.prime_iff.mp (hS_prime p₃ hp₃))
          have : q = p₃ := by
            apply (Nat.prime_dvd_prime_iff_eq hq_prime hp₃_prime).mp hxq
          right; right; exact this

      · intro hq
        simp [t₃] at hq
        rcases hq with (h1 | h2 | h3)
        . have : p₁ ∈ s := by
            have hp₁_dvd_n : p₁ ∣ n := by
              simp [n]
              apply Finset.dvd_prod_of_mem
              simp [t₃, Finset.mem_insert, Finset.mem_singleton]
            rw [← h_prod_s] at hp₁_dvd_n
            have hp₁_prime : Prime p₁ := by exact Nat.prime_iff.mp (hS_prime p₁ hp₁)
            rw [Prime.dvd_finset_prod_iff hp₁_prime] at hp₁_dvd_n --with ⟨x, hx, h_p₁_dvd_x⟩
            rcases hp₁_dvd_n with ⟨x, hx, hxp⟩
            have : p₁ = x := (Nat.prime_dvd_prime_iff_eq (hS_prime p₁ hp₁) (hprime_s x hx)).mp hxp
            rw [this]
            exact hx
          rw [← h1] at this
          exact this

        · have : p₂ ∈ s := by
            have hp₂_dvd_n : p₂ ∣ n := by
              simp [n]
              apply Finset.dvd_prod_of_mem
              simp [t₃, Finset.mem_insert, Finset.mem_singleton]
            rw [← h_prod_s] at hp₂_dvd_n
            have hp₂_prime : Prime p₂ := by exact Nat.prime_iff.mp (hS_prime p₂ hp₂)
            rw [Prime.dvd_finset_prod_iff hp₂_prime] at hp₂_dvd_n --with ⟨x, hx, h_p₁_dvd_x⟩
            rcases hp₂_dvd_n with ⟨x, hx, hxp⟩
            have : p₂ = x := (Nat.prime_dvd_prime_iff_eq (hS_prime p₂ hp₂) (hprime_s x hx)).mp hxp
            rw [this]
            exact hx
          rw [← h2] at this
          exact this
        · have : p₃ ∈ s := by
            have hp₃_dvd_n : p₃ ∣ n := by
              simp [n]
              apply Finset.dvd_prod_of_mem
              simp [t₃, Finset.mem_insert, Finset.mem_singleton]
            rw [← h_prod_s] at hp₃_dvd_n
            have hp₃_prime : Prime p₃ := by exact Nat.prime_iff.mp (hS_prime p₃ hp₃)
            rw [Prime.dvd_finset_prod_iff hp₃_prime] at hp₃_dvd_n --with ⟨x, hx, h_p₁_dvd_x⟩
            rcases hp₃_dvd_n with ⟨x, hx, hxp⟩
            have : p₃ = x := (Nat.prime_dvd_prime_iff_eq (hS_prime p₃ hp₃) (hprime_s x hx)).mp hxp
            rw [this]
            exact hx
          rw [← h3] at this
          exact this

    -- Calculate cardinality of s (should be 3)
    have h_s_card_three : s.card = 3 := by
      rw [h_s_eq]
      rw [Finset.card_insert_of_notMem]
      · rw [Finset.card_insert_of_notMem]
        · rw [Finset.card_singleton]
        · simp [hp₃_ne.2]; push_neg; exact hp₃_ne.2.symm
      · simp [hp₃_ne.1, hp₂_ne]; push_neg; exact ⟨hp₂_ne.symm, hp₃_ne.1.symm⟩
    -- Therefore k=3
    rw [h_s_card] at h_s_card_three
    -- 3 is odd, which contradicts heven
    have h_odd : Odd 3 := by exact Nat.odd_iff.mpr rfl
    rw [← h_s_card_three] at h_odd
    have h3 : ¬ Odd k := by
      rcases heven with ⟨m, hm⟩
      intro h
      rcases h with ⟨n, hn⟩
      omega
    exact h3 h_odd

  -- Return the result
  exact ⟨m, n, hmA, hnA, ⟨2, by norm_num, t₂, hsub₂, hcard₂, rfl⟩,
             ⟨3, by norm_num, t₃, hsub₃, hcard₃, rfl⟩⟩
