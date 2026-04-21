import Mathlib

/-
IMO 2009 3

Let `f : ℕ → ℕ` be a strictly increasing function.
Suppose that there exists `A, B, C, D ∈ ℕ` such that
  `f(f(n)) = A*n + B` and `f(f(n) + 1) = C*n + D` for any `n ∈ ℕ`.
Prove that there exists `M, N ∈ ℕ` such that `f(n) = M*n + N` for all `n ∈ ℕ`.
-/

/-
Main theorem: `f` strictly increasing and satisfying
`f(f n) = A*n + B` and `f(f n + 1) = C*n + D` forces
`f(n) = M*n + N`.
-/

theorem IMO_2009_3 {f : ℕ → ℕ} (hf : StrictMono f)
    (h : ∃ A B, ∀ n, f (f n) = A * n + B) (h0 : ∃ C D, ∀ n, f (f n + 1) = C * n + D) :
    ∃ M N, ∀ n, f n = M * n + N := by

  -- In any nonempty type `α`, a map `f : α → ℕ` attains a global minimum.
  -- Here specialized to `f : ℕ → ℕ`, shows there is a minimal value of `f`.
  have exists_map_minimal (f : ℕ → ℕ) :
    ∃ n₀, ∀ n, f n₀ ≤ f n := by
    by_contra h
    simp only [not_exists, not_forall, not_le] at h
    -- 0 is an element of ℕ and serves as a starting point
    -- Assume no minimal value, then from f 0 keep finding smaller values
    let a₀ := 0
    -- Induction: for each m ≤ f a₀, there exists n with f n < m
    have dec : ∀ {m}, m ≤ f a₀ → ∃ n, f n < m := by
      refine Nat.decreasingInduction (λ k _ ⟨n, hn⟩ ↦ ?_) (h a₀)
      obtain ⟨b, hb⟩ := h n
      exact ⟨b, hb.trans_le (Nat.le_of_lt_succ hn)⟩
    obtain ⟨b, hb⟩ := dec (zero_le _)
    exact Nat.not_le_of_lt hb (zero_le _)

  -- If `f` has no maximal preimage, then for any k, there exists n with k ≤ f n.
  have unbounded_of_forall_map_not_maximal
    {f : ℕ → ℕ} (hf : ∀ n, ∃ m, f n < f m) : ∀ k, ∃ n, k ≤ f n := by
    intro k
    induction k with
    | zero =>
        -- base case k=0: f 0 ≥ 0 trivially
        use 0
        exact Nat.zero_le (f 0)
    | succ k ih =>
        -- inductive step: from k to k+1, find n with k ≤ f n, then m with f n < f m
        rcases ih with ⟨n, hn⟩
        rcases hf n with ⟨m, hm⟩
        exact ⟨m, Nat.succ_le_of_lt (by exact Nat.lt_of_le_of_lt hn hm)⟩

  -- From a strictly increasing map `f` bounded above, there exists a maximal preimage.
  have exists_map_maximal_of_bdd {f : ℕ → ℕ}
    (hf : ∃ N, ∀ n, f n ≤ N) : ∃ n₀, ∀ n, f n ≤ f n₀ := by
    by_contra h
    push_neg at h
    rcases hf with ⟨N, hN⟩
    -- Use the above `unbounded_of_forall_map_not_maximal` lemma on `h`
    have h_unbdd := unbounded_of_forall_map_not_maximal h
    rcases h_unbdd (N + 1) with ⟨n, hn⟩
    exact Nat.not_le_of_lt hn (hN n)

  -- If linear inequalities `A*n + B ≤ C*n + D` hold for all `n`, then `A ≤ C`.
  have le_of_linear_growth {A B C D : ℕ}
    (h : ∀ n, A * n + B ≤ C * n + D) : A ≤ C := by
    -- Evaluate at n = D + 1 to compare leading coefficients
    replace h : A * (D + 1) + B ≤ C * (D + 1) + D := by exact h (D + 1)
    -- Rewrite to isolate `A*(D+1) < C*(D+1)`
    rw [← Nat.lt_add_one_iff, Nat.add_assoc, ← Nat.succ_mul] at h
    exact Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_right (by exact Nat.lt_of_add_right_lt h))

  -- If `f n + m ≤ f (n+1)`, then `m*(n-k) ≤ f n - f k`.
  have mul_sub_le_sub_map_of_diff {m : ℕ} {f : ℕ → ℕ}
    (hm : ∀ n, f n + m ≤ f (n + 1)) (n k) :
    m * (n - k) ≤ f n - f k := by
    obtain h | ⟨c, rfl⟩ : n ≤ k ∨ ∃ c, n = k + c :=
      (Nat.le_total n k).imp_right Nat.exists_eq_add_of_le
    -- Case 1: `n ≤ k`
    · rw [Nat.sub_eq_zero_of_le h, Nat.mul_zero]
      exact Nat.zero_le _
    -- Case 2: `n ≥ k`
    · rw [Nat.add_sub_cancel_left]; apply Nat.le_sub_of_add_le
      induction c with
        | zero => rw [Nat.mul_zero, Nat.zero_add, Nat.add_zero]
        | succ c c_ih =>
            rw [Nat.mul_succ, Nat.add_right_comm]
            exact (Nat.add_le_add_right c_ih m).trans (hm _)

  -- From strict monotonicity we get `n-k ≤ f n - f k`.
  have sub_le_sub_map_of_strict_mono {f : ℕ → ℕ} (hf : StrictMono f) (n k) :
    (n - k) ≤ f n - f k :=
    (n - k).one_mul ▸ mul_sub_le_sub_map_of_diff (λ n ↦ hf n.lt_succ_self) n k

  -- From monotonicity and an upper difference bound, we get `f n - f k ≤ m*(n-k)`.
  have sub_map_le_mul_sub_of_monotone {m : ℕ} {f : ℕ → ℕ}
    (hf : Monotone f) (hm : ∀ n, f (n + 1) ≤ f n + m) (n k) :
    f n - f k ≤ m * (n - k) := by
    obtain h | ⟨c, rfl⟩ : n ≤ k ∨ ∃ c, n = k + c :=
      (Nat.le_total n k).imp_right Nat.exists_eq_add_of_le
    -- Case 1: `n ≤ k`
    · rw [Nat.sub_eq_zero_of_le h, Nat.mul_zero, Nat.le_zero, Nat.sub_eq_zero_iff_le]
      exact hf h
    -- Case 2: `n ≥ k`
    · rw [Nat.add_sub_cancel_left]; apply Nat.sub_le_of_le_add
      induction c with
        | zero => rw [Nat.mul_zero, Nat.zero_add, Nat.add_zero]
        | succ c c_ih =>
            rw [Nat.mul_succ, Nat.add_right_comm]
            exact (hm _).trans (Nat.add_le_add_right c_ih m)

  -- The basic strict monotonicity fact: `f n < f (n+1)`
  have hf0 (n) : f n < f (n + 1) := hf n.lt_succ_self

  rcases h with ⟨A, B, h⟩
  rcases h0 with ⟨C, D, h0⟩

  ---- First, show that `A = C`
  obtain rfl : A = C := by
    apply Nat.le_antisymm
    -- Show `A ≤ C`
    · refine le_of_linear_growth (B := B) (D := D) λ n ↦ ?_
      rw [← h, ← h0]
      exact (hf0 (f n)).le
    -- Show `C ≤ A`
    · refine le_of_linear_growth (B := D) (D := A + B) λ n ↦ ?_
      rw [← h0, ← Nat.add_assoc, ← Nat.mul_succ, ← h]
      exact hf.monotone (hf n.lt_succ_self)

  ---- Reduce to showing that all the differences are equal
  suffices ∃ M, ∀ n, f (n + 1) = M + f n by
    -- Prove linearity from constant difference M
    let NatNat (c : ℕ) (f : ℕ → ℕ) (h : ∀ n, f (n + 1) = c + f n) : ∀ n, f n = c * n + f 0 :=
      fun n =>
        Nat.recOn n
          (by rw [Nat.mul_zero, Nat.zero_add])
          (fun n ih => by
            rw [h n, Nat.mul_succ, ih, Nat.add_left_comm, Nat.add_assoc])
    exact this.imp λ M hM ↦ ⟨f 0, (by exact fun n ↦ NatNat M f hM n)⟩

  ---- Pick a minimal difference and a maximal difference
  let d (n : ℕ) : ℕ := f (n + 1) - f n
  obtain ⟨xm, hxm⟩ : ∃ xm, ∀ n, d xm ≤ d n := exists_map_minimal d
  obtain ⟨xM, hxM⟩ : ∃ xM, ∀ n, d n ≤ d xM := by
    refine exists_map_maximal_of_bdd ⟨A, λ n ↦ ?_⟩
    apply (sub_le_sub_map_of_strict_mono hf _ _).trans
    rw [h, h, Nat.mul_succ, Nat.add_right_comm, Nat.add_sub_cancel_left]
    -- Here we use the functional equations to bound the differences by A

  ---- Reduce the question to `d(xm) = d(xM)`
  suffices d xM ≤ d xm by
    refine ⟨d xm, λ n ↦ Nat.eq_add_of_sub_eq (hf0 n).le ?_⟩
    exact Nat.le_antisymm ((hxM n).trans this) (hxm n)

  ---- Strengthen the properties of `xm` and `xM`
  have hxm0 : ∀ n k, d xm * (n - k) ≤ f n - f k :=
    mul_sub_le_sub_map_of_diff λ n ↦ Nat.add_le_of_le_sub' (hf0 n).le (hxm n)

  have hxM0 : ∀ n k, f n - f k ≤ d xM * (n - k) := by
    refine sub_map_le_mul_sub_of_monotone hf.monotone λ n ↦ ?_
    rw [Nat.add_comm (f n)]
    exact Nat.le_add_of_sub_le (hxM n)

  ---- Get a bound of `A` in terms of `D - B`, `xm`, and `xM`
  obtain ⟨K, rfl⟩ : ∃ K, D = B + K := by
    have h1 : f (f 0) ≤ f (f 0 + 1) := (hf0 (f 0)).le
    rw [h, h0, Nat.mul_zero, Nat.zero_add, Nat.zero_add] at h1
    exact Nat.exists_eq_add_of_le h1

  have hA1 : A + d xM ≤ d xm * d xM + K := by
    rw [← Nat.add_le_add_iff_left (n := A * xm + B), Nat.add_add_add_comm, ← Nat.mul_succ,
      ← Nat.add_assoc, ← h, Nat.add_add_add_comm, Nat.add_right_comm, ← h0]
    apply (Nat.add_le_add_right (Nat.le_add_of_sub_le (hxM0 (f xm.succ) (f xm + 1))) _).trans
    rw [Nat.add_right_comm, ← Nat.mul_add_one, Nat.add_comm, Nat.mul_comm]
    refine Nat.add_le_add_left (Nat.mul_le_mul_right _ ?_) _
    rw [← Nat.sub_sub, Nat.sub_add_cancel (Nat.sub_pos_of_lt (hf xm.lt_succ_self))]

  have hA2 : d xm * d xM + K ≤ A + d xm := by
    rw [← Nat.add_le_add_iff_left (n := A * xM + B), Nat.add_add_add_comm, Nat.add_right_comm,
      ← h0, Nat.add_add_add_comm, ← A.mul_succ, ← Nat.add_assoc, ← h]
    have h1 := hf.monotone (hf xM.lt_succ_self)
    apply Nat.add_le_of_le_sub' (Nat.le_add_right_of_le h1)
    rw [Nat.add_comm, Nat.add_sub_assoc h1, Nat.add_comm]
    apply (Nat.add_le_add_right (hxm0 _ _) _).trans_eq'
    rw [← Nat.mul_succ, Nat.sub_succ, Nat.succ_pred_eq_of_pos (Nat.sub_pos_of_lt (hf0 _))]

  exact Nat.le_of_add_le_add_left (hA1.trans hA2)
