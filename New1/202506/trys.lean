import Mathlib

theorem sum_not_fib {N : ℕ}
  (fib: ℕ → ℕ)
  (hfib0: fib 0 = 0)
  (hfib1: fib 1 = 1)
  (hfib_rec: ∀ n, fib (n + 2) = fib n + fib (n + 1)):
    ¬∃ n, fib n = fib N + fib (N + 1) + fib (N + 2) + fib (N + 3) := by
  -- 斐波那契数列的递推关系 (使用全局递推关系)
  have fib_add_two (n : ℕ) : fib (n + 2) = fib n + fib (n + 1) := hfib_rec n

  /- 基本性质证明 -/
  -- 所有项大于等于0
  have fib_nonneg (n : ℕ) : fib n ≥ 0 := by
    induction n using Nat.strongRecOn with
    | ind n IH =>
      cases n with
      | zero => simp [hfib0]
      | succ n =>
        cases n with
        | zero => simp [hfib1]
        | succ n =>
          rw [fib_add_two]
          simp

  -- n≥1时值严格大于0
  have fib_pos {n : ℕ} (h : n ≥ 1) : fib n > 0 := by
    induction h with
    | refl => rw [hfib1]; simp
    | step h ih =>
      cases' h with k hk
      simp [hfib_rec]
      right
      omega
      simp [hfib_rec]
      right
      omega

  -- 所有项单调递增
  have fib_strict_mono_aux : ∀ n, fib n ≤ fib (n + 1) := by
    intro n
    cases n
    · simp [hfib0, hfib1]
    · rw [hfib_rec]
      simp

  -- 证明单调性
  have fib_mono (m k : ℕ) (h : m ≤ k) : fib m ≤ fib k := by
    induction' h with k _ h IH
    · rfl
    · apply le_trans
      omega
      exact fib_strict_mono_aux k

  -- n≥2时严格单调递增
  have fib_strict_mono (n : ℕ) (h : n ≥ 2) : fib n < fib (n + 1) := by
    induction h with
    | refl =>
      have := fib_strict_mono_aux 1
      rw [hfib1, fib_add_two] at this
      simp at this
      simp
      repeat rw [hfib_rec]
      omega
    | step h ih =>
      cases' h with k hk
      · -- n = 2
        rw [fib_add_two, fib_add_two, hfib1, fib_add_two]
        simp
        repeat rw [hfib_rec]
        simp
        omega
      · -- n = k + 3
        repeat rw [hfib_rec]
        simp
        have t1:k+1≥1:=by omega
        exact fib_pos t1

  -- 主证明开始
  set S := fib N + fib (N + 1) + fib (N + 2) + fib (N + 3) with hs

  -- 化简表达式
  have hS_eq1 : S = fib (N + 5) - fib (N + 1) := by
    rw [hs]
    repeat rw [fib_add_two]
    omega

  have hS_eq2 : S = fib (N + 4) + fib (N + 2) := by
    rw [hs, fib_add_two (N + 2), fib_add_two (N + 1)]
    repeat rw [hfib_rec]
    omega

  -- 证明下界: S > fib(N+4)
  have h_lower : fib (N + 4) < S := by
    rw [hS_eq2]
    apply lt_add_of_pos_right
    exact fib_pos (by omega)

  -- 证明上界: S < fib(N+5)
  have h_upper : S < fib (N + 5) := by
    rw [hS_eq2, fib_add_two (N + 3)]
    have : fib (N + 2) < fib (N + 3) := fib_strict_mono (N + 2) (by omega)
    linarith

  -- 反证法: 假设存在n使得fib(n)=S
  intro ⟨n, hn⟩
  rw [← hn] at h_lower h_upper

  -- 分情况讨论n的位置
  by_cases h_n_lt : n < N + 4
  · -- 情况1: n < N+4
    have h_le : fib n ≤ fib (N + 3) := fib_mono n (N + 3) (by omega)
    have h_lt : fib (N + 3) < fib (N + 4) := fib_strict_mono (N + 3) (by omega)
    linarith

  · -- 情况2: n ≥ N+4
    push_neg at h_n_lt
    have : N + 5 ≤ n ∨ n = N + 4 := by omega
    cases this with
    | inl h =>  -- n ≥ N+5
      have h_le : fib (N + 5) ≤ fib n := fib_mono (N + 5) n (by omega)
      linarith
    | inr h =>  -- n = N+4
      subst h
      rw [fib_add_two] at h_upper
      linarith
