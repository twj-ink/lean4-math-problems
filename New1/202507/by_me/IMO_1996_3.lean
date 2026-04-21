import Mathlib

theorem IMO_1996_3 (f : ℕ → ℕ) :
    (∀ m n, f (m + f n) = f (f m) + f n) ↔
    (∀ x, f x = 0) ∨ (∀ x, ∃ q n0 r a : ℕ, 0 ≤ r → r < n0 → x = q * n0 + r → f x = n0 * (a * r + q)) := by
  constructor

  · intro h

    have hf0 : f 0 = 0 := by
      specialize h 0 0
      simp_rw [zero_add] at h
      exact Nat.left_eq_add.mp h

    have hff : ∀ n, f (f n) = f n := by
      intro n
      specialize h 0 n
      simp_rw [zero_add, hf0, zero_add] at h
      exact h

    set S : Set ℕ := {n | f n = n} with hS

    have hS0 : 0 ∈ S := by
      rw [hS]; exact hf0
        -- 情况1: S 中无非零元素 → 则 f 恒为零
    by_cases hS' : ∀ n, n > 0 → n ∉ S
    ·
      left -- f x = 0
      intro x
      by_cases hx : x = 0
      ·
        simp [hx, hf0]
      ·
        specialize hS' x
        have x_not_in : x ∉ S := hS' (Nat.zero_lt_of_ne_zero hx)
        rw [hS] at x_not_in
        -- 说明S中只有0
        have fx_in : f x ∈ S := by
          rw [hS,← hff]
          simp only [Set.mem_setOf_eq]
          rw [hff]
        have fx_0 : f x = 0 := by
          by_contra hne
          push_neg at hne
          have : f x > 0 := by exact Nat.zero_lt_of_ne_zero hne
          have fx_not_in : f x ∉ S := by
            sorry
          contradiction
        exact fx_0

    · -- 情况2：存在正不动点
      right
      push_neg at hS'
      obtain ⟨n0, hn0_pos, hn0_fixed⟩ := hS'
      -- 定义正不动点集合 T
      let T : Set ℕ := {k | 0 < k ∧ f k = k}
      have T_nonempty : T.Nonempty := ⟨n0, hn0_pos, hn0_fixed⟩
      -- 取最小正不动点 n0
      let n0_min := Nat.find T_nonempty
      have hn0_min_mem : n0_min ∈ T := Nat.find_spec T_nonempty
      have hn0_min : ∀ k < n0_min, k ∉ T := fun k hk => Nat.find_min T_nonempty hk
      have hn0_min_pos : 0 < n0_min := hn0_min_mem.1
      have hn0_min_fixed : f n0_min = n0_min := hn0_min_mem.2

      -- 证明 f(k * n0_min) = k * n0_min
      have f_mul : ∀ k, f (k * n0_min) = k * n0_min := by
        intro k
        induction k with
        | zero => simp [hf0]
        | succ k IH =>
          rw [Nat.succ_mul, add_comm]
          -- 使用函数方程
          specialize h (n0_min) (k*n0_min)
          simp [hff, IH, hn0_min_fixed] at h
          exact h

      -- 证明所有不动点都是 n0_min 的倍数
      have fixed_point_mul : ∀ n, f n = n → n0_min ∣ n := by
        intro n hn
        -- 使用带余除法：n = q * n0_min + r
        set q := n / n0_min with hq1
        set r := n % n0_min with hr1
        have hr : r < n0_min := Nat.mod_lt n hn0_min_pos
        have hn_eq : n = q * n0_min + r := Eq.symm (Nat.div_add_mod' n n0_min)
        simp [hn_eq]

        have : f (r + q * n0_min) = f r + q * n0_min := by
          calc
            f (r + q * n0_min) = f (r + (f (q * n0_min))) := by rw [f_mul q]
            _ = f r + q * n0_min := by
              specialize h r (q*n0_min)
              rw [hff r, f_mul q] at h
              rw [f_mul q]
              exact h
        simp [hn_eq, add_comm, this] at hn
        -- 现在有 f r = r
        by_cases hr0 : r = 0
        · -- r=0 时，n = q * n0_min，整除成立
          rw [hr0]
          simp
        · -- r>0 时，r 是更小的正不动点，与 n0_min 的最小性矛盾
          have hr_pos : 0 < r := Nat.pos_of_ne_zero hr0
          have : r ∈ T := by exact Set.mem_sep hr_pos hn
          have r_in := hn0_min r hr
          contradiction

      -- 对任意 x，应用带余除法
      intro x
      let q := x / n0_min
      let r := x % n0_min
      have hr_lt : r < n0_min := Nat.mod_lt x hn0_min_pos
      have hx_eq : x = q * n0_min + r := Eq.symm (Nat.div_add_mod' x n0_min)
      -- 计算 f(x)
      have : f x = f (r + f (q * n0_min)) := by
        rw [hx_eq, f_mul, add_comm]
      rw [this, h, hff, f_mul]  -- 化简
      -- f(r) 是不动点，故为 n0_min 的倍数
      have : f (f r) = f r := hff r
      have : n0_min ∣ f r := fixed_point_mul (f r) this
      rcases this with ⟨a, ha⟩  -- f r = a * n0_min
      -- 构造存在量词
      use q, n0_min, 1, a
      intro _ _ hx  -- 假设条件（0≤r, r< n0_min, x =q*n0_min+r）
      -- rw [hx]  -- 由于 hx_eq 已知，这里重写
      rw [ha]
      ring_nf  -- 整理表达式：a * n0_min + q * n0_min = n0_min * (a + q)


  ·
    intro ans
    cases' ans with h1 h2
    · -- h1 : ∀ (x : ℕ), f x = 0
      simp [h1]

    · -- h2 : ∀ (x : ℕ), ∃ q n0 r a, 0 ≤ r → r < n0 → x = q * n0 + r → f x = n0 * (a * r + q)
      sorry
