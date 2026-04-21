import Mathlib

/-
Determine all real numbers a for which there exists non-negative reals $x_{1}, \ldots, x_{5}$
which satisfy the relations:
$\sum_{k=1}^{5} kx_{k}=a,$ $\sum_{k=1}^{5} k^{3}x_{k}=a^{2},$ $\sum_{k=1}^{5} k^{5}x_{k}=a^{3}.$
-/

open Finset NNReal Real
open scoped InnerProductSpace

theorem my_favorite_theorem (a : ℝ) :
    (∃ x : Fin 5 → ℝ≥0,
       (∑ k : Fin 5, ((k : ℝ) + 1) * (x k : ℝ)) = a ∧
       (∑ k : Fin 5, ((k : ℝ) + 1)^3 * (x k : ℝ)) = a^2 ∧
       (∑ k : Fin 5, ((k : ℝ) + 1)^5 * (x k : ℝ)) = a^3) ↔
    a = 0 ∨ a = 1 ∨ a = 4 ∨ a = 9 ∨ a = 16 ∨ a = 25 := by
  constructor
  · -- (→) 方向：从存在解推导 a 的取值
    rintro ⟨x, h1, h2, h3⟩
    let S1 := ∑ k : Fin 5, ((k : ℝ) + 1) * (x k : ℝ)
    let S3 := ∑ k : Fin 5, ((k : ℝ) + 1)^3 * (x k : ℝ)
    let S5 := ∑ k : Fin 5, ((k : ℝ) + 1)^5 * (x k : ℝ)
    have hS1 : S1 = a := h1
    have hS3 : S3 = a^2 := h2
    have hS5 : S5 = a^3 := h3

    -- 证明 a ≥ 0
    have a_nonneg : 0 ≤ a := by
      rw [← hS1]
      apply Finset.sum_nonneg
      intro i _
      apply mul_nonneg
      · norm_cast; exact Nat.le_add_left 0 (↑i + 1)
      · exact NNReal.coe_nonneg (x i)

    -- 定义内积空间中的向量 u 和 v
    let u : EuclideanSpace ℝ (Fin 5) := fun i =>
      Real.sqrt (x i) * ((i : ℝ) + 1).rpow (1/2)
    let v : EuclideanSpace ℝ (Fin 5) := fun i =>
      Real.sqrt (x i) * ((i : ℝ) + 1).rpow (5/2)

    -- 计算内积和相关范数平方
    have hu : ‖u‖^2 = ∑ i, u i * u i := by
        -- 第一步：把 ‖u‖^2 展成 ⟪u,u⟫
      rw [← real_inner_self_eq_norm_sq u]
      exact rfl

    have hv : ‖v‖^2 = ∑ i, v i * v i := by
      rw [← real_inner_self_eq_norm_sq v]
      exact rfl
    have huv : ⟪u,v⟫_ℝ = ∑ i, u i * v i := by
      simp
      apply Finset.sum_congr
      · -- univ = univ
        simp
      · -- ∀ x ∈ univ, v x * u x = u x * v x
        intro x hx
        rw [mul_comm]

    -- 计算 u 和 v 的分量表达式
    have hu_i : ∀ i, u i * u i = (x i : ℝ) * ((i : ℝ) + 1) := by
      intro i
      rw [mul_mul_mul_comm]
      norm_num
      left
      rw [← pow_two]
      set a := (i + 1 : ℝ) with ha
      set b := (1/2 : ℝ) with hb
      have hb':b*(2:ℝ)=1:=by rw[hb];simp
      have ha':0<a:=by exact Nat.cast_add_one_pos ↑i
      have ha'':0≤a:=by exact le_of_lt ha'
      have heq : (a ^ b) ^ (2:ℝ) = a:=by
        rw [← Real.rpow_mul ha'' b (2:ℝ), hb', Real.rpow_one]
      nth_rw 2 [← heq]
      simp only [Real.rpow_two]

    have hv_i : ∀ i, v i * v i = (x i : ℝ) * ((i : ℝ) + 1)^5 := by
      intro i
      rw [mul_mul_mul_comm]
      norm_num
      left
      rw [← pow_two]
      set a := (i + 1 : ℝ) with ha
      set b := (5/2 : ℝ) with hb
      have hb':b*(2:ℝ)=5:=by rw[hb];simp
      have ha':0<a:=by exact Nat.cast_add_one_pos ↑i
      have ha'':0≤a:=by exact le_of_lt ha'
      have heq : (a ^ b) ^ (2:ℝ) = a^5:=by
        rw [← Real.rpow_mul ha'' b (2:ℝ), hb']
        norm_cast
      rw [← heq]
      simp only [Real.rpow_two]

    have huv_i : ∀ i, u i * v i = (x i : ℝ) * ((i : ℝ) + 1)^3 := by
      intro i
      rw [mul_mul_mul_comm]
      norm_num
      left
      set a := (i + 1 : ℝ) with ha
      -- set b1 := (1/2 : ℝ) with hb1
      -- set b2 := (5/2 : ℝ) with hb2
      rw [← Real.rpow_add]
      have : (1/2:ℝ)+5/2=3:=by linarith
      rw [this]
      norm_cast -- Target: 0 < a
      exact Nat.cast_add_one_pos ↑i

    -- 将内积和范数关联到 S1, S3, S5
    rw [Finset.sum_congr rfl (λ i hi => hu_i i)] at hu
    rw [← h1] at hS1
    have : ∑ k:Fin 5, (k + 1 :ℝ) * ((x k):ℝ) = ∑ i:Fin 5, ↑(x i :ℝ) * (i + 1:ℝ) := by congr;simp_rw [mul_comm]
    rw [← this, ← hS1] at hu

    rw [Finset.sum_congr rfl (λ i hi => hv_i i)] at hv
    rw [← h3] at hS5
    have : ∑ k:Fin 5, (k + 1 :ℝ)^5 * ((x k):ℝ) = ∑ i:Fin 5, ↑(x i :ℝ) * (i + 1:ℝ)^5 := by congr;simp_rw [mul_comm]
    rw [← this, ← hS5] at hv

    rw [Finset.sum_congr rfl (λ i hi => huv_i i)] at huv
    rw [← h2] at hS3
    have : ∑ k:Fin 5, (k + 1 :ℝ)^3 * ((x k):ℝ) = ∑ i:Fin 5, ↑(x i :ℝ) * (i + 1:ℝ)^3 := by congr;simp_rw [mul_comm]
    rw [← this, ← hS3] at huv

    -- 应用 Cauchy-Schwarz 不等式
    have h_cs := real_inner_le_norm u v  -- ⟪u, v⟫ ≤ ‖u‖ * ‖v‖
    -- have h_cs := NNReal.sum_mul_le_sqrt_mul_sqrt Finset.univ (by exact fun a ↦ x a) (by exact fun a ↦ x a)


    have h_norm_helper: (‖u‖^2) * (‖v‖^2) = (S1 * S5) := by rw [hu,hv]
    have h_norm : ‖u‖ * ‖v‖ = Real.sqrt (S1 * S5) := by
      rw [← mul_pow] at h_norm_helper
      refine Eq.symm ((fun {x y} hx hy ↦ (Real.sqrt_eq_iff_eq_sq hx hy).mpr) ?_ ?_ (id (Eq.symm h_norm_helper)))
      · -- 0 ≤ S1 * S5
        apply mul_nonneg
        · rw [hS1,← hS1,← hu]
          apply pow_two_nonneg  -- ‖u‖^2 ≥ 0
        · rw [hS5,← hS5,← hv]
          apply pow_two_nonneg  -- ‖v‖^2 ≥ 0
      · -- 0 ≤ ‖u‖ * ‖v‖
        apply mul_nonneg
        · apply norm_nonneg     -- ‖u‖ ≥ 0
        · apply norm_nonneg     -- ‖v‖ ≥ 0

    replace h_cs := pow_le_pow_left₀ ?_ h_cs 2
    have heq0 : (‖u‖ * ‖v‖) ^ 2 = (‖u‖)^2 * (‖v‖) ^ 2:=by rw [mul_pow]

    rw [heq0,huv,hu,hv] at h_cs

    have h_eq : a ^ 4 = a ^ 4 := by ring
    have h_cs_eq : ⟪u, v⟫_ℝ = ‖u‖ * ‖v‖ := by
      apply le_antisymm (by exact real_inner_le_norm u v)
      rw [h_norm, hS1, hS5, huv, hS3]
      rw [h1,h2,h3]
      nth_rw 1 [← pow_one a]
      rw [← pow_add]
      norm_num
      have : √(a ^ 4) = √((a ^ 2)^2):=by ring_nf
      rw [this]
      rw [Real.sqrt_sq_eq_abs (a^2)]
      have hpos : a ^ 2 ≥ 0:=by exact sq_nonneg a
      rcases lt_or_eq_of_le hpos with hlt | heq
      · -- hlt : 0 < a ^ 2
        have : |a ^ 2| = a ^ 2 := by exact abs_sq a
        rw [this]
      · -- heq : 0 = a ^ 2
        simp_rw [← heq]
        simp only [abs_zero, le_refl]


    -- 等号成立条件：u 和 v 线性相关
    have h_lin_dep : ∃ c : ℝ, c • u = v := by
      rw [inner_eq_norm_mul_iff_real] at h_cs_eq
      -- 情况1: u = 0
      by_cases hu_zero : u = 0
      · -- 当 u = 0 时，证明 v = 0
        use 0  -- 取 c = 0
        rw [hu_zero, zero_smul]  -- 0 • 0 = 0
        -- 证明 v = 0
        simp [hu_zero] at *
        have S5_eq_0: S5=0:=by
          rw [hS1,h1] at hu
          rw [← hu,zero_pow] at h3
          rw [h3] at hS5
          exact hS5
          simp
        simp [S5_eq_0] at hv
        exact hv.symm

      · -- 当 u ≠ 0 时，使用 c = ‖v‖ / ‖u‖
        use (‖v‖ / ‖u‖)
        -- 证明范数非零
        have hn : ‖u‖ ≠ 0 := by
          rw [ne_eq, norm_eq_zero]
          exact hu_zero
        -- 通过标量乘法等式推导
        calc
          (‖v‖ / ‖u‖) • u = (1 / ‖u‖) • (‖v‖ • u) := by
            rw [smul_smul, div_eq_mul_inv, mul_comm, one_div]
          _ = (1 / ‖u‖) • (‖u‖ • v) := by rw [h_cs_eq]
          _ = (1 / ‖u‖ * ‖u‖) • v := by rw [smul_smul]
          _ = 1 • v := by
            rw [one_div_mul_cancel hn]
            simp
          _ = v := by rw [one_smul]

    -- 分析线性相关条件
    cases' h_lin_dep with c hc
    have hc_i : ∀ i, v i = c * u i := by
      intro i
      have := congr_fun hc i
      exact id (Eq.symm this)
------------------------------------------------------
    -- 情况分析: a = 0 或 a > 0
    cases' eq_or_lt_of_le a_nonneg with ha_zero ha_pos
    · -- a = 0
      left
      exact ha_zero.symm
    · -- a > 0
      right
      -- 获取非零分量的索引
      have exists_ne_zero : ∃ i, x i ≠ 0 := by
        by_contra h
        push_neg at h
        have : u = 0 := by
          ext i
          simp [u, h i]
        rw [this, norm_zero, sq, mul_zero, hS1, h1] at hu
        linarith
      choose i0 hi0 using exists_ne_zero

      -- 证明所有非零分量对应相同的 k = i0 + 1
      have h_same : ∀ i, x i ≠ 0 → i = i0 := by
        intro i hi
        have : v i = c * u i := hc_i i
        simp [u, v] at this
        -- 两边除以 √(x i) (因为 x i ≠ 0)
        have hx_i : Real.sqrt (x i) ≠ 0 :=
          Real.sqrt_ne_zero'.mpr (NNReal.coe_pos.mpr (pos_of_ne_zero hi))
        field_simp [hx_i] at this
        -- 两边除以 (i+1)^{1/2}
        have hi_pos : (i : ℝ) + 1 > 0 := Nat.cast_add_one_pos i
        have hi_ne_zero : (i : ℝ) + 1 ≠ 0 := ne_of_gt hi_pos
        -- 由this推出(i+1)^2=c
        have heqi : (i + 1) ^ 2 = c := by
          rw [← mul_assoc,mul_comm c] at this
          set a := (x i : ℝ) with ha
          set b := (i + 1 : ℝ) with hb
          apply_fun (· / √a) at this
          rw [mul_comm, ← mul_div_assoc', mul_assoc, mul_comm √a, ← mul_div_assoc'] at this
          have sq_apos : √a≠0:=by exact hx_i
          have m1:√a/√a=1:=by exact (div_eq_one_iff_eq hx_i).mpr rfl
          rw [m1,mul_one,mul_one] at this
          apply_fun (· / b^(1/2:ℝ)) at this
          rw [← mul_div_assoc'] at this
          have bpos:b≥0:=by exact le_of_lt hi_pos
          have bpos':√b≠0:=by exact (sqrt_ne_zero bpos).mpr hi_ne_zero
          have bpos'':b^(1/2:ℝ)≠0:=by
            have heq:√b=b^(1/2:ℝ):=by exact Real.sqrt_eq_rpow b
            rw [heq] at bpos'
            exact bpos'
          have m2:b ^ (5 / 2:ℝ) / b ^ (1 / 2:ℝ)=b^2:=by
            ring_nf
            refine CancelDenoms.inv_subst bpos'' ?_
            have helper: b ^ (2:ℝ) * b ^ (1 / 2:ℝ)=b^(5/2:ℝ):=by
              rw [← Real.rpow_add (by exact hi_pos) 2 (1/2)]
              norm_num
            rw [← helper]
            simp only [one_div, Real.rpow_two, u, v]
          have m3:(b ^ (1 / 2:ℝ) / b ^ (1 / 2:ℝ))=1:=by exact (div_eq_one_iff_eq bpos'').mpr rfl
          rw [m2,m3,mul_one] at this
          exact this

        -- 现在有: (i+1)^2 = c
        have hi0_pos: (i0 : ℝ) + 1 > 0 := Nat.cast_add_one_pos i0
        have hi0_ne_zero : (i0 : ℝ) + 1 ≠ 0 := ne_of_gt hi0_pos
        have : v i0 = c * u i0 := hc_i i0
        simp [u, v] at this
        have hx_i0 : Real.sqrt (x i0) ≠ 0 :=
          Real.sqrt_ne_zero'.mpr (NNReal.coe_pos.mpr (pos_of_ne_zero hi0))
        field_simp [hx_i0] at this
        -- 由this推出(i0+1)^2=c
        have heqi0 : (i0 + 1) ^ 2 = c := by
          rw [← mul_assoc,mul_comm c] at this
          set a := (x i0 : ℝ) with ha
          set b := (i0 + 1 : ℝ) with hb
          apply_fun (· / √a) at this
          rw [mul_comm, ← mul_div_assoc', mul_assoc, mul_comm √a, ← mul_div_assoc'] at this
          have sq_apos : √a≠0:=by exact hx_i0
          have m1:√a/√a=1:=by exact (div_eq_one_iff_eq hx_i0).mpr rfl
          rw [m1,mul_one,mul_one] at this
          apply_fun (· / b^(1/2:ℝ)) at this
          rw [← mul_div_assoc'] at this
          have bpos:b≥0:=by exact le_of_lt hi0_pos
          have bpos':√b≠0:=by exact (sqrt_ne_zero bpos).mpr hi0_ne_zero
          have bpos'':b^(1/2:ℝ)≠0:=by
            have heq:√b=b^(1/2:ℝ):=by exact Real.sqrt_eq_rpow b
            rw [heq] at bpos'
            exact bpos'
          have m2:b ^ (5 / 2:ℝ) / b ^ (1 / 2:ℝ)=b^2:=by
            ring_nf
            refine CancelDenoms.inv_subst bpos'' ?_
            have helper: b ^ (2:ℝ) * b ^ (1 / 2:ℝ)=b^(5/2:ℝ):=by
              rw [← Real.rpow_add (by exact hi0_pos) 2 (1/2)]
              norm_num
            rw [← helper]
            simp only [one_div, Real.rpow_two, u, v]
          have m3:(b ^ (1 / 2:ℝ) / b ^ (1 / 2:ℝ))=1:=by exact (div_eq_one_iff_eq bpos'').mpr rfl
          rw [m2,m3,mul_one] at this
          exact this


        -- 得到 c = (i0+1)^2
        rw [← heqi] at heqi0
        norm_cast at heqi0
        simp at heqi0
        exact Fin.eq_of_val_eq (id (Eq.symm heqi0))

      -- 计算 a = (i0 + 1)^2
      have h_a : a = ((i0 : ℝ) + 1)^2 := by
        -- 使用第一个和第三个方程
        have h1_i0 : a = (i0 + 1) * x i0 := by
          rw [← h1, ← hS1]
          apply Finset.sum_eq_single i0
          · intro i _ hi
            have : x i = 0 := by
              by_contra h'
              exact hi (h_same i h')
            simp [this]
          · simp


        have h3_i0 : a^3 = (i0 + 1)^5 * x i0 := by
          rw [← h3, ← hS5]
          apply Finset.sum_eq_single i0
          · intro i _ hi
            have : x i = 0 := by
              by_contra h'
              exact hi (h_same i h')
            simp [this]
          · simp
        rw [h1_i0] at h3_i0  -- 将 a = (i0+1)*x_i0 代入 a^3 的表达式
        rw [h1_i0]            -- 目标变为 (↑↑i0 + 1) * ↑(x i0) = (↑↑i0 + 1) ^ 2

        -- 从 h3_i0 得到: [(i0+1)*x_i0]^3 = (i0+1)^5 * x_i0
        have h_eq : ((i0 : ℝ) + 1)^3 * (x i0)^3 = ((i0 : ℝ) + 1)^5 * (x i0) := by
          linear_combination h3_i0

        -- 两边除以 (i0+1)^3 (因为非零)
        have h_nz : (i0 : ℝ) + 1 ≠ 0 := by positivity
        rw [← mul_right_inj' (pow_ne_zero 3 h_nz)] at h_eq

        -- 现在有: (x i0)^3 = (i0+1)^2 * x_i0
        -- 两边除以 x_i0 (因为非零)
        have hx_nz : (x i0 : ℝ) ≠ 0 := by exact_mod_cast hi0
        rw [← mul_right_inj' hx_nz] at h_eq

        -- 得到: (x i0)^2 = (i0+1)^2
        -- 开平方（取正根，因为 x i0 ≥ 0 且 i0+1 > 0）
        have h_sq : (x i0 : ℝ) ^ 2 = (i0 + 1) ^ 2 := by
          simp at h_eq
          cases' h_eq with h1 h2 h3
          · -- ⊢ ↑(x i0) ^ 2 = (↑↑i0 + 1) ^ 2
            set a := (x i0 : ℝ) with ha
            set b := (i0 + 1 : ℝ) with hb
            cases' h1 with h11 h12
            · apply_fun (· / a) at h11
              rw [← mul_div_assoc', ← mul_div_assoc'] at h11
              have m1:(a:ℝ)^3/a=a^2:=by
                -- 将除法转换为乘法：a^3 / a = a^3 * a⁻¹
                rw [div_eq_mul_inv]
                exact (mul_inv_eq_iff_eq_mul₀ hx_nz).mpr rfl
              have m2:a/a=1:=by exact (div_eq_one_iff_eq hx_nz).mpr ha
              rw [m1,m2,mul_one] at h11
              apply_fun (· / b^3) at h11
              rw [mul_comm, ← mul_div_assoc'] at h11
              have m3:(b ^ 3 / b ^ 3) = 1:=by simp [h_nz]
              have m4 : b ^ 5 / b ^ 3 = b ^ 2 := by
                calc
                  b ^ 5 / b ^ 3 = b ^ (5 - 3) := by
                    ring_nf
                    simp
                    refine (mul_inv_eq_iff_eq_mul₀ ?_).mpr ?_
                    exact pow_ne_zero 3 h_nz
                    rw [← pow_add]
                    norm_num
                  _ = b ^ 2 := by rfl
              rw [m3,m4,mul_one] at h11
              exact h11
            · contradiction
          · exact False.elim (hi0 h2)

        have hx_nonneg : 0 ≤ (x i0 : ℝ) := by exact NNReal.coe_nonneg _
        have hi0_nonneg : 0 ≤ (i0 + 1 : ℝ) := by positivity
        rw [eq_comm, pow_two, pow_two] at h_sq
        apply_fun Real.sqrt at h_sq
        norm_cast at h_sq
        simp at h_sq
        rw [← h_sq]
        field_simp
        rw [pow_two]

      -- 枚举所有可能的 i0
      rw [h_a]
      fin_cases i0 <;> simp <;> norm_num
    · -- 0 ≤ ⟪u, v⟫_ℝ
      rw [huv,hS3,h2]
      exact sq_nonneg a


---------------------------------------------



  · -- (←) 方向：为每个 a 值构造解
    rintro (rfl | rfl | rfl | rfl | rfl | rfl)
    · -- a = 0: 全零解
      use fun _ => 0
      simp

    · -- a = 1: m=1
      use fun i => if i=0 then 1 else 0
      split_ands
      rw [Finset.sum_eq_single 0]
      · simp
      · intros b hb hne
        simp [hne]
      · intro h0
        simp
        contradiction
      rw [Finset.sum_eq_single 0]
      · simp
      · intros b hb hne
        simp [hne]
      · intro h0
        simp
        contradiction
      rw [Finset.sum_eq_single 0]
      · simp
      · intros b hb hne
        simp [hne]
      · intro h0
        simp
        contradiction


    · -- a = 4: m=2
      use fun i => if i=1 then 2 else 0
      split_ands
      rw [Finset.sum_eq_single 1]
      · simp
        linarith
      · intros b hb hne
        simp [hne]
      · intro h0
        simp
        contradiction
      rw [Finset.sum_eq_single 1]
      · simp
        linarith
      · intros b hb hne
        simp [hne]
      · intro h0
        simp
        contradiction
      rw [Finset.sum_eq_single 1]
      · simp
        linarith
      · intros b hb hne
        simp [hne]
      · intro h0
        simp
        contradiction

    · -- a = 9: m=3
      use fun i => if i=2 then 3 else 0
      split_ands
      rw [Finset.sum_eq_single 2]
      · simp
        linarith
      · intros b hb hne
        simp [hne]
      · intro h0
        simp
        contradiction
      rw [Finset.sum_eq_single 2]
      · simp
        linarith
      · intros b hb hne
        simp [hne]
      · intro h0
        simp
        contradiction
      rw [Finset.sum_eq_single 2]
      · simp
        linarith
      · intros b hb hne
        simp [hne]
      · intro h0
        simp
        contradiction
    · -- a = 16: m=4
      use fun i => if i=3 then 4 else 0
      split_ands
      rw [Finset.sum_eq_single 3]
      · simp
        norm_cast
      · intros b hb hne
        simp [hne]
      · intro h0
        simp
        contradiction
      rw [Finset.sum_eq_single 3]
      · simp
        norm_cast
      · intros b hb hne
        simp [hne]
      · intro h0
        simp
        contradiction
      rw [Finset.sum_eq_single 3]
      · simp
        norm_cast
      · intros b hb hne
        simp [hne]
      · intro h0
        simp
        contradiction
    · -- a = 25: m=5
      use fun i => if i=4 then 5 else 0
      split_ands
      rw [Finset.sum_eq_single 4]
      · simp
        norm_cast
      · intros b hb hne
        simp [hne]
      · intro h0
        simp
        contradiction
      rw [Finset.sum_eq_single 4]
      · simp
        norm_cast
      · intros b hb hne
        simp [hne]
      · intro h0
        simp
        contradiction
      rw [Finset.sum_eq_single 4]
      · simp
        norm_cast
      · intros b hb hne
        simp [hne]
      · intro h0
        simp
        contradiction
