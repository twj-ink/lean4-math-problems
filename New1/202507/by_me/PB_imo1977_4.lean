import Mathlib

/-
Let $a,b,A,B$ be given reals.
We consider the function defined by
  f(x) = 1 - a \cdot \cos(x) - b \cdot \sin(x) - A \cdot \cos(2x) - B \cdot \sin(2x).
Prove that if for any real number $x$ we have $f(x) \geq 0$,
then $a^2 + b^2 \leq 2$ and $A^2 + B^2 \leq 1.$
-/
open Real Set
open scoped BigOperators

theorem imo1977_4
  (a b A B : ℝ)
  (f : ℝ → ℝ)
  (hf : ∀ x, f x = 1 - a * cos x - b * sin x - A * cos (2 * x) - B * sin (2 * x))
  (h : ∀ x, f x ≥ 0) :
  a ^ 2 + b ^ 2 ≤ 2 ∧ A ^ 2 + B ^ 2 ≤ 1 := by
  constructor
  ·
    -- 第一部分：证明 a² + b² ≤ 2
    set D := Real.sqrt (a^2 + b^2) with hD'
    by_cases hD : D = 0
    · -- 若 D = 0，则 a = 0 且 b = 0
      simp [hD]
      rw [hD] at hD'
      have heq:(a ^ 2 + b ^ 2)=0:=by
        have hD'':√(a ^ 2 + b ^ 2)=0:=by exact hD'.symm
        rw [Real.sqrt_eq_zero] at hD''
        · -- ⊢ a ^ 2 + b ^ 2 = 0
          exact hD''
        · -- ⊢ 0 ≤ a ^ 2 + b ^ 2
          refine add_nonneg (sq_nonneg a) (sq_nonneg b)
      rw [heq]
      exact zero_le_two
    · -- 当 D ≠ 0 时，构造角度 φ 使得 cos φ = a/D 且 sin φ = b/D
      have hD_nonneg : 0 ≤ D := Real.sqrt_nonneg _
      by_cases ha : a = 0
      · -- 处理 a = 0 的情况
        simp [ha] at hD' ⊢
        rw [Real.sqrt_sq_eq_abs] at hD'
        have hb : b = D ∨ b = -D := by exact eq_or_eq_neg_of_abs_eq (id (Eq.symm hD'))
        -- 计算 f(x + π/4) + f(x - π/4)
        have h_expr : ∀ x, f (x + π/4) + f (x - π/4) = 2 - √2 * (b * sin x) := by
          intro x
          rw [hf, hf, ha]
          simp [cos_add, sin_add, cos_sub, sin_sub, cos_pi_div_four, sin_pi_div_four]
          ring_nf
          rw [add_assoc]
          have heq :x * 2 + π * -1 / 2=x*2-π/2:=by ring
          simp_rw [mul_div_assoc',mul_one,heq,cos_add_pi_div_two,sin_add_pi_div_two,cos_sub_pi_div_two,sin_sub_pi_div_two]
          ring_nf

        have h4 : ∀ x, 2 - √2 * (b * sin x) ≥ 0 := by
          intro x
          have := add_nonneg (h (x + π/4)) (h (x - π/4))
          rwa [h_expr x] at this
        -- 取 x = π/2
        cases' hb with hb1 hb2
        · -- b = D
          specialize h4 (π/2)
          field_simp at h4
          apply_fun (· / √2) at h4
          field_simp at h4
          have hbpos:b≠0:=Ne.symm (Lean.Grind.ne_of_ne_of_eq_right hb1 fun a ↦ hD (id (Eq.symm a)))
          have hbpos':√b≠0:=(sqrt_ne_zero (le_of_le_of_eq hD_nonneg (id (Eq.symm hb1)))).mpr hbpos
          refine (le_sqrt' (by refine sqrt_ne_zero'.mp hbpos')).mp h4
          refine monotone_div_right_of_nonneg (by simp)

        · -- b = -D
          specialize h4 (-(π/2))
          field_simp at h4
          apply_fun (· / √2) at h4
          field_simp at h4
          have : sin (-π / 2) = sin (0 - (π/2)):=by ring
          rw [this,sin_sub_pi_div_two] at h4
          simp at h4
          rw [hb2] at h4 ⊢
          simp at h4
          have : (-D)^2=D^2:=by exact neg_pow_two D
          rw [this]
          refine (le_sqrt' (lt_of_le_of_ne hD_nonneg fun a ↦ hD (id (Eq.symm a)))).mp h4
          refine monotone_div_right_of_nonneg (by simp)

-----------------------------------------------------------------------------
      · -- 当 a ≠ 0 时，使用更简单的方法
        -- 计算 f(x + π/4) + f(x - π/4)
        have hsum : ∀ x, f (x + π/4) + f (x - π/4) = 2 - √2 * (a * cos x + b * sin x) := by
          intro x
          rw [hf, hf]
          simp [cos_add, sin_add, cos_sub, sin_sub, cos_pi_div_four, sin_pi_div_four]
          field_simp
          ring_nf
          have : x * 2 + -π / 2 = x*2-π/2:=by ring
          simp_rw [mul_div_assoc',mul_one,cos_add_pi_div_two,sin_add_pi_div_two,
            mul_neg,mul_one,this,cos_sub_pi_div_two,sin_sub_pi_div_two]
          simp

        -- 利用非负性得到 a*cos x + b*sin x ≤ √2
        have h3 : ∀ x, f (x + π/4) + f (x - π/4) ≥ 0 :=
          fun x => add_nonneg (h _) (h _)
        have h4 : ∀ x, a * cos x + b * sin x ≤ √2 := by
          intro x
          have := h3 x
          rw [hsum] at this
          have : a * cos x + b * sin x ≤ 2 / √2 := by
            field_simp at this
            apply_fun (· / √2) at this
            field_simp at this
            rw [div_sqrt]
            exact this
            refine monotone_div_right_of_nonneg (by norm_num)
          have t_div : (2 : ℝ) / √2 = √2 := by simp
          rwa [t_div] at this
        -- 直接使用柯西-施瓦茨不等式找到最大值点
        let M := Real.sqrt (a^2 + b^2)
        -- 当 a ≠ 0 时，存在 x₀ 使得 a*cos x₀ + b*sin x₀ = M
        have h_max : ∃ x₀, a * cos x₀ + b * sin x₀ = M := by
          by_cases hb : b = 0
          · -- 当 b = 0 时
            cases' lt_or_ge a 0 with ha_neg ha_nonneg
            · use π
              simp
              simp [M,hb]
              rw [sqrt_sq_eq_abs a]
              exact Eq.symm (abs_of_neg ha_neg)
            · use 0
              simp
              simp [M,hb]
              exact Eq.symm (sqrt_sq ha_nonneg)

          · -- 当 b ≠ 0 时
            set x := Real.arcsin (b / D) with hx
            have h_sin : sin x = b / D := by
              rw [hx]
              field_simp
              rw [sin_arcsin]
              exact div_mul_cancel₀ b hD

              · -- ⊢ -1 ≤ b / D
                cases' lt_or_ge b 0 with hb_neg hb_nonneg
                · -- b < 0
                  have m1 : a^2≥0:=by exact sq_nonneg a
                  have m2 : D ≥ -b := by
                    calc
                      D = √(a^2+b^2) := by exact hD'
                      _ ≥ √(0 + b^2) := by refine sqrt_le_sqrt ?_; field_simp; exact m1
                      _ = √(b^2)     := by rw [zero_add]
                      _ = |b|        := by exact sqrt_sq_eq_abs b
                      _ = -b         := by exact abs_of_neg hb_neg
                  apply_fun (· / D) at m2
                  field_simp at m2
                  apply neg_le.mpr
                  rw [neg_div']
                  exact m2
                  exact monotone_div_right_of_nonneg hD_nonneg

                · -- b ≥ 0
                  have : b / D ≥0 :=by exact div_nonneg hb_nonneg hD_nonneg
                  linarith
              · -- ⊢ b / D ≤ 1
                cases' lt_or_ge b 0 with hb_neg hb_nonneg
                · -- b < 0
                  have : b / D<0 :=by
                    apply_fun (· / D) at hb_neg
                    field_simp at hb_neg
                    exact hb_neg
                    refine StrictMono.div_const (fun ⦃a b⦄ a ↦ a) (lt_of_le_of_ne hD_nonneg fun a ↦ hD (id (Eq.symm a)))
                  linarith

                · -- b ≥ 0
                  have m1 : a^2≥0:=by exact sq_nonneg a
                  have m2 : D ≥ b := by
                    calc
                      D = √(a^2+b^2) := by exact hD'
                      _ ≥ √(0 + b^2) := by refine sqrt_le_sqrt ?_; field_simp; exact m1
                      _ = √(b^2)     := by rw [zero_add]
                      _ = |b|        := by exact sqrt_sq_eq_abs b
                      _ = b         := by exact abs_of_nonneg hb_nonneg
                  apply_fun (· / D) at m2
                  field_simp at m2
                  exact m2
                  exact monotone_div_right_of_nonneg hD_nonneg
            have h_cos : cos x = Real.sqrt (1 - (b / D)^2) := by
              rw [cos_arcsin]
            have : a * cos x + b * sin x = a * Real.sqrt (1 - (b / D)^2) + b * (b / D) := by
              rw [h_cos,h_sin]

            cases' lt_or_ge a 0 with ha_neg ha_nonneg
            · -- a < 0
              use π - x
              simp only [cos_pi_sub, mul_neg, sin_pi_sub, M]
              rw [h_sin,h_cos]
              field_simp
              rw [← hD']

              calc
                -(a * √(D ^ 2 - b ^ 2) * D) + b * b * D = -(a * √(a^2) * D) + b * b * D:= by simp; left; rw [hD']; field_simp
                _ = -(a * |a| * D) + b * b * D := by simp;left;left;exact sqrt_sq_eq_abs a
                _ = -(a * -a * D) + b * b * D := by
                  have : |a|=-a:=by exact abs_of_neg ha_neg
                  rw [this]
                _ = (a * a + b * b) * D := by ring
                _ = (D * D) * D := by simp_rw [← pow_two, hD']; field_simp
                _ = D * (D * D) := by rw [mul_assoc]
            · -- a ≥ 0
              use x
              rw [this]
              field_simp
              simp [M,D]
              ring_nf
              field_simp
              ring

        -- 代入 x₀ 得 M ≤ √2
        obtain ⟨x₀, hx₀⟩ := h_max
        specialize h4 x₀
        rw [hx₀] at h4
        simp [M] at h4
        exact h4
-----------------------------------------------------------------------------

  · -- 证明 A² + B² ≤ 1
    set C := Real.sqrt (A^2 + B^2) with hC'
    by_cases hC : C = 0
    · rw [hC] at hC'
      have heq : A^2+B^2=0:=by
        have hC'':√(A ^ 2 + B ^ 2)=0:=by exact hC'.symm
        rw [Real.sqrt_eq_zero] at hC''
        · -- ⊢ a ^ 2 + b ^ 2 = 0
          exact hC''
        · -- ⊢ 0 ≤ a ^ 2 + b ^ 2
          refine add_nonneg (sq_nonneg A) (sq_nonneg B)
      rw [heq]
      exact zero_le_one' ℝ
    · -- 当 C ≠ 0 时
      have hC_nonneg : 0 ≤ C := Real.sqrt_nonneg _
      -- 利用 f(x) + f(x + π) ≥ 0
      have h1 : ∀ x, f x + f (x + π) = 2 - 2 * (A * cos (2 * x) + B * sin (2 * x)) := by
        intro x
        rw [hf, hf]
        simp [cos_add_pi, sin_add_pi, cos_add_two_pi, sin_add_two_pi]
        ring_nf
        rw [mul_comm π,cos_add_two_pi,sin_add_two_pi]
        ring
      have h2 : ∀ x, 2 - 2 * (A * cos (2 * x) + B * sin (2 * x)) ≥ 0 := by
        intro x
        have := add_nonneg (h x) (h (x + π))
        rwa [h1 x] at this
      -- 存在 x₀ 使得 A*cos(2x₀) + B*sin(2x₀) = C
      have h_exists : ∃ x₀, A * cos (2 * x₀) + B * sin (2 * x₀) = C := by
        by_cases hA : A = 0
        · -- 当 A = 0 时
          cases' lt_or_ge B 0 with hB_neg hB_nonneg
          · -- B < 0
            use 3 * π / 4
            simp [hA, Real.sqrt_sq_eq_abs, abs_of_neg hB_neg]
            -- B * sin (3π/2) = B * -1 = -B = √C
            have m1 : 2 * (3 * π / 4) = 2 * π - π/2 := by ring
            rw [m1,sin_two_pi_sub,sin_pi_div_two,mul_neg,mul_one,hC',hA]
            field_simp
            calc
              -B = |B| :=by exact Eq.symm (abs_of_neg hB_neg)
              _ = √(B^2):=by exact Eq.symm (sqrt_sq_eq_abs B)
          · -- B ≥ 0
            use π / 4
            simp [hA, Real.sqrt_sq_eq_abs, abs_of_nonneg hB_nonneg]
            have : 2 * (π / 4) = π / 2:=by ring
            rw [this,sin_pi_div_two,mul_one,hC',hA,zero_pow (by linarith),zero_add]
            exact Eq.symm (sqrt_sq hB_nonneg)


        · -- 当 A ≠ 0 时
          set x := Real.arcsin (B / C) with hx
          have h_sin : sin x = B / C := by
            rw [hx]
            ring_nf
            apply sin_arcsin ?_ ?_
            · -- ⊢ -1 ≤ B / C
              field_simp
              cases' lt_or_ge B 0 with hb_neg hb_nonneg
              · -- B < 0
                have m1 : A^2≥0:=by exact sq_nonneg A
                have m2 : C ≥ -B := by
                  calc
                    C = √(A^2+B^2) := by exact hC'
                    _ ≥ √(0 + B^2) := by refine sqrt_le_sqrt ?_; field_simp; exact m1
                    _ = √(B^2)     := by rw [zero_add]
                    _ = |B|        := by exact sqrt_sq_eq_abs B
                    _ = -B         := by exact abs_of_neg hb_neg
                apply_fun (· / C) at m2
                field_simp at m2
                apply neg_le.mpr
                rw [neg_div']
                exact m2
                exact monotone_div_right_of_nonneg hC_nonneg

              · -- b ≥ 0
                have : B / C ≥0 :=by exact div_nonneg hb_nonneg hC_nonneg
                linarith
            · -- ⊢ b / D ≤ 1
              field_simp
              cases' lt_or_ge B 0 with hb_neg hb_nonneg
              · -- B < 0
                have : B / C < 0 :=by
                  apply_fun (· / C) at hb_neg
                  field_simp at hb_neg
                  exact hb_neg
                  refine StrictMono.div_const (fun ⦃a b⦄ a ↦ a) (lt_of_le_of_ne hC_nonneg fun a ↦ hC (id (Eq.symm a)))
                linarith

              · -- b ≥ 0
                have m1 : A^2≥0:=by exact sq_nonneg A
                have m2 : C ≥ B := by
                  calc
                    C = √(A^2+B^2) := by exact hC'
                    _ ≥ √(0 + B^2) := by refine sqrt_le_sqrt ?_; field_simp; exact m1
                    _ = √(B^2)     := by rw [zero_add]
                    _ = |B|        := by exact sqrt_sq_eq_abs B
                    _ = B         := by exact abs_of_nonneg hb_nonneg
                apply_fun (· / C) at m2
                field_simp at m2
                exact m2
                exact monotone_div_right_of_nonneg hC_nonneg
          have h_cos : cos x = Real.sqrt (1 - (B / C)^2) := by
            rw [cos_arcsin]
          cases' lt_or_ge A 0 with ha_neg ha_nonneg
          · use π/2 - x/2
            have m1 : A * cos (2 * (π / 2 - x / 2)) + B * sin (2 * (π / 2 - x / 2)) = A * cos (π - x) + B * sin (π - x):=by ring
            rw [m1,cos_pi_sub,sin_pi_sub,h_cos,h_sin]
            field_simp
            calc
              -(A * √(C ^ 2 - B ^ 2) * C) + B * B * C = -(A * √(A^2) * C) + B * B * C:= by simp; left; rw [hC']; field_simp
              _ = -(A * |A| * C) + B * B * C := by simp;left;left;exact sqrt_sq_eq_abs A
              _ = -(A * -A * C) + B * B * C := by
                have : |A|=-A:=by exact abs_of_neg ha_neg
                rw [this]
              _ = (A * A + B * B) * C := by ring
              _ = (C * C) * C := by simp_rw [← pow_two, hC']; field_simp
              _ = C * (C * C) := by rw [mul_assoc]
          · use x/2
            field_simp
            rw [h_sin,h_cos]
            field_simp
            calc
              A * √(C ^ 2 - B ^ 2) + B * B = A * √(A^2) + B * B := by simp; left; rw [hC']; field_simp
              _ = A * A + B * B := by
                have : √(A^2)=A:=by exact sqrt_sq ha_nonneg
                rw [this]
              _ = C * C := by simp_rw [← pow_two, hC']; field_simp

      -- 代入 x₀ 得 C ≤ 1
      obtain ⟨x₀, hx₀⟩ := h_exists
      specialize h2 x₀
      rw [hx₀] at h2
      field_simp at h2
      rw [hC'] at h2
      apply (sqrt_le_sqrt_iff (by norm_num)).mp
      have : √1=1:=by ring
      rw [this]
      exact h2
