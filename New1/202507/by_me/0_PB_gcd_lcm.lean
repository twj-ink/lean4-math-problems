import Mathlib
open Nat Real
set_option maxHeartbeats 0
/- 定义三个有理数的最小公倍数 -/
def lcm_rat (a b c : ℚ) : ℚ :=
  Nat.lcm (Nat.lcm a.num.natAbs b.num.natAbs) c.num.natAbs / Nat.gcd (Nat.gcd a.den b.den) c.den


/- 辅助引理：有理数最小公倍数的整式表示 -/
lemma lcm_rat_eq (a b c : ℚ) (ha : a > 0) (hb : b > 0) (hc : c > 0) :
    lcm_rat a b c = Nat.lcm (Nat.lcm a.num.natAbs b.num.natAbs) c.num.natAbs / Nat.gcd (Nat.gcd a.den b.den) c.den := rfl

/- 关键引理：有理数最小公倍数等于分子lcm除以分母gcd -/
lemma lcm_rat_property (a b c : ℚ) (ha : a > 0) (hb : b > 0) (hc : c > 0) :
    lcm_rat a b c = ↑(Nat.lcm (Nat.lcm a.num.natAbs b.num.natAbs) c.num.natAbs) / ↑(Nat.gcd (Nat.gcd a.den b.den) c.den) := rfl


theorem my_favorite_theorem' (L : ℕ) (hL : L > 0) (v : Fin 3 → ℕ)
    (hv0 : v 0 = 155) (hv1 : v 1 = 200) (hv2 : v 2 = 275) :
    IsLeast {t : ℚ | t > 0 ∧ (v 0 * t) % L = 0 ∧ (v 1 * t) % L = 0 ∧ (v 2 * t) % L = 0}
      ((Nat.lcm (Nat.lcm (L / Nat.gcd (v 0) L) (L / Nat.gcd (v 1) L)) (L / Nat.gcd (v 2) L)) /
      (Nat.gcd (Nat.gcd (v 0 / Nat.gcd (v 0) L) (v 1 / Nat.gcd (v 1) L)) (v 2 / Nat.gcd (v 2) L)):ℚ)  := by
      -- 定义辅助函数
  -- 定义辅助函数
  set g0 := Nat.gcd (v 0) L with hg0; set g1 := Nat.gcd (v 1) L with hg1; set g2 := Nat.gcd (v 2) L with hg2
  set N0 := L / g0 with n0; set N1 := L / g1 with n1; set N2 := L / g2 with n2
  set D0 := v 0 / g0 with d0; set D1 := v 1 / g1 with d1; set D2 := v 2 / g2 with d2
  -- 证明gcd整除
  have dvd_g0 : g0 ∣ v 0 ∧ g0 ∣ L := by exact gcd_dvd (v 0) L
  have dvd_g1 : g1 ∣ v 1 ∧ g1 ∣ L := by exact gcd_dvd (v 1) L
  have dvd_g2 : g2 ∣ v 2 ∧ g2 ∣ L := by exact gcd_dvd (v 2) L
  -- 证明除法精确
  have exact_div0 : g0 * N0 = L := by rw [n0]; apply Nat.mul_div_cancel'; exact dvd_g0.2
  have exact_div1 : g1 * N1 = L := by rw [n1]; apply Nat.mul_div_cancel'; exact dvd_g1.2
  have exact_div2 : g2 * N2 = L := by rw [n2]; apply Nat.mul_div_cancel'; exact dvd_g2.2
  have exact_D0 : g0 * D0 = v 0 := by rw [d0]; apply Nat.mul_div_cancel'; exact dvd_g0.1
  have exact_D1 : g1 * D1 = v 1 := by rw [d1]; apply Nat.mul_div_cancel'; exact dvd_g1.1
  have exact_D2 : g2 * D2 = v 2 := by rw [d2]; apply Nat.mul_div_cancel'; exact dvd_g2.1
  -- 证明互质
  have coprime0 : Nat.gcd N0 D0 = 1 := by
    rw [n0, d0, gcd_comm, Nat.gcd_div (dvd_g0.1) (dvd_g0.2), hg0]
    apply Nat.div_self
    exact gcd_pos_of_pos_right (v 0) hL
  have coprime1 : Nat.gcd N1 D1 = 1 := by
    rw [n1, d1, gcd_comm, Nat.gcd_div (dvd_g1.1) (dvd_g1.2), hg1]
    apply Nat.div_self
    exact gcd_pos_of_pos_right (v 1) hL
  have coprime2 : Nat.gcd N2 D2 = 1 := by
    rw [n2, d2, gcd_comm, Nat.gcd_div (dvd_g2.1) (dvd_g2.2), hg2]
    apply Nat.div_self
    exact gcd_pos_of_pos_right (v 2) hL
  -- 定义有理数 T_i
  set T0 := (N0:ℚ) / D0 with t0; set T1 := (N1 : ℚ) / D1 with t1; set T2 := (N2 : ℚ) / D2 with t2
  -- 证明 T_i > 0
  have N0_pos : N0 > 0 := by
    rw [n0]; apply Nat.div_pos; exact gcd_le_right (v 0) hL; exact gcd_pos_of_pos_right (v 0) hL
  have D0_pos : D0 > 0 := by
    rw [d0]; apply Nat.div_pos; refine gcd_le_left L ?_; omega; exact gcd_pos_of_pos_right (v 0) hL
  have T0_pos : T0 > 0 := by
    rw [t0]; apply _root_.div_pos <;> norm_cast

  have N1_pos : N1 > 0 := by
    rw [n1]; apply Nat.div_pos; exact gcd_le_right (v 1) hL; exact gcd_pos_of_pos_right (v 1) hL
  have D1_pos : D1 > 0 := by
    rw [d1]; apply Nat.div_pos; refine gcd_le_left L ?_; omega; exact gcd_pos_of_pos_right (v 1) hL
  have T1_pos : T1 > 0 := by
    rw [t1]; apply _root_.div_pos <;> norm_cast

  have N2_pos : N2 > 0 := by
    rw [n2]; apply Nat.div_pos; exact gcd_le_right (v 2) hL; exact gcd_pos_of_pos_right (v 2) hL
  have D2_pos : D2 > 0 := by
    rw [d2]; apply Nat.div_pos; refine gcd_le_left L ?_; omega; exact gcd_pos_of_pos_right (v 2) hL
  have T2_pos : T2 > 0 := by
    rw [t2]; apply _root_.div_pos <;> norm_cast
  -- 计算最小公倍数
  set T_val := lcm_rat T0 T1 T2
  have T_val_def : T_val = lcm_rat T0 T1 T2 := rfl
  -- 证明 T_val 等于目标表达式
  have T_val_eq : T_val = Nat.lcm (Nat.lcm N0 N1) N2 / Nat.gcd (Nat.gcd D0 D1) D2 := by
    rw [T_val_def, lcm_rat_property T0 T1 T2 T0_pos T1_pos T2_pos]
    congr
    · have m1: N0 >0:=by exact div_gcd_pos_of_pos_right (v 0) hL
      have m2: (↑N0 / ↑D0:ℚ).num = (N0:ℕ):= by apply Rat.num_div_eq_of_coprime; simp; refine div_gcd_pos_of_pos_left L ?_; omega; exact coprime0
      have m3: (↑N0 / ↑D0:ℚ).num>0:=by exact Rat.num_pos.mpr T0_pos
      have m4: (↑N0 / (D0:ℚ)).num = (N0 / (D0:ℚ)).num.natAbs:=by refine Eq.symm (Int.natAbs_of_nonneg ?_); rw [m2]; simp
      have m5:(↑N0 / (D0:ℚ)).num.natAbs = (N0:ℤ):=by rw [← m2,m4];simp
      norm_cast at m5
    · have m1: N1 >0:=by exact div_gcd_pos_of_pos_right (v 1) hL
      have m2: (↑N1 / ↑D1:ℚ).num = (N1:ℕ):= by apply Rat.num_div_eq_of_coprime; simp; refine div_gcd_pos_of_pos_left L ?_; omega; exact coprime1
      have m3: (↑N1 / ↑D1:ℚ).num>0:=by exact Rat.num_pos.mpr T1_pos
      have m4: (↑N1 / (D1:ℚ)).num = (N1 / (D1:ℚ)).num.natAbs:=by refine Eq.symm (Int.natAbs_of_nonneg ?_); rw [m2]; simp
      have m5:(↑N1 / (D1:ℚ)).num.natAbs = (N1:ℤ):=by rw [← m2,m4];simp
      norm_cast at m5
    · have m1: N2 >0:=by exact div_gcd_pos_of_pos_right (v 2) hL
      have m2: (↑N2 / ↑D2:ℚ).num = (N2:ℕ):= by apply Rat.num_div_eq_of_coprime; simp; refine div_gcd_pos_of_pos_left L ?_; omega; exact coprime2
      have m3: (↑N2 / ↑D2:ℚ).num>0:=by exact Rat.num_pos.mpr T2_pos
      have m4: (↑N2 / (D2:ℚ)).num = (N2 / (D2:ℚ)).num.natAbs:=by refine Eq.symm (Int.natAbs_of_nonneg ?_); rw [m2]; simp
      have m5:(↑N2 / (D2:ℚ)).num.natAbs = (N2:ℤ):=by rw [← m2,m4];simp
      norm_cast at m5
    -- (↑N0 / ↑D0).den = D0
    -- Rat.den_div_eq_of_coprime
    · have m1: N0 >0:=by exact div_gcd_pos_of_pos_right (v 0) hL
      have m2: (↑N0 / ↑D0:ℚ).den = (D0:ℤ):= by apply Rat.den_div_eq_of_coprime; simp; refine div_gcd_pos_of_pos_left L ?_; omega; exact coprime0
      norm_cast at m2
    · have m1: N1 >0:=by exact div_gcd_pos_of_pos_right (v 1) hL
      have m2: (↑N1 / ↑D1:ℚ).den = (D1:ℤ):= by apply Rat.den_div_eq_of_coprime; simp; refine div_gcd_pos_of_pos_left L ?_; omega; exact coprime1
      norm_cast at m2
    · have m1: N2 >0:=by exact div_gcd_pos_of_pos_right (v 2) hL
      have m2: (↑N2 / ↑D2:ℚ).den = (D2:ℤ):= by apply Rat.den_div_eq_of_coprime; simp; refine div_gcd_pos_of_pos_left L ?_; omega; exact coprime2
      norm_cast at m2

  have T_pos : (T_val:ℝ) > (0:ℝ) := by
    norm_cast
    rw [T_val_def, lcm_rat]
    apply _root_.div_pos
    · apply Nat.cast_pos.2
      apply lcm_pos
      refine lcm_pos ?_ ?_
      simp
      linarith
      simp
      linarith
      simp
      linarith
    · apply Nat.cast_pos.2
      apply gcd_pos_of_pos_left
      refine gcd_pos_of_pos_left T1.den ?_
      exact Rat.den_pos T0

  -- 证明 T_val 是一个解
  have T_val_sol : ∀ i, (v i * T_val : ℚ) % L = 0 := by
    intro i
    fin_cases i
    · simp
      rw [← exact_D0, ←  exact_div0]
      simp[mul_assoc,← mul_sub,mul_dvd_mul_iff_left (show (g0 :ℝ)≠0 by simp;refine Nat.pos_iff_ne_zero.mp ?_;exact gcd_pos_of_pos_right (v 0) hL)]
      repeat rw [← mul_div_assoc', ← mul_sub]
      simp only [_root_.mul_eq_zero, Rat.natCast_eq_zero]
      right; right
      rw [← mul_div_assoc']
      nth_rw 1 [← mul_one T_val]
      rw [← mul_sub]
      simp only [_root_.mul_eq_zero, Rat.natCast_eq_zero]
      right
      set curr :ℚ := ↑g0 * ↑N0 with h
      have : curr / curr = 1 := by
        have currpos:curr≠0:=by
          simp [h]
          push_neg
          split_ands
          · have : g0 > 0 := by exact gcd_pos_of_pos_right (v 0) hL
            exact Nat.ne_zero_of_lt this
          · omega
        exact (div_eq_one_iff_eq currpos).mpr h
      rw [this]
      exact Lean.Grind.IntModule.sub_self 1


    · simp
      rw [← exact_D1, ←  exact_div0]
      simp[mul_assoc,← mul_sub,mul_dvd_mul_iff_left (show (g0 :ℝ)≠0 by simp;refine Nat.pos_iff_ne_zero.mp ?_;exact gcd_pos_of_pos_right (v 0) hL)]
      repeat rw [← mul_div_assoc', ← mul_sub]
      simp only [_root_.mul_eq_zero, Rat.natCast_eq_zero]
      right; right
      rw [← mul_div_assoc']
      nth_rw 1 [← mul_one T_val]
      rw [← mul_sub]
      simp only [_root_.mul_eq_zero, Rat.natCast_eq_zero]
      right
      set curr :ℚ := ↑g0 * ↑N0 with h
      have : curr / curr = 1 := by
        have currpos:curr≠0:=by
          simp [h]
          push_neg
          split_ands
          · have : g0 > 0 := by exact gcd_pos_of_pos_right (v 0) hL
            exact Nat.ne_zero_of_lt this
          · omega
        exact (div_eq_one_iff_eq currpos).mpr h
      rw [this]
      exact Lean.Grind.IntModule.sub_self 1

    · simp
      rw [← exact_D2, ←  exact_div0]
      simp[mul_assoc,← mul_sub,mul_dvd_mul_iff_left (show (g0 :ℝ)≠0 by simp;refine Nat.pos_iff_ne_zero.mp ?_;exact gcd_pos_of_pos_right (v 0) hL)]
      repeat rw [← mul_div_assoc', ← mul_sub]
      simp only [_root_.mul_eq_zero, Rat.natCast_eq_zero]
      right; right
      rw [← mul_div_assoc']
      nth_rw 1 [← mul_one T_val]
      rw [← mul_sub]
      simp only [_root_.mul_eq_zero, Rat.natCast_eq_zero]
      right
      set curr :ℚ := ↑g0 * ↑N0 with h
      have : curr / curr = 1 := by
        have currpos:curr≠0:=by
          simp [h]
          push_neg
          split_ands
          · have : g0 > 0 := by exact gcd_pos_of_pos_right (v 0) hL
            exact Nat.ne_zero_of_lt this
          · omega
        exact (div_eq_one_iff_eq currpos).mpr h
      rw [this]
      exact Lean.Grind.IntModule.sub_self 1

  constructor
  · rw [Set.mem_setOf_eq]
    constructor
    · norm_cast
      rw [← T_val_eq]
      norm_cast at T_pos
    · constructor
      · norm_cast
        rw [← T_val_eq]
        norm_cast at T_val_sol
        exact T_val_sol 0
      · constructor
        · norm_cast
          rw [← T_val_eq]
          norm_cast at T_val_sol
          exact T_val_sol 1
        · norm_cast
          rw [← T_val_eq]
          norm_cast at T_val_sol
          exact T_val_sol 2

  · intro t ht  -- 假设 t ∈ S，即 t > 0 且满足同余条件
    rcases ht with ⟨tpos, ht0, ht1, ht2⟩
    -- 将 t 表示为最简分数形式 m/d（分子分母互质）
    have t_rat : t = (t.num : ℚ) / t.den := by exact Eq.symm (Rat.num_div_den t)
    set m := t.num.natAbs with hm
    set d := t.den with hd
    have t_num_pos : 0 < t.num := by
      exact Rat.num_pos.mpr tpos
    have hm_eq : (m : ℤ) = t.num := by
      rw [hm, Int.natAbs_of_nonneg]
      exact le_of_lt t_num_pos
    have d_pos : d > 0 := by
      rw [hd]
      exact t.den_pos
    have gcd_m_d : Nat.gcd m d = 1 := by
      exact t.reduced

    -- 根据同余条件推导 D_i * t = k_i * N_i
    have eq0 : ∃ k0 : ℚ, (D0 * t) = (k0) * N0 := by
      have ht0' : (L:ℚ)∣(v 0) * t := by exact EuclideanDomain.mod_eq_zero.mp ht0
      obtain⟨k0',ht0'⟩:=ht0'
      have d0' : v 0 = g0 * D0 := by exact id (Eq.symm exact_D0)
      have d0'':(v 0 : ℚ)=g0 * D0:=by norm_cast
      have n0' : L = g0 * N0 := by exact id (Eq.symm exact_div0)
      have n0'' : (L:ℚ)=g0*N0:=by norm_cast
      have g1': g0 > 0 := by exact gcd_pos_of_pos_right (v 0) hL
      have g2': g0 ≠ 0 := by exact Nat.ne_zero_of_lt g1'
      rw [d0'',n0'',mul_assoc,mul_assoc] at ht0'
      field_simp at ht0'
      cases ht0'
      · use k0'
        linarith
      · contradiction

    have eq1 : ∃ k1 : ℚ, D1 * t = (k1) * N1 := by
          have ht1' : (L:ℚ)∣(v 1) * t := by exact EuclideanDomain.mod_eq_zero.mp ht1
          obtain⟨k1',ht1'⟩:=ht1'
          have d1' : v 1 = g1 * D1 := by exact id (Eq.symm exact_D1)
          have d1'':(v 1 : ℚ)=g1 * D1:=by norm_cast
          have n1' : L = g1 * N1 := by exact id (Eq.symm exact_div1)
          have n1'' : (L:ℚ)=g1*N1:=by norm_cast
          have g1pos: g1 > 0 := by exact gcd_pos_of_pos_right (v 1) hL
          have g1nz: g1 ≠ 0 := by exact Nat.ne_zero_of_lt g1pos
          rw [d1'',n1'',mul_assoc,mul_assoc] at ht1'
          field_simp at ht1'
          cases ht1'
          · use k1'
            linarith
          · contradiction

    have eq2 : ∃ k2 : ℚ, D2 * t = (k2) * N2 := by
      have ht2' : (L:ℚ)∣(v 2) * t := by exact EuclideanDomain.mod_eq_zero.mp ht2
      obtain⟨k2',ht2'⟩:=ht2'
      have d2' : v 2 = g2 * D2 := by exact id (Eq.symm exact_D2)
      have d2'':(v 2 : ℚ)=g2 * D2:=by norm_cast
      have n2' : L = g2 * N2 := by exact id (Eq.symm exact_div2)
      have n2'' : (L:ℚ)=g2*N2:=by norm_cast
      have g2pos: g2 > 0 := by exact gcd_pos_of_pos_right (v 2) hL
      have g2nz: g2 ≠ 0 := by exact Nat.ne_zero_of_lt g2pos
      rw [d2'',n2'',mul_assoc,mul_assoc] at ht2'
      field_simp at ht2'
      cases ht2'
      · use k2'
        linarith
      · contradiction

    have hd : (↑d * (↑d:ℚ)⁻¹) = 1 := by
      have : (d:ℚ)≠0:=by norm_cast;exact t.den_nz
      exact Rat.mul_inv_cancel (↑d) this
    -- 代入分数形式并转为整数等式
    rw [t_rat, ← hm_eq] at eq0 eq1 eq2
    norm_cast at eq0 eq1 eq2
    obtain⟨k0,eq0⟩:=eq0
    obtain⟨k1,eq1⟩:=eq1
    obtain⟨k2,eq2⟩:=eq2
    have eq0_int : (D0 ) * m = (k0 * N0) * d := by
      have := congr_arg (fun x : ℚ => (x * d)) eq0
      simp only [mul_div_cancel, ne_eq, Nat.cast_eq_zero, d_pos.ne', not_false_iff] at this
      rw [mul_comm _ (d:ℚ)] at this
      norm_cast at this
      rw [← this]
      simp
      ring_nf
      rw [mul_assoc,hd]
      simp

    have eq1_int : (D1 ) * m = (k1 * N1) * d := by
      have := congr_arg (fun x : ℚ => (x * d)) eq1
      simp only [mul_div_cancel, ne_eq, Nat.cast_eq_zero, d_pos.ne', not_false_iff] at this
      rw [mul_comm _ (d:ℚ)] at this
      norm_cast at this
      rw [← this]
      simp
      ring_nf
      rw [mul_assoc,hd]
      simp

    have eq2_int : (D2 ) * m = (k2 * N2) * d := by
      have := congr_arg (fun x : ℚ => (x * d)) eq2
      simp only [mul_div_cancel, ne_eq, Nat.cast_eq_zero, d_pos.ne', not_false_iff] at this
      rw [mul_comm _ (d:ℚ)] at this
      norm_cast at this
      rw [← this]
      simp
      ring_nf
      rw [mul_assoc,hd]
      simp

    have d_pos : d≥1:=by exact d_pos
    -- 证明 d 是 D0, D1, D2 的公约数
    have d_dvd_D0 :(d : ℚ) ∣ D0 := by
      --对d = 1 和 d > 1分类
      rcases lt_or_eq_of_le d_pos with hlt | heq
      · by_contra not
        have not' : ¬ (d:ℕ)∣m:=by
          by_contra h
          have : Nat.gcd m d = d := by exact gcd_eq_right h
          have gcd_m_d':Nat.gcd m d > 1:=by exact Nat.lt_of_lt_of_eq hlt (id (Eq.symm this))
          rw [gcd_m_d] at gcd_m_d'
          contradiction
        have not1 : ¬ (d:ℚ)∣m:=by sorry
        have not'' : ¬ (d:ℚ)∣(D0*m):=by

          sorry
        have yes : (d:ℚ)∣(D0*m):=by exact Dvd.intro_left (k0 * ↑N0) (id (Eq.symm eq0_int))
        contradiction
      · simp [heq]
        intro hd
        linarith



    have d_dvd_D1 : (d : ℚ) ∣ D1 := by
      sorry--同上
    have d_dvd_D2 : (d : ℚ) ∣ D2 := by
      sorry--同上

    set gcdD := Nat.gcd (Nat.gcd D0 D1) D2
    have d_dvd_gcdD_nat : d ∣ gcdD := by
      simp [gcdD]
      have m1 : (d:ℚ)∣Nat.gcd D0 D1:=by
        simp
        intro hd
        rw [hd] at d_dvd_D0 d_dvd_D1
        simp at d_dvd_D0 d_dvd_D1
        omega
      set d01 := Nat.gcd D0 D1 with curr
      refine Nat.dvd_gcd ?_ ?_
      · sorry --接下来这三个一样都是把Q上的整除化为N上
      · sorry

    -- 证明 m 是 N0, N1, N2 的公倍数
    have N0_dvd_m : N0 ∣ m := by
      have d_dvd_D0_nat : (d:ℕ) ∣ D0 := by

        sorry
      rcases d_dvd_D0_nat with ⟨d0', hd0'⟩
      rw [hd0'] at eq0_int
      norm_cast at eq0_int
      rw [mul_assoc] at eq0_int
      have gcd_N0_D0 := coprime0
      -- rw [← hd0'] at eq0_int
      push_cast at eq0_int
      apply_fun (· / (d:ℚ)) at eq0_int
      field_simp at eq0_int
      have gcd_N0_d0' : Nat.gcd N0 d0' = 1 :=by
        rw [hd0'] at gcd_N0_D0
        exact Coprime.coprime_mul_left_right gcd_N0_D0
      --反证法和d_dvd_D0差不多
      by_contra not
      push_neg at not
      have yes : (N0:ℚ) ∣ (d0'*m):=by exact Dvd.intro_left k0 (id (Eq.symm eq0_int))
      have yes' : (N0) ∣ (d0'*m):=by sorry
      have not' : ¬ N0 ∣ d0' := by sorry
      have not'' : ¬ N0 ∣ (d0'*m):=by sorry
      contradiction
    -- 同理处理 N1 和 N2
    have N1_dvd_m : N1 ∣ m := by sorry--EZ

    have N2_dvd_m : N2 ∣ m := by sorry--EZ


    -- 计算最小公倍数和最大公约数
    set lcmN := Nat.lcm (Nat.lcm N0 N1) N2
    have m_dvd_lcmN_nat : lcmN ∣ m := by
      simp [lcmN]
      have m1 : Nat.lcm N0 N1 ∣ m := by exact Nat.lcm_dvd N0_dvd_m N1_dvd_m
      exact Nat.lcm_dvd m1 N2_dvd_m
    have m_ge_lcmN : m ≥ lcmN :=
      Nat.le_of_dvd (Nat.pos_of_ne_zero (by linarith))
        (by exact m_dvd_lcmN_nat)

    -- 获取分母的最大公约数并证明 d ≤ gcdD
    have gcdD_pos : gcdD > 0 := by exact gcd_pos_of_pos_right (D0.gcd D1) D2_pos
    have d_le_gcdD : d ≤ gcdD :=
      Nat.le_of_dvd gcdD_pos d_dvd_gcdD_nat
    have lcmN_pos : lcmN > 0 := by
      simp [lcmN]
      split_ands
      all_goals omega

    -- 证明 t ≥ T_val
    rw [t_rat]  -- T_val = lcmN / gcdD
    rw [← hm_eq]

    have : (m : ℚ) / d ≥ (lcmN : ℚ) / (gcdD : ℚ) := by
      have m1 : (m:ℚ) ≥ lcmN:=by exact cast_le.mpr m_ge_lcmN
      have m2 : (d:ℚ) ≤ gcdD:=by exact cast_le.mpr d_le_gcdD
      have md1:(d:ℕ)≠0:=by exact t.den_nz
      have md2:(d:ℚ)≠0:=by exact cast_ne_zero.mpr md1
      have md3:(d:ℚ)≥0:=by exact cast_nonneg' d
      have md4:(d:ℚ)>0:=by exact cast_pos'.mpr d_pos
      have mD1:(gcdD:ℕ)≠0:=by exact Nat.ne_zero_of_lt gcdD_pos
      have mD2:(gcdD:ℚ)≠0:=by exact cast_ne_zero.mpr mD1
      have mD3:(gcdD:ℚ)≥0:=by exact cast_nonneg' gcdD
      have m3 : (gcdD:ℚ)⁻¹≤(d:ℚ)⁻¹:=by
        field_simp
        exact one_div_le_one_div_of_le md4 m2
      have m4 : (d:ℚ)⁻¹≥(gcdD:ℚ)⁻¹:=by exact m3
      have mN1:(lcmN:ℚ)≥0:=by exact cast_nonneg' lcmN
      ring_nf
      simp
      apply mul_le_mul (by exact m1) (by exact m3) (by exact Rat.inv_nonneg mD3) (by exact cast_nonneg' m)
    exact this
