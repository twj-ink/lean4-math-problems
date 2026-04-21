import Mathlib
set_option maxRecDepth 500000
set_option maxHeartbeats 500000

/-
我们要证明：

如果 d1, d2, d3, d4, d5 ∈ ℕ 且满足
  1. d1 ≠ 0
  2. 9 ∣ (10000*d1 + 1000*d2 + 100*d3 + 10*d4 + d5)
  3. 11 ∣ (10000*d1 + 1000*d2 + 100*d3 + 10*d4 + d5)
  4. 10*d2 + d4 = 26
  5. 9 ∣ (10*d4 + d5)
  6. 9 ∣ (10*d1 + d2)

那么唯一的解是 d1 = 7, d2 = 2, d3 = 9, d4 = 6, d5 = 3，于是
  10000*d1 + 1000*d2 + 100*d3 + 10*d4 + d5 = 72963.
-/

theorem unique_solution
  (d1 d2 d3 d4 d5 : ℕ) (p1 : d1 < 10) (p2 : d2 < 10) (p3 : d3 < 10) (p4 : d4 < 10) (p5 : d5 < 10)
  (h0 : d1 ≠ 0)
  (h1 : (10000*d1 + 1000*d2 + 100*d3 + 10*d4 + d5) % 9 = 0)
  (h2 : (10000*d1 + 1000*d2 + 100*d3 + 10*d4 + d5) % 11 = 0)
  (h3 : 10*d2 + d4 = 26)
  (h4 : 9 ∣ (10*d4 + d5))
  (h5 : 9 ∣ (10*d1 + d2)) :
  10000*d1 + 1000*d2 + 100*d3 + 10*d4 + d5 = 72963 := by
  have d2_eq_2_d4_eq_6 : d2 = 2 ∧ d4 = 6 := by
    interval_cases d2
    interval_cases d4
    all_goals omega
  obtain ⟨d2_eq,d4_eq⟩ := d2_eq_2_d4_eq_6
  rw [d4_eq] at h4
  have cong_d5_mod9 : 60 + d5 ≡ 0 [MOD 9] := by exact Nat.ModEq.symm (Dvd.dvd.zero_modEq_nat h4)
  -- 60 ≡ 6 (mod 9)，因此 d5 ≡ 3 (mod 9)。
  have d5_mod9 : d5 % 9 = 3 := by
    have : 60 % 9 = 6 := by norm_num
    omega

  have d5_eq : d5 = 3 := by
    have lb : 0 ≤ d5 := Nat.zero_le _
    have ub : d5 < 9 := by omega
    interval_cases d5
    all_goals omega
  rw [d2_eq] at h5

  have cong_d1_mod9 : 10 * d1 ≡ 7 [MOD 9] := by
    -- h5 : 9 ∣ (10 * d1 + 2) says (10*d1 + 2) ≡ 0 [MOD 9].
    have h': (10 * d1 + 2) ≡ 0 [MOD 9] := by
      simpa [Nat.modEq_zero_iff_dvd] using h5
    -- From (10*d1 + 2) ≡ 0 [MOD 9], subtracting 9 ≡ 0 [MOD 9] gives 10*d1 - 7 ≡ 0 [MOD 9].
    have : (10 * d1 - 7) = (10 * d1 + 2) - 9 := by simp
    -- Since 9 ≡ 0 [MOD 9], we get (10*d1 - 7) ≡ 0 [MOD 9], i.e. 10*d1 ≡ 7 [MOD 9].
    exact Nat.ModEq.add_right_cancel' 2 h'

  have d1_eq : d1 = 7 := by
    have : 2 % 9 = 2 := by norm_num
    have : d1 % 9 = 7 := by
      have mod10_7 : 10 % 9 = 1 := by norm_num
      have : (10 * d1) % 9 = (1 * (d1 % 9)) % 9 := by rw [Nat.mul_mod, mod10_7]
      have : (10 * d1) % 9 = 7 := by rw [cong_d1_mod9]
      omega
    --rw [mod10_7] at cong_d1_mod9
    -- exact cong_d1_mod9
    -- 0 < d1 < 9 推出 d1=7
    have lb : 0 < d1 := by
      have : 0 < d1 := by
        -- d1 ≠ 0，且 d1 ∈ ℕ
        omega
      exact this
    have ub : d1 < 9 := by omega
    interval_cases d1
    all_goals omega

  -- 至此已经得出 d1 = 7, d2 = 2, d4 = 6, d5 = 3.
  -- 现在再用 h2 (11 ∣ N) 来解 d3：
  -- 11 ∣ (10000*7 + 1000*2 + 100*d3 + 10*6 + 3) = 72063 + 100*d3.
  have N_no_d3 : 10000*d1 + 1000*d2 + 100*d3 + 10*d4 + d5
    = 72063 + 100*d3 := by
    omega

  have h_mod11 : (72063 + 100*d3) ≡ 0 [MOD 11] := by
    exact
      Nat.ModEq.symm (Nat.ModEq.trans (id (Eq.symm h2)) (congrFun (congrArg HMod.hMod N_no_d3) 11))

  -- 72063 % 11 = 2
  have r72063 : 72063 % 11 = 2 := by norm_num

  have heq: (72063 + 100*d3) % 11 = (2 + (100 % 11) * (d3 % 11)) % 11 := by
    rw [Nat.add_mod, r72063]
    ring
    have mod100_11 : 100 % 11 = 1 := by norm_num
    simp only [Nat.mul_mod]



  -- 100 % 11 = 1
  have r100 : 100 % 11 = 1 := by norm_num

  have mod11_eq : (72063 + 100*d3) % 11 = (2 + 1 * (d3 % 11)) % 11 := by exact heq
  have : (2 + 1 * (d3 % 11)) % 11 = 0 := by sorry
  -- 故 d3 % 11 = 9。且 0 ≤ d3 < 11 ⇒ d3 = 9。
  have d3_eq : d3 = 9 := by
    have : d3 % 11 = 9 := by sorry
    have lb3 : 0 ≤ d3 := Nat.zero_le _
    have ub3 : d3 < 11 := by sorry
    interval_cases d3
    all_goals omega


  -- 最后把所有 d1..d5 带入计算
  calc
    10000*d1 + 1000*d2 + 100*d3 + 10*d4 + d5
      = 10000*7 + 1000*2 + 100*9 + 10*6 + 3 := by simp [d1_eq, d2_eq, d3_eq, d4_eq, d5_eq]
    _ = 70000 + 2000 + 900 + 60 + 3 := by norm_num
    _ = 72963 := by norm_num
