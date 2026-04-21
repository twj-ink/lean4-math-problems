import Mathlib
set_option maxHeartbeats 500000
set_option maxRecDepth 500000
open Nat
def n_w (M : ℕ) : ℕ := (10^(M + 1) - 9 * M - 10) / 9
def digit_sum : ℕ → ℕ
  | 0     => 0
  | n + 1 =>
    let m := n + 1
    (m % 10) + digit_sum (m / 10)

theorem sum_mod_9_eq_0 (M : ℕ) (hM : 1 ≤ M) :
      digit_sum (n_w M) % 9 = 0 := by

-- (n_w:ℕ → ℕ) (hn_w:(10^(M + 1) - 9 * M - 10) / 9)
  have h_mod (n : ℕ) : digit_sum n % 9 = n % 9 := by --通过证明 n 的各位数字之和与 n 关于 9 同余
    refine Nat.strong_induction_on n ?_
    intro k ih
    cases k with
    | zero => simp [digit_sum]
    | succ k₀ =>
      set d : ℕ := (k₀ + 1) % 10 with hd  -- k_0 + 1 的个位数字是 d
      set q : ℕ := (k₀ + 1) / 10 with hq  -- 去掉个位前面的部分是 q
      have hsplit : k₀ + 1 = d + 10 * q := by
        simpa [hd, hq] using (Nat.mod_add_div (k₀ + 1) 10).symm --展开并代入
      have hds : digit_sum (k₀ + 1) = d + digit_sum q := by     --按照定义展开
        rw [digit_sum, hd, hq]
      calc  --化归
        digit_sum (k₀ + 1) % 9
          = (d + digit_sum q) % 9 := by rw [hds]
        _ = ((d % 9) + (digit_sum q % 9)) % 9 := by rw [Nat.add_mod]
        _ = ((d % 9) + (q % 9)) % 9 := by
          rw [ih q (Nat.div_lt_self (Nat.succ_pos _) (by decide))]
        _ = (d + 10 * q) % 9 := by
          rw [← Nat.add_mod]
          have : 10 * q % 9 = q % 9 := by
            rw [Nat.mul_mod]
            norm_num
          have h : 10 * q % 9 = q % 9 := by
            rw [Nat.mul_mod]
            norm_num
          have hdq : d + 10 * q = d + q + 9 * q := by ring
          rw [hdq]
          norm_num
        _ = (k₀ + 1) % 9 := by
          rw [hsplit]
  induction M,hM using Nat.le_induction with
  | base =>
    have : n_w 1 = (10^(1 + 1) - 9 * 1 - 10) / 9 := rfl
    rw [this]
    norm_num  --化简
    have : digit_sum 9 = 9 := by
      rw [digit_sum]
      norm_num  --反复递归计算到 d_s 0 = 0
      simp [digit_sum]  --利用定义得到结果
    rw [this] --转换回 d_s 9 % 9 = 0
  | succ k hk ih =>
    have h1 : n_w (k + 1) = 10 * n_w k + 9 * k + 9 := --尝试将 n_w (k + 1) 化归到 n_w (k) 的形式
      calc
      n_w (k + 1) = (10 ^ (k + 2) - 9 * (k + 1) - 10) / 9 := by rw [n_w]
      _ = (10 * 10 ^ (k + 1) - (9 * k + 9) - 10) / 9 := by ring_nf
      _ = (10 * 10 ^ (k + 1) - 9 * k - 9 - 10) / 9 := by
        have : 10 * 10 ^ (k + 1) - (9 * k + 9) - 10 = 10 * 10 ^ (k + 1) - 9 * k - 9 - 10 := by simp only [Nat.sub_sub, Nat.add_assoc]
        rw [this]
      _ = (10 * (10 ^ (k + 1) - 9 * k - 10) + 81 * k + 81) / 9 := by
        rcongr
        have r:∀ k≥1,10 ^ (k + 1) - 9 * k ≥ 10:=by
          apply Nat.le_induction
          {
            simp
          }
          {
            intro i hi hbase
            have goal_expr : 10^((i + 1) + 1) - 9 * (i + 1) = 10 * 10^(i + 1) - 9 * i - 9 := by omega
            have ih_expr : 10^(i + 1) ≥ 10 + 9 * i := by omega
            calc
              10^((i + 1) + 1) - 9 * (i + 1) = 10 * 10^(i + 1) - 9 * i - 9 := by rw [goal_expr]
              _ ≥ 10 * (10 + 9 * i) - 9 * i - 9 := by gcongr
              _ = 100 + 90 * i - 9 * i - 9 := by ring_nf
              _ = 91 + 81 * i := by omega
              _ ≥ 10 := by
                have : i ≥ 1 := hi
                linarith
          }
        have r':10 ^ (k + 1) - 9 * k ≥ 10:=by exact r k hk
        omega
      _ = 10 * n_w k + 9 * k + 9 := by
        refine Nat.div_eq_of_eq_mul_right (by trivial) ?_
        unfold n_w
        nth_rw 2 [add_assoc]
        rw [mul_add,mul_add,← add_assoc]
        nth_rw 2 [← mul_assoc]
        simp
        rw [← mul_assoc,mul_right_comm]
        set curr:=10 ^ (k + 1) - 9 * k - 10 with hcurr
        have heq:curr/9 % 9 = 0:=by
          rw [hcurr]
          unfold n_w at ih
          have:digit_sum ((10 ^ (k + 1) - 9 * k - 10) / 9) % 9 = (10 ^ (k + 1) - 9 * k - 10) / 9 % 9:=by apply h_mod ((10 ^ (k + 1) - 9 * k - 10) / 9)
          rw [← this]
          exact ih
        have heq1:∀ k≥1,(10 ^ (k + 1) - 9 * k - 10) % 9=0:=by
          -- have:(10 ^ (k + 1) - 9 * k - 10) % 9=(10 ^ (k + 1)%9 - 9 * k%9 - 10%9) % 9:=by
          --   refine (ZMod.natCast_eq_natCast_iff' (10 ^ (k + 1) - 9 * k - 10) (10 ^ (k + 1) % 9 - 9 * k % 9 - 10 % 9) 9).mp ?_
          --   apply?
          apply Nat.le_induction
          {
            omega
          }
          {
            intro k hk hk'
            rw [pow_add,mul_add,pow_one,mul_one]
                        -- 简化表达式：10^(k+1)*10 = 10^(k+2) 且 9*k+9 = 9*(k+1)
            rw [show 10 ^ (k + 1) * 10 = 10 ^ (k + 2) by ring_nf]
            rw [show 9 * k + 9 = 9 * (k + 1) by ring]

            -- 定义辅助函数 A(n) = 10^(n+1) - 9*n - 10
            set A : ℕ → ℕ := fun n ↦ 10^(n+1) - 9*n - 10 with hA

            -- 验证递推关系: A(k+1) = 10 * A(k) + 81*(k+1)
            have rel : A (k + 1) = 10 * A k + 81 * (k + 1) := by
              rw [hA]
              simp
              have:10 * (10 ^ (k + 1) - 9 * k - 10) + 81 * (k + 1)=10 ^ (k + 1 + 1) - 9 * (k + 1) - 10:=by
                calc
                  10 * (10^(k + 1) - 9 * k - 10) + 81 * (k + 1)
                  = 10 * 10^(k + 1) - 10 * (9 * k) - 10 * 10 + 81 * (k + 1) := by ring_nf;omega
                _ = 10^(k + 2) - 90 * k - 100 + 81 * k + 81 := by
                      rw [Nat.pow_succ, show k + 2 = (k + 1) + 1 by rfl, Nat.pow_succ]
                      ring_nf
                _ = 10^(k + 2) - 9 * k - 19 := by
                  have helper:∀ k≥1,10 ^ (k + 2) - 90 * k≥100:=by
                    apply Nat.le_induction
                    {
                      simp
                    }
                    {
                      intro i hi hbase
                      have goal_expr : 10^((i + 1) + 2) - 90 * (i + 1) = 10 * 10^(i + 2) - 90 * i - 90 := by
                        rw [add_right_comm,pow_add,mul_add,mul_one]
                        simp
                        omega
                      have ih_expr : 10^(i + 2) ≥ 100 + 90 * i := by
                        omega
                      calc
                        10^((i + 1) + 2) - 90 * (i + 1) = 10 * 10^(i + 2) - 90 * i - 90 := by rw [goal_expr]
                        _ ≥ 10 * (100 + 90 * i) - 90 * i - 90 := by gcongr
                        _ = 1000 + 900 * i - 90 * i - 90 := by ring_nf
                        _ = 910 + 810 * i := by omega
                        _ ≥ 100 := by
                          have : i ≥ 1 := hi
                          linarith
                    }
                  have helper':∀ k≥1,10 ^ (k + 2) - 90 * k-100≥0:=by exact fun k a ↦ le_sub_of_add_le (helper k a)
                  have helper'':10 ^ (k + 2) - 90 * k-100≥0:=by exact helper' k hk
                  have t1:10 ^ (k + 2) - 90 * k - 100 + 81 * k + 81=10 ^ (k + 2) - 90 * k + 81 * k - 100 + 81:=by
                    refine Nat.add_left_inj.mpr ?_
                    exact Eq.symm (Nat.sub_add_comm (helper k hk))
                  have t2:10 ^ (k + 2) - 90 * k + 81 * k - 100 + 81=10 ^ (k + 2) - (90 * k - 81 * k) - 19:=by
                    omega
                  have t3:10 ^ (k + 2) - (90 * k - 81 * k) - 19=10 ^ (k + 2) - (9* k) - 19:=by
                    omega
                  rw [t1,t2,t3]
                _ = 10^(k + 2) - 9 * (k + 1) - 10 := by
                      rw [show 9 * (k + 1) = 9 * k + 9 by ring]
                      omega
              exact id (Eq.symm this)


            -- 由已知条件 hk' 得 A(k) 被 9 整除
            have dvd_A : 9 ∣ A k := Nat.dvd_of_mod_eq_zero hk'

            -- 81*(k+1) 被 9 整除 (因 81 = 9*9)
            have dvd_81 : 9 ∣ 81 * (k + 1) :=
              Dvd.dvd.mul_right (by use 9; ring) (k + 1)

            -- 9 整除 10 * A(k) (因 9 ∣ A(k))
            have dvd_10A : 9 ∣ 10 * A k :=
              dvd_mul_of_dvd_right dvd_A 10

            -- 9 整除整个表达式: 10 * A(k) + 81*(k+1)
            have dvd_sum : 9 ∣ 10 * A k + 81 * (k + 1) :=
              dvd_add dvd_10A dvd_81

            -- 因此 A(k+1) 被 9 整除，其模 9 为 0
            rw [← rel,hA] at dvd_sum
            simp at dvd_sum
            exact dvd_iff_mod_eq_zero.mp dvd_sum
          }

        have heq2:curr%9=0:=by exact heq1 k hk
        have heq3:9*(curr/9)=curr:=by
          refine Nat.mul_div_cancel' ?_
          exact dvd_of_mod_eq_zero (heq1 k hk)
        rw [heq3]
        omega

    rw [h1] --现在我们只需要计算 digit_sum (10 * n_w k + 9 * k + 9) 即可
    rw [h_mod]  --只需要解决 digit_sum (10 * n_w (k)) 是 9 的倍数即可
    have h3 : 10 * n_w k = 9 * n_w k + n_w k := by ring
    rw [h3] --利用 h3 把原式拆成包含 9 的倍数的形式
    rw [add_assoc]  --结合律 让所有含有系数 9 的项单独拎出来
    rw [Nat.add_right_comm] --提前面方便计算
    rw [← add_assoc]  --拆括号
    rw [Nat.add_mod]  --利用同余的加法性质进行拆分，消去所有系数 9 的项
    norm_num  --计算化简到 n_w k % 9 = 0
    rw [← h_mod]  --利用 h_mod 回归到归纳里
    exact ih  --验证归纳
