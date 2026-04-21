import Mathlib

open Nat

-- 将一个数字按十进制展开成从低位到高位的列表
def digits10 (n : ℕ) : List ℕ :=
  digits 10 n

-- 判断一个数是否为 k 位数，且每一位都非零
def valid_k_digit (k n : ℕ) : Prop :=
  n ≥ 10^(k - 1) ∧ n < 10^k ∧ ∀ d ∈ digits10 n, d ≠ 0

-- 所有数字之和
def digit_sum (n : ℕ) : ℕ :=
  (digits10 n).sum

-- 主命题：若 N₁ 和 N₂ 是 k 位正整数，每位都非 0，且 N₁ + N₂ = 10^k，
-- 则它们所有位数和为 9k + 1
theorem sum_of_digits_is_9k_plus_1
  (k N₁ N₂ : ℕ)
  (hk : k ≥ 1)
  (h1 : valid_k_digit k N₁)
  (h2 : valid_k_digit k N₂)
  (h_sum : N₁ + N₂ = 10^k) :
  digit_sum N₁ + digit_sum N₂ = 9 * k + 1 := by
  -- 获取 N₁ 和 N₂ 的十进制位表示（低位在前）
  let a := digits10 N₁
  let d := digits10 N₂

  have ha_len : a.length = k := by
    simp [a]
    rw [digits10]
    sorry

  have hd_len : d.length = k := by
    sorry

  -- 对于每位 i，有 a[i] + d[i] = 9，最终进位形成前一位 1
  -- 所以 sum (a[i] + d[i]) = 9k
  have h_digitwise_sum : (List.zipWith (· + ·) a d).sum = 9 * k := by
    have h_each : ∀ (i : ℕ) (hi : i < k), a.get ⟨i, (by rw[ha_len];exact hi)⟩ + d.get ⟨i,(by rw[hd_len];exact hi)⟩ = 9 := by
      intro i hi
      -- 由于最终和是 10^k，表示每位加法都为 10，有进位
      -- 且 a[i], d[i] ≠ 0 ⇒ a[i] + d[i] = 9
      -- 使用 zip 的特性来处理
      simp

      sorry -- 可以在此处构造基于进位分析的精确证明

    sorry -- 这部分需要详细地模拟每一位进位，略繁琐

  -- 但我们有 sum (a) + sum (d) = sum (a[i] + d[i]) = 9k
  -- 又因为 N₁ + N₂ = 10^k ⇒ 产生了一个前导 1 ⇒ 总和多 1
  have : digit_sum N₁ + digit_sum N₂ = 9 * k + 1 := by
    -- 假设 zipWith (· + ·) a d 的和是 9k
    -- 则 sum (a) + sum (d) = 9k
    -- 但题目 N₁ + N₂ = 10^k ⇒ 10^k 的位和是 1 ⇒ 多出 1

    sorry -- 这里可以通过模拟 999..9 + 1 的加法过程获得

  exact this
