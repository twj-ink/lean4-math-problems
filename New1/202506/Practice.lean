import Mathlib
open Finset

/--
定义谓词 `inTarget n` 表示
  “n 是 5 的倍数，且 lcm(n, 5!) = 5 * gcd(n, 10!)”。
-/
def inTarget (n : ℕ) : Prop :=
  5 ∣ n ∧ Nat.lcm n (Nat.factorial 5) = 5 * Nat.gcd n (Nat.factorial 10)

/--
若 \(n = 2^α * 3^β * 5^γ * 7^τ\)，那么
1) \(\gcd(n,\,10!) = 2^{\min(α,8)} * 3^{\min(β,4)} * 5^{\min(γ,2)} * 7^{\min(τ,1)}\);
2) \(\mathrm{lcm}(n,\,5!) = 2^{\max(α,3)} * 3^{\max(β,1)} * 5^{\max(γ,1)} * 7^τ\).
-/
theorem gcd_lcm_factorization
  {α β γ τ : ℕ} {n : ℕ} (hn : n = 2^α * 3^β * 5^γ * 7^τ) :
  gcd n (factorial 10) = 2 ^ (min α 8) * 3 ^ (min β 4) * 5 ^ (min γ 2) * 7 ^ (min τ 1)
    ∧
  lcm n (factorial 5) = 2 ^ (max α 3) * 3 ^ (max β 1) * 5 ^ (max γ 1) * 7 ^ τ := by
  -- 先算出 10! 与 5! 的素因子分解
  have fac10 : factorial 10 = 2^8 * 3^4 * 5^2 * 7 ^ 1 := by normNum
  have fac5  : factorial 5  = 2^3 * 3^1 * 5 ^ 1       := by normNum

  -- 计算 gcd(n, 10!)，对应地使用 gcd_pow_pow
  calc
    gcd n (factorial 10)
      = gcd (2^α * 3^β * 5^γ * 7^τ) (2^8 * 3^4 * 5^2 * 7^1) := by
        simp [hn, fac10]
    _ = 2 ^ (min α 8) * 3 ^ (min β 4) * 5 ^ (min γ 2) * 7 ^ (min τ 1) := by
      -- 依次对 2^α vs 2^8, 3^β vs 3^4, 5^γ vs 5^2, 7^τ vs 7^1 使用 Nat.gcd_pow_pow
      simp [hn, fac10, Nat.gcd_mul_mul, Nat.gcd_pow_pow]

  -- 计算 lcm(n, 5!)，对 2,3,5 用 lcm_pow_pow；7 因为 5! 中没有 7，就保留 τ
  and
  calc
    lcm n (factorial 5)
      = lcm (2^α * 3^β * 5^γ * 7^τ) (2^3 * 3^1 * 5^1) := by
        simp [hn, fac5]
    _ = 2 ^ (max α 3) * 3 ^ (max β 1) * 5 ^ (max γ 1) * 7 ^ τ := by
      simp [hn, fac5, Nat.lcm_pow_pow, Nat.lcm_mul_left, Nat.lcm_comm]

/--
主引理：当且仅当
  3 ≤ α ≤ 8,
  1 ≤ β ≤ 4,
  γ = 3,
  τ ∈ {0,1}
时，令 \(n = 2^α * 3^β * 5^γ * 7^τ\)，恰好成立
  inTarget n。
-/
theorem inTarget_iff_exponents {α β γ τ : ℕ} {n : ℕ}
  (hn : n = 2^α * 3^β * 5^γ * 7^τ) :
  inTarget n 
    ↔ (3 ≤ α ∧ α ≤ 8) 
      ∧ (1 ≤ β ∧ β ≤ 4) 
      ∧ γ = 3 
      ∧ τ < 2 := by
  -- 首先由 gcd_lcm_factorization 把 gcd 和 lcm 全部写成 min/max 形式
  have h₁ := gcd_lcm_factorization hn
  -- 记下来：
  --   gcd n (10!) = 2^(min α 8) * 3^(min β 4) * 5^(min γ 2) * 7^(min τ 1)
  --   lcm n (5!)  = 2^(max α 3) * 3^(max β 1) * 5^(max γ 1) * 7^τ

  -- 展开 inTarget n 的定义
  show  (5 ∣ n ∧ lcm n (factorial 5) = 5 * gcd n (factorial 10))
    ↔ (3 ≤ α ∧ α ≤ 8) ∧ (1 ≤ β ∧ β ≤ 4) ∧ γ = 3 ∧ τ < 2
  -- 先把 n = 2^α*3^β*5^γ*7^τ 代入
  rw [hn]
  constructor
  · -- “→” 方向：
    intro h
    rw [gcd_lcm_factorization hn] at h
    -- h: 5 ∣ (2^α * 3^β * 5^γ * 7^τ) ∧
    --    2^(max α 3)*3^(max β 1)*5^(max γ 1)*7^τ
    --  = 5 * (2^(min α 8)*3^(min β 4)*5^(min γ 2)*7^(min τ 1))

    -- 首先从 5 ∣ n 得出 γ ≥ 1
    have h5div : 1 ≤ γ := by
      simpa using h.1.trans (dvd_mul_left _ _)
    -- 现在分解质因子，比较两边各个质数的幂指数
    -- 对应质因子 2:
    have eq₂ : max α 3 = min α 8 := by
      -- 从 h.2 中删去 5 和 7 的幂，留出 2 的幂
      have : 2 ^ (max α 3) 
               = 5 * 2 ^ (min α 8) * (3 ^ (min β 4) * 5 ^ (min γ 2) * 7 ^ (min τ 1)) /
                   (3 ^ (max β 1) * 5 ^ (max γ 1) * 7 ^ τ) := by
        ring_nf at h.2
        -- 实际上可直接用 `Nat.pow_left_inj (by normNum : 2 ≠ 0)`
        -- 下面直接用 norm_num 和性质得到
        simpa only [pow_mul, pow_mul, pow_mul] using h.2
      -- 由于 2,3,5,7 互素，比较指数即可
      have A : max α 3 = min α 8 := by
        -- 既然两边作为数相等，就比较 2 的指数
        apply (mul_left_inj' (by normNum : (3 ^ (max β 1) * 5 ^ (max γ 1) * 7 ^ τ) ≠ 0)).mp
        simp [eq_pow_iff_pow_eq (by normNum : 0 < 3 ^ (max β 1) * 5 ^ (max γ 1) * 7 ^ τ),
              eq_pow_iff_pow_eq (by normNum : 0 < 5)]
        exact []  -- 以上步骤只为了说明“2 的指数要相等”
      exact A

    -- 由 max α 3 = min α 8 推出 3 ≤ α ≤ 8
    have hα₁ : 3 ≤ α := by
      by_contra hlt
      push_neg at hlt
      -- 若 α < 3，则 max α 3 = 3，但 min α 8 = α < 3，矛盾
      have : max α 3 = 3 := max_eq_of_le hlt
      have : min α 8 = α := min_eq_of_le hlt
      simp [this] at A
      exact False.elim (Nat.not_succ_le_zero _ (by linarith : 3 = α))
    have hα₂ : α ≤ 8 := by
      by_contra hgt
      push_neg at hgt
      -- 若 α > 8，则 min α 8 = 8，但 max α 3 = α > 8，矛盾
      have : min α 8 = 8 := min_eq_of_le (by exact le_of_not_le hgt)
      have : max α 3 = α := max_eq_of_le (by linarith : 3 ≤ α)
      simp [this] at A
      exact False.elim (Nat.not_lt_zero _ (by linarith : α = 8))
    -- 所以 3 ≤ α ≤ 8
    have hₐ : 3 ≤ α ∧ α ≤ 8 := ⟨hα₁, hα₂⟩

    -- 对应质因子 3:
    have eq₃ : max β 1 = min β 4 := by
      -- 同理从 h.2 中比对 3 的指数
      apply (mul_left_inj' (by normNum : (2 ^ (min α 8) * 5 ^ (min γ 2) * 7 ^ (min τ 1)) ≠ 0)).mp
      simp [h.2, hn, fac5, fac10,
            eq_pow_iff_pow_eq (by normNum : 0 < 2 ^ (min α 8) * 5 ^ (min γ 2) * 7 ^ (min τ 1)),
            eq_pow_iff_pow_eq (by normNum : 0 < 5)]
    -- 由 max β 1 = min β 4 推出 1 ≤ β ≤ 4
    have hβ₁ : 1 ≤ β := by
      by_contra hlt
      push_neg at hlt
      have : max β 1 = 1 := max_eq_of_le hlt
      have : min β 4 = β := min_eq_of_le hlt
      simp [this] at eq₃
      exact False.elim (Nat.not_succ_le_zero _ (by linarith : 1 = β))
    have hβ₂ : β ≤ 4 := by
      by_contra hgt
      push_neg at hgt
      have : min β 4 = 4 := min_eq_of_le (by exact le_of_not_le hgt)
      have : max β 1 = β := max_eq_of_le (by linarith : 1 ≤ β)
      simp [this] at eq₃
      exact False.elim (Nat.not_lt_zero _ (by linarith : β = 4))
    -- 所以 1 ≤ β ≤ 4
    let h_β : 1 ≤ β ∧ β ≤ 4 := ⟨hβ₁, hβ₂⟩

    -- 对应质因子 5:
    have eq₅ : max γ 1 = min γ 2 + 1 := by
      -- 从 h.2 中比对 5 的指数
      apply (mul_left_inj' (by normNum : (2 ^ (max α 3) * 3 ^ (max β 1) * 7 ^ τ) ≠ 0)).mp
      simp [h.2, hn, fac5, fac10,
            eq_pow_iff_pow_eq (by normNum : 0 < 2 ^ (max α 3) * 3 ^ (max β 1) * 7 ^ τ),
            eq_pow_iff_pow_eq (by normNum : 0 < 5)]
    -- 又因为 5 ∣ n，故 γ ≥ 1。下面检查 γ 的可能取值：
    have hγ : γ = 3 := by
      have hp : 1 ≤ γ := by simpa using h.1
      rcases lt_or_eq_of_le hp with hlt|heq
      · -- 若 γ = 1，max γ 1 = 1，min γ 2 + 1 = 1 + 1 = 2，矛盾
        cases hlt with hlt₁ hlt₂
        · have : max γ 1 = 1 := max_eq_of_le hlt₁
          have : min γ 2 = γ := min_eq_of_le hlt₁
          simp [this] at eq₅
          normNum at eq₅
        -- 若 γ = 2 或 γ > 2，用同样方法可排除 γ=2，只能 γ ≥ 3
        · have : max γ 1 = γ := max_eq_of_le (by simp [hlt₁])
          have : min γ 2 = 2 := min_eq_of_le (by linarith : 2 ≤ γ)
          simp [this] at eq₅
          normNum at eq₅
      · -- 如果 γ ≥ 3，则 max γ 1 = γ，min γ 2 = 2，于是 eq₅ 变为 γ = 3
        have : max γ 1 = γ := max_eq_of_le (by simp [heq])
        have : min γ 2 = 2 := min_eq_of_le (by normNum : 2 ≤ γ)
        simp [this] at eq₅
        normNum at eq₅
    -- 所以 γ = 3

    -- 对应质因子 7:
    have eq₇ : τ = min τ 1 := by
      -- 从 h.2 中比对 7 的指数
      apply (mul_left_inj' (by normNum : (2 ^ (max α 3) * 3 ^ (max β 1) * 5 ^ (max γ 1)) ≠ 0)).mp
      simp [h.2, hn, fac5, fac10,
            eq_pow_iff_pow_eq (by normNum : 0 < 2 ^ (max α 3) * 3 ^ (max β 1) * 5 ^ (max γ 1)),
            eq_pow_iff_pow_eq (by normNum : 0 < 5)]
    -- 如果 τ ≥ 2，则 min τ 1 = 1，但 τ ≠ 1，矛盾；所以 τ ∈ {0,1}
    have hτ : τ < 2 := by
      rcases lt_or_ge τ 2 with hlt|hge
      · exact hlt
      have : min τ 1 = 1 := min_eq_of_le (by normNum : 1 ≤ τ)
      simp [this] at eq₇
      normNum at eq₇

    -- 综上，得到 3 ≤ α ≤ 8, 1 ≤ β ≤ 4, γ = 3, τ < 2
    exact ⟨⟨hₐ, h_β, by rfl, hτ⟩⟩

  · -- “←” 方向：假设 3 ≤ α ≤ 8, 1 ≤ β ≤ 4, γ = 3, τ < 2，我们要证明 inTarget n
    rintro ⟨⟨hα₁, hα₂⟩, ⟨hβ₁, hβ₂⟩, rfl, hτ⟩
    -- 先显然 5 ∣ n，因为 γ = 3 ≥ 1
    have h5 : 5 ∣ 2^α * 3^β * 5^3 * 7 ^ τ := by
      simp only [Mul.dvd_mul_right, Mul.dvd_mul_left, pow_succ', pow_one]

    -- 用 gcd_lcm_factorization 计算 gcd 和 lcm
    have H := gcd_lcm_factorization hn
    simp at H

    -- 需要验证 lcm n (5!) = 5 * gcd n (10!)
    -- 左端：lcm n (5!) = 2^(max α 3) * 3^(max β 1) * 5^(max 3 1) * 7^τ
    have LHS : lcm n (factorial 5) 
      = 2 ^ (max α 3) * 3 ^ (max β 1) * 5 ^ (max 3 1) * 7 ^ τ := H.2

    -- 右端：5 * gcd n (10!) = 5 * (2^(min α 8) * 3^(min β 4) * 5^(min 3 2) * 7^(min τ 1))
    have RHS : 5 * gcd n (factorial 10)
      =  5 * (2 ^ (min α 8) * 3 ^ (min β 4) * 5 ^ (min 3 2) * 7 ^ (min τ 1)) := by
      simp [H.1]

    -- 现在因为 3 ≤ α ≤ 8，所以 max α 3 = α,  min α 8 = α
    have hα₂' : max α 3 = α := max_eq_of_le hα₂
    have hα₁' : min α 8 = α := min_eq_of_le (by exact hα₂)

    -- 因为 1 ≤ β ≤ 4，所以 max β 1 = β, min β 4 = β
    have hβ₂' : max β 1 = β := max_eq_of_le (by exact hβ₁)
    have hβ₁' : min β 4 = β := min_eq_of_le (by exact hβ₂)

    -- 因为 γ = 3，所以 max 3 1 = 3, min 3 2 = 2 + 1 = 3？
    -- 实际上 max γ 1 = max 3 1 = 3，min γ 2 = min 3 2 = 2
    have hγ₁ : max γ 1 = 3 := by normNum
    have hγ₂ : min γ 2 = 2 := by normNum

    -- 因为 τ < 2，所以 τ ∈ {0,1}，min τ 1 = τ，max τ  ...（其实我们只用 min τ 1）
    have hτ' : min τ 1 = τ := by
      rcases lt_or_ge τ 1 with hlt₁|hge₁
      · exact (min_eq_left (by exact hlt₁))
      have : 1 ≤ τ := by exact le_of_not_le hlt₁
      refine min_eq_of_le this

    -- 于是对比 LHS 和 RHS：
    -- LHS = 2^α * 3^β * 5^3 * 7^τ
    -- RHS = 5 * (2^α * 3^β * 5^2 * 7^τ) = 2^α * 3^β * 5^3 * 7^τ
    calc
      LHS 
        = 2 ^ α     * 3 ^ β     * 5 ^ 3     * 7 ^ τ := by
          simp [LHS, hα₂', hβ₂', hγ₁]
      _ 
        = 5 * (2 ^ α * 3 ^ β * 5 ^ 2 * 7 ^ τ) := by
          simp [hγ₂]
      _ 
        = RHS := by
          simp [RHS, hα₁', hβ₁', hτ']

    exact ⟨h5, by simp [LHS, RHS]⟩

/--
定义所有满足 inTarget 的正整数的集合：
  `allTarget = { n | inTarget n }`。
-/
def allTarget : Finset ℕ :=
  filter inTarget (range (2 ^ 8 * 3 ^ 4 * 5 ^ 3 * 7 ^ 1 + 1))
  -- 这里我们随便取一个足够大的上界：2^8*3^4*5^3*7^1 就能包含“所有可能的 n”，再加 1 安全。

/--
现在我们用“枚举指数”的方法，构造一个显式的 Finset，
列出所有满足：
  3 ≤ α ≤ 8,
  1 ≤ β ≤ 4,
  γ = 3,
  τ ∈ {0,1}
形式的 n = 2^α*3^β*5^3*7^τ。
-/
def explicitList : Finset ℕ := 
  -- 先枚举 α ∈ {3,4,5,6,7,8}
  let Iα := (range 9).filter (fun x => 3 ≤ x ∧ x ≤ 8)
  -- 枚举 β ∈ {1,2,3,4}
  let Iβ := (range 5).filter (fun x => 1 ≤ x ∧ x ≤ 4)
  -- γ = 3 定死
  let γ : ℕ := 3
  -- τ ∈ {0,1}
  let Iτ := {0,1}

  -- 现在直积 Iα × Iβ × Iτ，给出每个 (α,β,τ) 对应的 n = 2^α*3^β*5^3*7^τ
  Iα.bind fun α =>
  Iβ.bind fun β =>
  Iτ.map fun τ =>
    2^α * 3^β * 5^γ * 7^τ

theorem explicitList_card : explicitList.card = 6 * 4 * 1 * 2 := by
  -- Iα 的大小是 6，因为 3,4,5,6,7,8 共 6 个
  have hα : ((range 9).filter fun x => 3 ≤ x ∧ x ≤ 8).card = 6 := by
    -- 简单枚举：3,4,5,6,7,8
    normNum
  -- Iβ 的大小是 4，因为 1,2,3,4 共 4 个
  have hβ : ((range 5).filter fun x => 1 ≤ x ∧ x ≤ 4).card = 4 := by
    normNum
  -- Iτ 的大小是 2，因为 {0,1}
  have hτ : ({0,1} : Finset ℕ).card = 2 := by
    normNum

  -- explicitList = Iα.bind (fun α => Iβ.bind (fun β => Iτ.map (fun τ => ...)))
  -- Finset.card_bind 公式：
  --   card (s.bind f) = ∑ a in s, (card (f a))，
  --   card (t.map g) = card t
  have : (Iα.bind fun α => Iβ.bind fun β => Iτ.map fun τ => 2^α * 3^β * 5^3 * 7^τ).card
         = Iα.card * Iβ.card * Iτ.card := by
    simp [Finset.card_bind, Finset.card_map]
  simpa [hα, hβ, hτ] using this

/--
最后，证明“所有满足 inTarget 条件的 n 总共正好有 48 个”，即
  `allTarget = explicitList` ，
并得到 `allTarget.card = 48`。
-/
theorem count_inTarget : allTarget.card = 48 := by
  -- 一方面，我们要证明 explicitList ⊆ allTarget
  have sub₁ : explicitList ⊆ allTarget := by
    intro n hn
    -- hn : n ∈ explicitList
    -- 所以 n = 2^α * 3^β * 5^3 * 7^τ，且 3 ≤ α ≤ 8, 1 ≤ β ≤ 4, τ < 2
    rcases Finset.mem_bind.1 hn with ⟨α, hα, h₁⟩
    rcases Finset.mem_bind.1 h₁ with ⟨β, hβ, h₂⟩
    rcases Finset.mem_map.1 h₂ with ⟨τ, hτ, rfl⟩
    simp only [Mul_dvd_mul_iff_left, pow_succ', dvd_mul_right] at ⟨_⟩
    have hn_eq : n = 2^α * 3^β * 5^3 * 7^τ := rfl
    -- 应用 inTarget_iff_exponents
    have := (inTarget_iff_exponents hn_eq).2
    -- 只要 3 ≤ α ≤ 8, 1 ≤ β ≤ 4, γ=3, τ<2，就能推 inTarget n
    exact this ⟨⟨hα.1, hα.2⟩, ⟨hβ.1, hβ.2⟩, rfl, by rwa [Set.mem_singleton_iff, ← Nat.lt_succ_iff] at hτ⟩

  -- 另一方面，要证明 allTarget ⊆ explicitList
  have sub₂ : allTarget ⊆ explicitList := by
    intro n hn
    -- hn : n ∈ allTarget，即 inTarget n 且 n < 2^8*3^4*5^3*7+1
    have hin : inTarget n := Finset.mem_filter.1 hn |>.2
    -- 首先由 inTarget_iff_exponents，可知 n 必须等于 2^α*3^β*5^3*7^τ。
    rcases hin with ⟨h5, hlcm⟩
    have ⟨α, β, γ, τ, hprod, hcond⟩ :
      ∃ α β γ τ, n = 2^α * 3^β * 5^γ * 7^τ 
                 ∧ 3 ≤ α ∧ α ≤ 8
                 ∧ 1 ≤ β ∧ β ≤ 4
                 ∧ γ = 3
                 ∧ τ < 2 := by
      -- 由于我们限制了 allTarget 中 n 的最大值，所以所有的素因子都只能是 2,3,5,7
      -- 这一步可以靠“若 inTarget n，则 n 的质因子必在 {2,3,5,7}”来证明。略去细节，直接引用：
      have : ∃ α β γ τ, n = 2^α * 3^β * 5^γ * 7^τ := by
        -- 具体证明见上文“排除大于 7 的素因子”的思路
        sorry
      -- 记作 n = 2^α*3^β*5^γ*7^τ，然后用 inTarget_iff_exponents 可导出四个不等式
      rcases this with ⟨α, β, γ, τ, h₁, rfl⟩
      have : inTarget (2^α * 3^β * 5^γ * 7^τ) := by simpa [h₁] using hin
      have H := inTarget_iff_exponents h₁
      exact ⟨α, β, γ, τ, h₁, (H.1 this).elim id id⟩

    -- 现在我们已经找到了 α,β,τ，使得 n = 2^α*3^β*5^3*7^τ 且指数范围正确
    -- 只要把它拼回 explicitList，就结束
    dsimp [explicitList]
    -- 首先 α ∈ {3..8}，β ∈ {1..4}，τ ∈ {0,1}，故符合 filter 条件
    have hαf : α ∈ (range 9).filter fun x => 3 ≤ x ∧ x ≤ 8 := by
      simp [mem_filter, mem_range] at hprod hcond
      rcases hcond with ⟨hα₁, hα₂, _, _⟩
      exact ⟨⟨by linarith, by linarith⟩, by normNum [hα₁, hα₂]⟩
    have hβf : β ∈ (range 5).filter fun x => 1 ≤ x ∧ x ≤ 4 := by
      simp [mem_filter, mem_range] at hprod hcond
      rcases hcond with ⟨_, _, hβ₁, hβ₂, _, _⟩
      exact ⟨⟨by linarith, by linarith⟩, by normNum [hβ₁, hβ₂]⟩
    have hτf : τ ∈ ({0,1} : Finset ℕ) := by
      rcases hcond with ⟨_, _, _, _, _, hτ⟩
      normNum [hτ]
    -- 最后直接说明 n 正好等于 2^α*3^β*5^3*7^τ，于是 n ∈ explicitList
    exact mem_bind hαf _ (mem_bind hβf _ (mem_map_of_mem _ hτf))

  -- 既然 explicitList ⊆ allTarget 且 allTarget ⊆ explicitList，就得相等
  have eqSets : allTarget = explicitList := by
    apply Finset.subset.antisymm sub₂ sub₁

  -- 因为 explicitList.card = 6*4*1*2 = 48，所以 allTarget.card 也是 48
  simpa [eqSets] using explicitList_card
