import Mathlib

/-
第一章 集合

1.1 预备知识
-/


/-
一些重要的推理定律
-/

-- 析取三段论
example (A B: Prop) : (A ∨ B) ∧ ¬B → A := by
  intro ⟨h, hb⟩
  cases h with
  | inl hl => exact hl
  | inr hr => exfalso; exact hb hr

-- 假言三段论
example (A B C : Prop) : (A → B) ∧ (B → C) → (A → C) := by
  intro ⟨h1, h2⟩
  intro hA
  apply h2
  apply h1
  exact hA

-- 等价三段论
example (A B C : Prop) : (A ↔ B) ∧ (B ↔ C) → (A ↔ C) := by
  intro ⟨h1, h2⟩
  -- apply? exact Iff.trans h1 h2
  constructor -- 将 A ↔ C 拆成 A → C 和 C → A
  · intro hA
    simp [hA] at h1
    simp [h1] at h2
    exact h2
  · intro hC
    simp [hC] at h2
    simp [h2] at h1
    exact h1

-- 构造性二难
example (A B C D : Prop) : (A → B) ∧ (C → D) ∧ (A ∨ C) → (B ∨ D) := by
  intro ⟨h1, h2, h3⟩
  -- apply? exact Or.imp h1 h2 h3
  by_contra hnot -- 利用反证法
  push_neg at hnot
  obtain ⟨hB,hD⟩ := hnot
  cases h3 with
  | inl hl => exact hB (h1 hl)
  | inr hr => exact hD (h2 hr)

-- example
example (p q r : Prop) : (p → (q → r)) ∧ p ∧ q → r := by
  intro ⟨h1, h2, h3⟩
  exact h1 h2 h3

example (α : Type) (A : α → Prop) (B : Prop) :
  (∀ x, A x → B) ↔ (∃ x, A x) → B := by
  -- exact Iff.symm exists_imp
  constructor
  · intro h
    tauto
  · intro h h'
    tauto


/-
1.2 集合的概念以及集合之间的关系
-/




/-
在所有 n 元全排列中（n>1），偶排列和奇排列的个数各占一半。
-/
open Finset Equiv Equiv.Perm
open Function  -- for Bijective

theorem my_favorite_theorem {n : ℕ} (hn : n > 1) :
    {p : Perm (Fin n) | sign p = 1}.ncard = {p : Perm (Fin n) | sign p = -1}.ncard := by
  -- 获取一个对换（例如交换 0 和 1）
  let zero : Fin n := ⟨0, Nat.zero_lt_of_lt hn⟩
  let one  : Fin n := ⟨1, Nat.lt_of_succ_lt_succ (by exact Nat.succ_lt_succ hn)⟩
  have h01 : zero ≠ one := by
    intro h
    have : (zero : ℕ) = (one : ℕ) := congrArg (·.val) h
    simp at this
  let τ : Perm (Fin n) := swap zero one  -- 定义对换 (0 1)

  -- 证明 τ 是奇置换
  have hτ_sign : sign τ = -1 := by
    rw [sign_swap h01]

  -- 定义从偶置换到奇置换的映射：φ(p) = τ * p
  let φ : {p : Perm (Fin n) | sign p = 1} → {q : Perm (Fin n) | sign q = -1} := fun p ↦
    ⟨τ * p, by
      simp
      rw [p.prop, hτ_sign,mul_one]⟩

  -- 证明 φ 是双射
  have bij_φ: Bijective φ := by
    refine ⟨?inj, ?surj⟩
    -- 单射性
    case inj =>
      intro p1 p2 h
      apply Subtype.ext
      simp [φ] at h
      exact h

    -- 满射性
    case surj =>
      intro q
      let p : Perm (Fin n) := τ * q  -- 逆映射：p = τ * q
      have hp_sign : sign p = 1 := by
        rw [Perm.sign_mul, q.prop, hτ_sign]
        simp
      refine ⟨⟨p, hp_sign⟩, ?_⟩
      apply Subtype.ext
      calc
        φ ⟨p, hp_sign⟩ = τ * p := rfl
        _ = τ * (τ * q) := rfl
        _ = (τ * τ) * q := by rw [mul_assoc]
        _ = 1 * q := by simp; exact swap_mul_self zero one -- τ^2 = 1
        _ = q := by rw [one_mul]

  -- 定义两个集合
  let s := {p : Perm (Fin n) | sign p = 1}
  let t := {q : Perm (Fin n) | sign q = -1}

  -- 构造双射的等价关系
  let e : s ≃ t := Equiv.ofBijective φ bij_φ

  -- 通过等价证明基数相等
  have card_eq : Fintype.card s = Fintype.card t := Fintype.card_congr e

  -- 将集合的ncard转换为Fintype.card
  simp_rw [Set.ncard, Set.encard_eq_coe_toFinset_card]
  -- 此时目标变为：(↑(#{p | sign p = 1}.toFinset)).toNat = (↑(#{p | sign p = -1}.toFinset)).toNat
  simp at *
  exact card_eq


------
open Nat Real

/- 定义三个有理数的最小公倍数 -/
def lcm_rat (a b c : ℚ) : ℚ :=
  Nat.lcm (Nat.lcm a.num.natAbs b.num.natAbs) c.num.natAbs / Nat.gcd (Nat.gcd a.den b.den) c.den


/- 辅助引理：有理数最小公倍数的整式表示 -/
lemma lcm_rat_eq (a b c : ℚ) (ha : a > 0) (hb : b > 0) (hc : c > 0) :
    lcm_rat a b c = Nat.lcm (Nat.lcm a.num.natAbs b.num.natAbs) c.num.natAbs / Nat.gcd (Nat.gcd a.den b.den) c.den := rfl

/- 关键引理：有理数最小公倍数等于分子lcm除以分母gcd -/
lemma lcm_rat_property (a b c : ℚ) (ha : a > 0) (hb : b > 0) (hc : c > 0) :
    lcm_rat a b c = ↑(Nat.lcm (Nat.lcm a.num.natAbs b.num.natAbs) c.num.natAbs) / ↑(Nat.gcd (Nat.gcd a.den b.den) c.den) := rfl
/- 主定理 -/
theorem my_favorite_theorem' (L : ℕ) (hL : L > 0) (v : Fin 3 → ℕ)
    (hv0 : v 0 = 155) (hv1 : v 1 = 200) (hv2 : v 2 = 275)
    (t : ℝ) (ht : t > 0)
    (h : ∀ i, ∃ m : ℤ, t * (v i) = m * L)
    (h_min : ∀ s : ℝ, s > 0 → (∀ i, ∃ m : ℤ, s * (v i) = m * L) → t ≤ s) :
    t = ↑(Nat.lcm (Nat.lcm (L / Nat.gcd (v 0) L) (L / Nat.gcd (v 1) L)) (L / Nat.gcd (v 2) L)) /
      ↑(Nat.gcd (Nat.gcd (v 0 / Nat.gcd (v 0) L) (v 1 / Nat.gcd (v 1) L)) (v 2 / Nat.gcd (v 2) L)) := by
