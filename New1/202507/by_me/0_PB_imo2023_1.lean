import Mathlib

/-
Determine all composite integers $n>1$ that satisfy the following property:
if $d_1,d_2,\dots,d_k$ are all the positive divisors of $n$ with $1=d_1 < d_2 < ... < d_k=n$,
then $d_i$ divides $d_{i+1}+d_{i+2}$ for every $1\le i \le k-2$.
-/

open Nat
/-- 生成n的有序因子列表 -/
def d (n : ℕ) : List ℕ := n.divisors.sort (· ≤ ·)

/-- 定义答案集合：素数幂 p^k (k≥2) -/
def answer : Set ℕ := {n | ∃ p k, Prime p ∧ k ≥ 2 ∧ n = p ^ k}

lemma hd_mem {n : ℕ} (hn : n ≥ 1): ∀ d1, d1 ∈ (d n) ↔ d1 ∣ n := fun d1 ↦ by
  constructor
  · simp [d]
    tauto
  · simp [d]
    omega

lemma len0 {n : ℕ} (hn : n ≥ 1) : (d n).length > 0 := by simpa [d] using Nat.ne_zero_of_lt hn

lemma d_ascending {n : ℕ} {a b : Fin (d n).length} (hab : a ≤ b) :
    (d n).get a ≤ (d n).get b :=
  (n.divisors.sort_sorted (· ≤ ·)).rel_get_of_le hab

lemma h0 {n : ℕ} (hn : n ≥ 1) : (d n).get ⟨0, len0 hn⟩ = 1 := by
  have one_mem : 1 ∈ d n := (hd_mem hn 1).2 (Nat.one_dvd n)
  set j := (d n).idxOf 1
  by_contra nh
  have : j ≥ 0 := by omega
  have : (d n).get ⟨j, List.idxOf_lt_length one_mem⟩ ≥ (d n).get ⟨0, len0 hn⟩ := d_ascending this
  rw [List.idxOf_get (List.idxOf_lt_length one_mem)] at this
  have : (d n).get ⟨0, len0 hn⟩ ∣ n :=
    (hd_mem hn ((d n).get ⟨0, len0 hn⟩)).mp (List.get_mem (d n) ⟨0, len0 hn⟩)
  have : (d n).get ⟨0, len0 hn⟩ ≠ 0 := fun eq ↦ by
    rw [eq, zero_dvd_iff] at this
    simp [this] at hn
  omega


theorem result : {n : ℕ | 1 < n ∧ ¬Nat.Prime n ∧ ∀ i, ∀ hi : i < (d n).length - 2,
    (d n)[i] ∣ (d n)[i + 1] + (d n)[i + 2]} = answer := by
  ext n
  constructor
  · intro h
    rcases h with ⟨hn1, hnp, hcond⟩
    -- Step 0: 因子列表长度至少为4
    have hlen : (d n).length ≥ 4 := by
      -- 获取最小素因子
      have hn_not1 : n ≠ 1 := by exact Ne.symm (Nat.ne_of_lt hn1)
      have p_min := minFac_prime hn_not1
      set p := minFac n with hp
      by_contra hlt4
      simp at hlt4

      sorry

    -- Step 1: d0 = 1
    have step0 : (d n).get ⟨0, by omega⟩ = 1 := by exact h0 (by exact one_le_of_lt hn1)

    set d0 := (d n).get ⟨0, (by linarith)⟩ with hd0 -- d0 = 1
    set p := (d n).get ⟨1, (by linarith)⟩ with hp -- d1 = p
    set q := (d n).get ⟨2, (by linarith)⟩ with hq

    have step1 : Nat.Prime p := by
      by_contra hnp
      have m1 : p > 1 := by sorry
      have m2 : p ≠ 1 := by exact Ne.symm (Nat.ne_of_lt m1)
      have pp_min := minFac_prime m2
      let pp := minFac p
      have m3 : pp < p := by exact (not_prime_iff_minFac_lt m1).mp hnp
      have m4 : 1 < pp := by exact Prime.one_lt pp_min
      -- 1 < pp < p，pp在d n[0]和d n[1]之间，矛盾
      sorry

    -- step3: 对称性：d n[i] * d n[length-1-i] = n
    have step3 (i : ℕ) (hi : 0 ≤ i ∧ i < (d n).length) : (d n)[i] * (d n)[(d n).length - 1 - i] = n := by
      sorry

    -- Step 4: 若 q = d2 是素数则矛盾
    have step4 : ¬ Nat.Prime q := by
      by_contra qp
      have h_symm1 := step3 1 (by omega)
      have h_symm2 := step3 2 (by omega)
      have h_cond  := hcond ((d n).length - 3) (by omega)
      have heq1 : (d n)[(d n).length - 3] = n / (d n)[2] := by
        exact Nat.eq_div_of_mul_eq_right (by simp at hq;rw[←hq];exact Nat.Prime.ne_zero qp) h_symm2
      have heq2 : (d n)[(d n).length - 2] = n / (d n)[1] := by
        exact Nat.eq_div_of_mul_eq_right (by simp at hp;rw[←hp];exact Nat.Prime.ne_zero step1) h_symm1
      have heq3 : (d n)[(d n).length - 1] = n := by
        sorry
      simp at *
      have heq4 : (d n).length - 3 + 1 = (d n).length - 2 := by omega
      have heq5 : (d n).length - 3 + 2 = (d n).length - 1 := by omega
      -- have heq5 :
      rw [← hp] at heq2
      rw [← hq] at heq1
      simp [heq4, heq5, heq1, heq2, heq3] at h_cond
      -- 从h_cond中推出矛盾
      sorry


    -- Step 5: q = d2 必为 p^2
    have step5 : q = p ^ 2 := by

      sorry

    -- 归纳证明所有因子均为p的幂
    have step6 (i : ℕ) (hi : 1 ≤ i ∧ i < (d n).length) : (d n).get ⟨i, (by linarith)⟩ = p ^ i := by
      simp
      have hi1 := hi.1
      have hi2 := hi.2
      induction i,hi1 using Nat.le_induction with
      | base =>
        simp at hp
        rw [← hp, pow_one]
      | succ k hk ih =>

        sorry

    -- 推导n是素数幂
    obtain ⟨k, hk⟩ : ∃ k, n = p ^ k := by
      have h_symm := step3 0 (by omega)
      have : (d n).length - 1 - 0 = (d n).length - 1 := by omega
      simp at hd0
      simp [← hd0, step0, one_mul, this] at h_symm
      use (d n).length - 1
      rw [← h_symm]
      simp at step6
      -- 使用step6完成
      sorry

    have hk2 : k ≥ 2 := by
      by_contra hc
      rw [not_le] at hc
      interval_cases k
      · simp at hk
        simp [hk] at hn1
      · simp at hk
        simp [hk] at hnp
        exact hnp step1

    exact ⟨p, k, step1, hk2, hk⟩

  ·
    simp
    rintro ⟨p, k, hp, hk, rfl⟩
    have hn1 : 1 < p ^ k := by
      apply one_lt_pow
      · omega
      · exact Prime.one_lt hp
    have hnp : ¬ Nat.Prime (p ^ k) := by exact Prime.not_prime_pow hk
    use hn1, hnp
    intro i hi
    have heq (i : ℕ) (hi : 1 ≤ i ∧ i < (d (p ^ k)).length) : (d (p ^ k))[i] = p ^ i := by sorry
    have hi0 : (d (p ^ k))[i] = p ^ i := by sorry
    have hi1 : (d (p ^ k))[i + 1] = p ^ (i + 1) := by sorry
    have hi2 : (d (p ^ k))[i + 2] = p ^ (i + 2) := by sorry

    sorry
