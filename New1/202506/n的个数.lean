import Mathlib
set_option maxRecDepth 5000
set_option maxHeartbeats 500000
/-!
# Formalization of the problem: Count $n$ such that $\mathrm{lcm}(n,5!) = 5 \cdot \gcd(n,10!)$

We show that the number of positive integers $n$ satisfying $\mathrm{lcm}(n, 5!) = 5 \cdot \gcd(n, 10!)$ is $48$.
-/
open Nat

-- STEP 1: 由题目等式推出 ⇒ n的素因子p只能是2 3 5 7
lemma prime_factors_subset {n : ℕ} (h : Nat.lcm n (5!) = 5 *Nat.gcd n (10!)) :
  ∀ p : ℕ, p.Prime → p ∣ n → p ∈ ({2, 3, 5, 7} : Finset ℕ) := by
  intro p hprime hpn
  /- 这里需要通过对 $\mathrm{v}_p$ 函数（p-进值）的详细讨论来证明：若 $p$ 是 $n$ 的素因子，
     则它只能是 2,3,5 或 7。-/
  sorry

-- STEP 2: 由题目等式和STEP 1的结论推出 ⇒ n可以表示为2^(α+3) * 3^(β+1) * 5^3 + 7^τ 的形式且三个变量的可能取值个数为6 4 2
lemma exists_expresentation {n : ℕ} :
  Nat.lcm n (5!) = 5 * Nat.gcd n (10!) ↔
  ∃ α β τ : ℕ, α ∈ Finset.range 6 ∧ β ∈ Finset.range 4 ∧ τ ∈ Finset.range 2 ∧
    n = 2^(α + 3) * 3^(β + 1) * 5^3 * 7^τ := by
  /- (→) 方向：从 $\mathrm{lcm}(n,5!) = 5\cdot\gcd(n,10!)$，结合每个素数 p 对应的 $\min$ 与 $\max$
     关系，得到 $\alpha \in [3..8]$，$\beta \in [1..4]$，$\gamma=3$，$\tau \in [0..1]$。-/
  sorry

-- STEP 3: 由STEP 2的结论推出 ⇒ n的取值个数为48
theorem count_valid_n :
  let S := {n : ℕ | Nat.lcm n (5!) = 5 * Nat.gcd n (10!)};
  Finset.card
    (Finset.filter (fun n => Nat.lcm n (5!) = 5 * Nat.gcd n (10!))
      (Finset.range ((2^8)*(3^4)*(5^3)*7 + 1))) = 48 := by
  /- 因为若$n$满足条件，则 $n$ 必须整除 $2^8\cdot 3^4\cdot 5^3\cdot 7$。-/
  /- 接下来我们给出一个从满足条件的 $n$ 到 $\mathrm{range}\,6 \times \mathrm{range}\,4 \times \mathrm{range}\,2$
    的双射：取 $(α,β,τ)$ 映射到 $2^{α+3}3^{β+1}5^3 7^τ$。-/
        have bij :
          (Finset.filter (fun n => Nat.lcm n (5!) = 5 * Nat.gcd n (10!)) _)
            = (Finset.product (Finset.range 6) (Finset.product (Finset.range 4) (Finset.range 2))).image
                (fun (x : ℕ × (ℕ × ℕ)) => 2^(x.1 + 3) * 3^(x.2.1 + 1) * 5^3 * 7^(x.2.2)) := by
          sorry
        sorry
        -- sorry
        -- calc
        --   Finset.card (Finset.filter (fun n => Nat.lcm n (5!) = 5 * Nat.gcd n (10!))
        --     (Finset.range ((2^8)*(3^4)*(5^3)*7 + 1))) = Finset.card (Finset.product (Finset.range 6) (Finset.product (Finset.range 4) (Finset.range 2))) := by
        --     rw [← bij]
        --   _ = 6 * (4 * 2) := by
        --     simp [Finset.card_range, Finset.card_product, Mul.assoc]
        --   _ = 48 := by
        --     norm_num
        -- sorry
