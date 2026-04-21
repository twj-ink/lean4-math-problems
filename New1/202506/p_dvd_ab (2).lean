import Mathlib
set_option maxRecDepth 500000
set_option maxHeartbeats 500000
-- set_option diagnostics true
/-
Let K be a positive even integer and p a prime with p ≡ 3 [MOD 4].
If p ∣ a^K + b^K, then p ∣ a and p ∣ b.

Proof outline:
1. From `hK : Even K` obtain `K = 2 * m`.
2. Suppose for contradiction that p ∤ b. Then gcd(b,p) = 1, so b has a multiplicative inverse mod p.
3. Write x ≡ a * b⁻¹ [MOD p]. Then a^K + b^K ≡ 0 [MOD p] becomes x^(2*m) ≡ -1 [MOD p].
4. Let y := x^m. Then y^2 ≡ -1 [MOD p]. But when p ≡ 3 [MOD 4], -1 is not a square in ZMod p. Contradiction.
5. Hence p ∣ b. Similarly p ∣ a.
-/

theorem my_favorite_theorem (K : ℕ) (p a b : ℕ)
  (hK : Even K) (hp : Nat.Prime p) (hpa : p ≡ 3 [ZMOD 4]) (hdiv : a ^ K + b ^ K ≡ 0 [ZMOD p]) :
  p ∣ a ∧ p ∣ b := by
  -- Step 1: Extract m such that K = 2 * m
  obtain ⟨m, rfl⟩ := hK   -- now K is `2 * m`
  set K := 2 * m with hK
  -- Step 2: Prove p ∣ b by contradiction
  have p_dvd_b : p ∣ b := by
    by_contra hnb
    have hb_coprime : p.Coprime b := by exact (Nat.Prime.coprime_iff_not_dvd hp).mpr hnb
    have hinv : ∃ b', (b * b') ≡ 1 [ZMOD p] := by
      refine Int.mod_coprime ?_
      exact Nat.coprime_comm.mp hb_coprime
    obtain ⟨b_inv, hb_inv⟩ := hinv
    -- Define x ≡ a * b⁻¹ mod p
    set x := (a * b_inv) % p with x_def
    have x_equiv : x ≡ a * b_inv [ZMOD p] := by exact Int.mod_modEq (↑a * b_inv) ↑p
    have h_calc : x ^ (2 * m) + 1 ≡ 0 [ZMOD p] := by
      have hsum : a ^ (2 * m) + b ^ (2 * m) ≡ 0 [ZMOD p] := by
        rw [← hK]
        rw [← two_mul] at hdiv
        rw [← hK] at hdiv
        exact hdiv
      have a_equiv : a ≡ x * b [ZMOD p] := by
        calc a ≡ a * 1 [ZMOD p] := by aesop
          _ ≡ a * (b * b_inv) [ZMOD p] := by exact Int.ModEq.mul_left (↑a) (id (Int.ModEq.symm hb_inv))
          _ ≡ (a * b_inv) * b [ZMOD p] := by rw [← mul_assoc,mul_right_comm]
          _ ≡ x * b [ZMOD p] := by exact Int.ModEq.mul (id (Int.ModEq.symm x_equiv)) rfl
      calc x ^ (2 * m) + 1
        ≡ (a * b_inv) ^ (2 * m) + 1 [ZMOD p] := by
            refine Int.ModEq.add ?_ rfl
            exact Int.ModEq.pow (2 * m) x_equiv
        _ ≡ a ^ (2 * m) * b_inv ^ (2 * m) + 1 [ZMOD p] := by ring_nf;rfl
        _ ≡ a ^ (2 * m) * b_inv ^ (2 * m) + (b * b_inv) [ZMOD p] := by exact Int.ModEq.add rfl (id (Int.ModEq.symm hb_inv))
        _ ≡ a ^ (2 * m) * b_inv ^ (2 * m) + (b * b_inv) ^ (2 * m) [ZMOD p] := by
          have : b * b_inv ≡ 1 [ZMOD p] := hb_inv
          have : b ^ (2 * m) * b_inv ^ (2 * m) ≡ 1 [ZMOD p] := by
            rw [← mul_pow]
            sorry
          sorry
        _ ≡ a ^ (2 * m) * b_inv ^ (2 * m) + b ^ (2 * m) * b_inv ^ (2 * m) [ZMOD p] := by
          have pow_equiv : (b * b_inv) ^ (2 * m) = b ^ (2 * m) * b_inv ^ (2 * m) := by exact mul_pow (↑b) b_inv (2 * m)
          rw [pow_equiv]
        _ ≡ (a ^ (2 * m) + b ^ (2 * m)) * b_inv ^ (2 * m) [ZMOD p] := by
          have : a ^ (2 * m) + b ^ (2 * m) ≡ 0 [ZMOD p] := by exact hsum
          sorry
        _ ≡ 0 [ZMOD p] := by simpa using hsum.mul_right _
    set y := x ^ m with hy
    have y_sq : y ^ 2 ≡ -1 [ZMOD p] := by
      have : x ^ (2 * m) = (x ^ m) ^ 2 := by ring
      rw [this] at h_calc
      rw [← hy] at h_calc
      exact Int.ModEq.add_right_cancel' 1 h_calc
    have no_square : ∀ z : ZMod p, z ^ 2 ≠ -1 := by
      intro z hz
      have hp3 : p % 4 = 3 := by
        have : p ≡ 3 [ZMOD 4] := by exact hpa
        sorry
      have two_dvd : 2 ∣ p - 1 := by
        have : (p - 1) % 2 = 0 := by
          calc
            (p - 1) % 2 = (p % 2 + (2 - 1)) % 2 := by simp;omega
            _ = (1 + 1) % 2 := by simp;omega
            _ = 0 := by norm_num
        exact Nat.dvd_of_mod_eq_zero this
      have exp_eq : 2 * ((p - 1) / 2) = p - 1 := by
        exact Nat.mul_div_cancel' two_dvd
      have zpos : z ≠ 0 := by
        intro hz0
        rw [hz0] at hz
        simp at hz
        sorry
      have fermat : (z : ZMod p) ^ (p - 1) = 1 := by
        have : Fact (Nat.Prime p) := by exact { out := hp }
        apply ZMod.pow_card_sub_one_eq_one
        exact zpos
      have t1 : (z : ZMod p) ^ (p - 1) = (z ^ 2) ^ ((p - 1) / 2) := by exact Mathlib.Tactic.Ring.pow_nat (id (Eq.symm exp_eq)) hz (congrFun (congrArg HPow.hPow (id (Eq.symm hz))) ((p - 1) / 2))
      have t2 :  (z ^ 2) ^ ((p - 1) / 2) = (-1 : ZMod p) ^ ((p - 1) / 2) := by exact congrFun (congrArg HPow.hPow hz) ((p - 1) / 2)
      have t3 :  (-1 : ZMod p) ^ ((p - 1) / 2) = -1 := by sorry
      rw [t2] at t1
      rw [t3] at t1
      rw [t1] at fermat

      sorry

    sorry

--------------------------------------------------------------------------------------------------------
  -- Step 3: Prove p ∣ a similarly by swapping roles
  have p_dvd_a : p ∣ a := by
    by_contra hna
    have ha_coprime : p.Coprime a := by exact (Nat.Prime.coprime_iff_not_dvd hp).mpr hna
    have hinv : ∃ a', (a * a') ≡ 1 [ZMOD p] := by
      refine Int.mod_coprime ?_
      exact Nat.coprime_comm.mp ha_coprime
    obtain ⟨a_inv, ha_inv⟩ := hinv
    -- Define z ≡ b * a⁻¹ mod p
    set z := (b * a_inv) % p with z_def
    have z_equiv : z ≡ b * a_inv [ZMOD p] := by exact Int.mod_modEq (↑b * a_inv) ↑p
    have h_calc : z ^ (2 * m) + 1 ≡ 0 [ZMOD p] := by
      have hsum : a ^ (2 * m) + b ^ (2 * m) ≡ 0 [ZMOD p] := by
        rw [← hK]
        rw [← two_mul] at hdiv
        rw [← hK] at hdiv
        exact hdiv
      have b_equiv : b ≡ z * a [ZMOD p] := by
        calc b ≡ b * 1 [ZMOD p] := by aesop
          _ ≡ b * (a * a_inv) [ZMOD p] := by exact Int.ModEq.mul_left (↑b) (id (Int.ModEq.symm ha_inv))
          _ ≡ (b * a_inv) * a [ZMOD p] := by rw [← mul_assoc,mul_right_comm]
          _ ≡ z * a [ZMOD p] := by exact Int.ModEq.mul (id (Int.ModEq.symm z_equiv)) rfl
      calc z ^ (2 * m) + 1
        ≡ (b * a_inv) ^ (2 * m) + 1 [ZMOD p] := by
            refine Int.ModEq.add ?_ rfl
            exact Int.ModEq.pow (2 * m) z_equiv
        _ ≡ b ^ (2 * m) * a_inv ^ (2 * m) + 1 [ZMOD p] := by ring_nf;rfl
        _ ≡ b ^ (2 * m) * a_inv ^ (2 * m) + (a * a_inv) [ZMOD p] := by exact Int.ModEq.add rfl (id (Int.ModEq.symm ha_inv))
        _ ≡ b ^ (2 * m) * a_inv ^ (2 * m) + (a * a_inv) ^ (2 * m) [ZMOD p] := by
          have : a * a_inv ≡ 1 [ZMOD p] := ha_inv
          have : a ^ (2 * m) * a_inv ^ (2 * m) ≡ 1 [ZMOD p] := by
            rw [← mul_pow]
            sorry
          sorry
        _ ≡ b ^ (2 * m) * a_inv ^ (2 * m) + a ^ (2 * m) * a_inv ^ (2 * m) [ZMOD p] := by
          have pow_equiv : (a * a_inv) ^ (2 * m) = a ^ (2 * m) * a_inv ^ (2 * m) := by exact mul_pow (↑a) a_inv (2 * m)
          rw [pow_equiv]
        _ ≡ (b ^ (2 * m) + a ^ (2 * m)) * a_inv ^ (2 * m) [ZMOD p] := by
          have : a ^ (2 * m) + b ^ (2 * m) ≡ 0 [ZMOD p] := by exact hsum
          sorry
        _ ≡ 0 [ZMOD p] := by sorry
    set w := z ^ m with hw
    have w_sq : w ^ 2 ≡ -1 [ZMOD p] := by
      have : z ^ (2 * m) = (z ^ m) ^ 2 := by ring
      rw [this] at h_calc
      rw [← hw] at h_calc
      exact Int.ModEq.add_right_cancel' 1 h_calc
    have no_square : ∀ w : ZMod p, w ^ 2 ≠ -1 := by
      intro w hw
      have hp3 : p % 4 = 3 := by
        have : p ≡ 3 [ZMOD 4] := by exact hpa
        sorry
      have two_dvd : 2 ∣ p - 1 := by
        have : (p - 1) % 2 = 0 := by
          calc
            (p - 1) % 2 = (p % 2 + (2 - 1)) % 2 := by simp;omega
            _ = (1 + 1) % 2 := by simp;omega
            _ = 0 := by norm_num
        exact Nat.dvd_of_mod_eq_zero this
      have exp_eq : 2 * ((p - 1) / 2) = p - 1 := by
        exact Nat.mul_div_cancel' two_dvd
      have wpos : w ≠ 0 := by
        intro hw0
        rw [hw0] at hw
        simp at hw
        sorry
      have fermat : (w : ZMod p) ^ (p - 1) = 1 := by
        have : Fact (Nat.Prime p) := by exact { out := hp }
        apply ZMod.pow_card_sub_one_eq_one
        exact wpos
      have t1 : (w : ZMod p) ^ (p - 1) = (w ^ 2) ^ ((p - 1) / 2) := by exact Mathlib.Tactic.Ring.pow_nat (id (Eq.symm exp_eq)) hw (congrFun (congrArg HPow.hPow (id (Eq.symm hw))) ((p - 1) / 2))
      have t2 :  (w ^ 2) ^ ((p - 1) / 2) = (-1 : ZMod p) ^ ((p - 1) / 2) := by exact congrFun (congrArg HPow.hPow hw) ((p - 1) / 2)
      have t3 :  (-1 : ZMod p) ^ ((p - 1) / 2) = -1 := by sorry
      rw [t2] at t1
      rw [t3] at t1
      rw [t1] at fermat
      sorry
    sorry
  exact ⟨p_dvd_a, p_dvd_b⟩
