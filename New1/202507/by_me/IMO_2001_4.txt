import Mathlib

open Equiv Finset
open scoped Nat

/-
IMO 2001, Problem 4
Let n > 1 be an odd integer and let c₁, c₂, ..., cₙ be integers. For each permutation
a = (a₁, a₂, ..., aₙ) of {1, 2, ..., n}, define S(a) = ∑ cᵢaᵢ. Prove that there exist
two distinct permutations a and b such that n! divides S(a) - S(b).
-/

theorem IMO_2001_4 (n : ℕ) (c : Fin n → ℤ) (hn : Odd n ∧ 1 < n) :
    ∃ a b, a ≠ b ∧ (n ! : ℤ) ∣ ∑ i, c i * (((a:Perm (Fin n)) (i:Fin n):Fin n) + 1) - ∑ i, c i * (((b:Perm (Fin n)) (i:Fin n):Fin n) + 1) := by
  -- Define the sum function S(a) = ∑ cᵢ(aᵢ + 1)
  -- Note: We use (aᵢ + 1) because Fin n represents 0 to n-1, while problem uses 1 to n
  let S (a : Perm (Fin n)) : ℤ := ∑ i, c i * (a i + 1)

  -- Define a cyclic shift permutation: x ↦ x + k mod n
  let finCycle (k : Fin n) : Equiv.Perm (Fin n) :=
    { toFun := fun i ↦ i + k
      invFun := fun i ↦ i - k
      left_inv := fun i ↦ by haveI := NeZero.of_pos k.pos; simp
      right_inv := fun i ↦ by haveI := NeZero.of_pos k.pos; simp }

  -- Define the rotation operation on permutations: a ↦ a ∘ (finCycle i)
  let rotateDomain (i : Fin n) : Perm (Perm (Fin n)) :=
    { toFun := fun a ↦ a * finCycle i
      invFun := fun a ↦ a * (finCycle i)⁻¹
      left_inv := fun _ ↦ mul_inv_cancel_right _ _
      right_inv := fun _ ↦ inv_mul_cancel_right _ _ }

  -- Assume by contradiction that all S(a) are distinct mod n!
  by_contra h

  -- If all residues are distinct, then sum of residues equals sum of S(a) mod n!
  have sum_range_modEq_sum_of_contra (hS : ¬∃ a b, a ≠ b ∧ (n ! : ℤ) ∣ ∑ i, c i * (((a:Perm (Fin n)) (i:Fin n):Fin n) + 1) - ∑ i, c i * (((b:Perm (Fin n)) (i:Fin n):Fin n) + 1)) :
    n ! * ((n ! : ℤ) - 1) / 2 ≡ ∑ a, ∑ i, c i * (((a:Perm (Fin n)) (i:Fin n):Fin n) + 1) [ZMOD n !] := by
    -- Each S(a) mod n! is in [0, n!-1]
    have mir : ∀ a, S a % n ! ∈ Ico (0 : ℤ) n ! := fun a ↦ by
      rw [mem_Ico]; constructor
      · exact Int.emod_nonneg _ (by positivity)
      · exact Int.emod_lt_of_pos _ (by positivity)

    -- Map permutations to their residue values
    let f : Perm (Fin n) → Ico (0 : ℤ) n ! := fun a ↦ ⟨_, mir a⟩

    -- This mapping is bijective (since residues are distinct and cover all values)
    have bijf : Function.Bijective f := by
      rw [Fintype.bijective_iff_injective_and_card, Fintype.card_coe, Int.card_Ico, sub_zero,
        Int.toNat_natCast, Fintype.card_perm, Fintype.card_fin]; refine ⟨?_, rfl⟩
      contrapose! hS; unfold Function.Injective at hS; push_neg at hS; obtain ⟨a, b, he, hn⟩ := hS
      use a, b, hn; simp only [f, Subtype.mk.injEq] at he; exact Int.ModEq.dvd he.symm

    -- Create equivalence between permutations and residue values
    let e : Perm (Fin n) ≃ Ico (0 : ℤ) n ! := ofBijective _ bijf

    -- Show sum of residues equals sum of S(a) mod n!
    change _ % _ = _ % _; rw [sum_int_mod]; congr 1
    change _ = ∑ i, (e i).1; rw [Equiv.sum_comp]
    change _ = ∑ i : { x // x ∈ _ }, id i.1; simp_rw [sum_coe_sort, id_eq]

    -- Represent Ico set as range of natural numbers
    have Ico_eq : Ico (0 : ℤ) n ! = (range n !).map ⟨_, Nat.cast_injective⟩ := by
      ext i; simp_rw [mem_Ico, mem_map, mem_range, Function.Embedding.coeFn_mk]
      constructor <;> intro h
      · lift i to ℕ using h.1; rw [Nat.cast_lt] at h; simp [h.2]
      · obtain ⟨z, lz, rfl⟩ := h; simp [lz]

    -- Sum of residues is sum from 0 to n!-1 = n!(n!-1)/2
    rw [Ico_eq, sum_map, Function.Embedding.coeFn_mk, ← Nat.cast_sum, sum_range_id]
    change _ = ((_ : ℕ) : ℤ) / (2 : ℕ)
    rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pred (Nat.factorial_pos n)]
  -- Key combinatorial identity: sum over permutations of aᵢ is (n-1)! * n(n+1)/2
  have sum_perm_add_one {i : Fin n} (hn : 1 ≤ n) :
    ∑ a : Perm (Fin n), ((a i).1 + 1) = (n - 1)! * (n * (n + 1) / 2) := by
    rw [← (rotateDomain (-i)).sum_comp]  -- Use rotation to simplify sum
    swap; · simp_rw [coe_univ, Set.subset_univ]
    rw [le_iff_exists_add'] at hn; obtain ⟨n, rfl⟩ := hn
    simp_rw [rotateDomain, coe_fn_mk, Perm.coe_mul, Function.comp_apply, finCycle,
      univ_perm_fin_succ, sum_map, coe_toEmbedding, Fintype.sum_prod_type,
      add_tsub_cancel_right]
    simp only [Nat.succ_eq_add_one, sub_neg_eq_add, coe_fn_mk, add_neg_cancel,
      Perm.decomposeFin_symm_apply_zero, sum_const, card_univ, smul_eq_mul]
    have es := sum_range_add id 1 (n + 1)
    simp_rw [id_eq, sum_range_one, zero_add, add_comm 1] at es
    have eq1 : Fintype.card (Equiv.Perm (Fin n)) = Nat.factorial n := by
      rw [Fintype.card_perm]; simp
    simp_rw [eq1]
    have eq2 : ∑ (x:Fin (n+1)), n ! * (↑x + 1) = n ! * (∑ (x:Fin (n+1)), (↑x + 1:ℕ)) := by
      simp [Finset.mul_sum]
    rw [eq2, Fin.sum_univ_eq_sum_range (· + 1), ← es, sum_range_id,
        add_tsub_cancel_right, mul_comm]
    ring_nf

  -- Sum of S(a) over all permutations is ≡0 mod n! (uses n odd)
  have sum_modEq_zero_of_odd (hn : Odd n) : ∑ a, ∑ i, c i * (((a:Perm (Fin n)) (i:Fin n):Fin n) + 1) ≡ 0 [ZMOD n !] := by
    rw [sum_comm]  -- Switch summation order
    conv_lhs => enter [2, i, 2, a]; rw [← Nat.cast_one, ← Nat.cast_add]
    simp_rw [← mul_sum, ← Nat.cast_sum]
    -- Apply combinatorial identity
    have eqv : ∀ i, c i * ↑(∑ a : Perm (Fin n), ((a i).1 + 1)) =
        c i * ((n - 1)! * (n * (n + 1) / 2) : ℕ) := fun i ↦ by
          rw [sum_perm_add_one hn.pos]
    rw [sum_congr rfl fun i _ ↦ eqv i, ← sum_mul,
        Nat.mul_div_assoc _ (hn.add_odd odd_one).two_dvd, ← mul_assoc,
        mul_comm _ n, Nat.mul_factorial_pred hn.pos.ne', Nat.cast_mul,
        ← mul_assoc, ← mul_rotate]
    -- Result is multiple of n!, so ≡0 mod n!
    exact (Int.dvd_mul_left ..).modEq_zero_int

  -- Combine results: sum of residues ≡ sum S(a) ≡ 0 mod n!
  have key := (sum_range_modEq_sum_of_contra h).trans (sum_modEq_zero_of_odd hn.1)
  rw [Int.modEq_zero_iff_dvd, dvd_def] at key; obtain ⟨c, hc⟩ := key

  -- n! is even for n > 1
  have feven : 2 ∣ (n ! : ℤ) := mod_cast Nat.dvd_factorial zero_lt_two hn.2

  -- Factor out 2 in the equation
  nth_rw 3 [← Int.ediv_mul_cancel feven] at hc
  rw [mul_comm, Int.mul_ediv_assoc _ feven, mul_rotate] at hc

  -- Since n! > 0 and divisible by 2, (n!)/2 > 0
  have halfpos : 0 < (n ! : ℤ) / 2 :=
    Int.ediv_pos_of_pos_of_dvd (by positivity) zero_le_two feven

  -- Simplify the equation
  rw [mul_left_inj' halfpos.ne', sub_eq_iff_eq_add] at hc

  -- Show n! is even leads to contradiction
  rw [← even_iff_two_dvd, ← Int.not_odd_iff_even] at feven
  exact feven ⟨_, hc⟩
