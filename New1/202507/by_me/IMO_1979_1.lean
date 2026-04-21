import Mathlib

set_option maxRecDepth 500000
set_option maxHeartbeats 5000000
/-
IMO 1979, Problem 1
Suppose that p and q are positive integers such that
  p / q = 1 - 1/2 + 1/3 - 1/4 + ... - 1/1318 + 1/1319.
Prove that p is divisible by 1979.
-/


theorem imo1979_p1 (p q : ℤ) (hp : 0 < p) (hq : 0 < q)
    (h : (p : ℚ) / q = ∑ i ∈ Finset.range 1319, (-1 : ℚ)^i / (i + 1)) :
    1979 ∣ p := by
  have lemma3 : ∑ i ∈ Finset.range 1319, (-(1:ℚ))^i / (i + 1) =
      ∑ i ∈ Finset.range 1319, (1:ℚ) / (i + 1) -
         2 * ∑ i ∈ Finset.range 659, (1:ℚ) / (2 * (i + 1)) := by
    -- Split the sum into even and odd i
    have h2 := Finset.sum_filter_add_sum_filter_not
            (Finset.range 1319) (Even ·) (λ i ↦ (1:ℚ) / (i + 1))
    rw [←h2]
    -- Define an embedding g : ℕ ↪ ℕ mapping i ↦ 2i + 1, for odd indices
    let g : ℕ ↪ ℕ :=
      ⟨fun x ↦ 2 * x + 1,
      by intro a b hab; dsimp at hab; omega⟩
    -- Show that mapping g over Finset.range 659 gives exactly the odd indices < 1319
    have h4 : (Finset.range 659).map g =
          (Finset.range 1319).filter (fun x ↦ ¬Even x) := by
      ext a
      unfold g
      rw [Finset.mem_map, Function.Embedding.coeFn_mk,
          Finset.mem_filter, Finset.mem_range]
      constructor
      · intro ha
        obtain ⟨b, hb1, hb2⟩ := ha
        rw [Finset.mem_range] at hb1
        rw [←hb2]
        constructor
        · omega  -- show 2b+1 < 1319
        · exact Nat.not_even_iff_odd.mpr ⟨b, rfl⟩  -- 2b+1 is odd
      · rintro ⟨ha1, ha2⟩
        have h5 : Odd a := Nat.not_even_iff_odd.mp ha2
        obtain ⟨r, hr⟩ := h5
        use r
        constructor
        · rw [Finset.mem_range]; omega
        · exact hr.symm
    -- Show that 1 / (2(i+1)) = 1 / (2i + 1 + 1) for odd numbers
    have h5 : ∑ i ∈ Finset.range 659, 1 / (2 * ((i:ℚ) + 1))
        = ∑ i ∈ Finset.range 659, (1 / (((g i):ℚ) + 1)) := by
      apply Finset.sum_congr rfl
      intro x _
      field_simp [g]; ring
    -- Rewrite sum over mapped g as a sum over odd indices
    have h6 := Finset.sum_map (Finset.range 659) g (fun j ↦ 1 / ((j:ℚ) + 1))
    -- Show sum over odd indices equals sum over 1/(2(i+1)) for i in 0..658
    have h3 :
      ∑ x ∈ Finset.filter (fun x ↦ ¬Even x) (Finset.range 1319),
      1 / ((x:ℚ) + 1) =
        ∑ i ∈ Finset.range 659, 1 / (2 * ((i:ℚ) + 1)) := by
      rw [h5]
      rw [←h6, h4]
       -- Now write full harmonic sum minus twice the odd part
    rw [h3, two_mul, add_sub_add_right_eq_sub]
    rw [←h3, ←h4, h6, ←h5, ←h3]
  -- Show the sum over even indices has sign +1: (-1)^i = 1 if i even
    have h7 :
    ∑ i ∈ Finset.filter (fun x ↦ Even x) (Finset.range 1319), 1 / ((i:ℚ) + 1) =
      ∑ i ∈ Finset.filter (fun x ↦ Even x) (Finset.range 1319),
        (-1 : ℚ)^i / ((i:ℚ) + 1) := by
      apply Finset.sum_congr rfl
      intro x hx
      rw [Finset.mem_filter] at hx
      have h9: (-1 : ℚ)^x = 1 := Even.neg_one_pow hx.2
      rw [h9]
    rw [h7]; clear h7
    -- Turn subtraction into addition of negative
    rw [Rat.sub_eq_add_neg, ←Finset.sum_neg_distrib]
     -- Show the sum over odd i: (-1)^i = -1 ⇒ (-1)^i / (i+1) = -1/(i+1)
    have h10 : ∑ x ∈ Finset.filter (fun x ↦ ¬Even x) (Finset.range 1319),
                -(1 / ((x:ℚ) + 1)) =
                ∑ x ∈ Finset.filter (fun x ↦ ¬Even x) (Finset.range 1319),
                (-1 : ℚ)^x / ((x:ℚ) + 1) := by
      apply Finset.sum_congr rfl
      intro x hx
      rw [Finset.mem_filter] at hx
      have h9: (-1 : ℚ)^x = -1 := Odd.neg_one_pow (Nat.not_even_iff_odd.mp hx.2)
      rw [h9]
      field_simp
    -- Final identity: sum over full range with (-1)^i / (i+1) equals harmonic sum minus 2×odd part
    rw [h10, Finset.sum_filter_add_sum_filter_not]

  have lemma4 (n m : ℕ) (f : ℕ → ℚ) :
      ∑ i ∈ Finset.Ico n (n + 2 * m), f i =
      ∑ i ∈ Finset.range m, (f (n + i) + f (n + (2 * m - 1 - i))) := by
  -- Lemma: The sum over an interval of 2m terms can be regrouped as m symmetric pairs.
    have h1 : ∑ i ∈ Finset.Ico n (n + 2 * m), f i =
              (∑ i ∈ Finset.Ico n (n + m), f i) +
              (∑ i ∈ Finset.Ico (n + m) (n + 2 * m), f i) := by
      -- Split the full Ico sum into two halves: from n to n+m, and from n+m to n+2m.
      have hmn : n ≤ n + m := Nat.le_add_right n m
      have hnk : n + m ≤ n + 2 * m := by omega
      exact (Finset.sum_Ico_consecutive (fun i ↦ f i) hmn hnk).symm
    rw [h1]; clear h1
    simp only [Finset.sum_Ico_eq_sum_range, add_tsub_cancel_left]
    rw [Finset.sum_add_distrib, add_right_inj]
    rw [show n + 2 * m - (n + m) = m by omega]
    -- Reduce both halves to Finset.range and prepare to reflect the second half.
    have h2 : ∀ i ∈ Finset.range m, f (n + (2 * m - 1 - i)) = f (n + m + (m - 1 - i)) := by
    -- Express the second half in terms of m + offset using symmetry of the interval.
      intro i hi
      rw [Finset.mem_range] at hi
      apply congr_arg
      omega
    rw [Finset.sum_congr rfl h2]
    let g i := f (n + m + i)
    -- Define the reflected index mapping.
    rw [Finset.sum_range_reflect g]
    -- Apply reflection identity over Finset.range: ∑ f(i) = ∑ f(m - 1 - i)
  have lemma9' (i : ℕ) (hi : i ∈ Finset.range 330) :
      (((∏ j ∈ Finset.range 330,
          (660 + j) * (1319 - j)):ℕ):ℚ) / ((660 + (i:ℚ)) * (1319 - (i:ℚ)))
        = ∏ j ∈ (Finset.range 330).erase i, (660 + j) * (1319 - j) := by
     -- Lemma: remove a factor from product by dividing the full product by the i-th term.
    rw [←Finset.prod_erase_mul _ _ hi]
    rw [Finset.mem_range] at hi
    push_cast
    have h1 : (((1319 - i):ℕ):ℚ) = 1319 - (i:ℚ) := by
     -- Cast subtraction in ℕ to ℚ properly.
      have : i ≤ 1319 := by omega
      simp_all only [Nat.cast_sub, Nat.cast_ofNat]
    rw [h1, mul_div_assoc]
    have h2 : ((660 + (i:ℚ)) * (1319 - (i:ℚ))) /
                ((660 + (i:ℚ)) * (1319 - (i:ℚ))) = 1 := by
     -- Simplify a rational expression of the form a / a = 1
      have h3 : (660 + (i:ℚ)) * (1319 - (i:ℚ)) ≠ 0 := by
      -- Show denominator is non-zero
        have h5 : (i: ℚ) < 330 := by norm_cast
        nlinarith
      exact div_self h3
    rw [h2, mul_one]
   -- Final identity: Full product divided by i-th term = product over others

  have lemma9 :
      (∑ i ∈ Finset.range 330, 1 / ((660 + (i:ℚ)) * (1319 - (i:ℚ)))) *
        (((∏ j ∈ Finset.range 330, (660 + j) * (1319 - j)):ℕ):ℚ) =
      (∑ i ∈ Finset.range 330, ∏ j ∈ (Finset.range 330).erase i,
          (660 + j) * (1319 - j)) := by
  -- Main lemma: Multiply each 1/term by full product ⇒ sum of all partial products
    simp_rw [Finset.sum_mul, div_mul_eq_mul_div, one_mul]
    -- Distribute multiplication over the sum, rearrange terms
    rw [Finset.sum_congr rfl lemma9']
    -- Apply lemma9' to replace the division expression with the erased product
    push_cast
    rfl


  rw [lemma3] at h
  -- Apply lemma3 to rewrite the original alternating sum
  have h1 : 2 * ∑ i ∈ Finset.range 659, 1 / (2 * ((i:ℚ) + 1)) =
              ∑ i ∈ Finset.range 659, 1 / ((i:ℚ) + 1) := by
  -- Prove that multiplying each term in the sum by 2 cancels the denominator 2
    rw [Finset.mul_sum, Finset.sum_congr rfl]
    intro x _
    field_simp
  rw [h1] at h; clear h1
  -- Substitute into h and simplify
  have h2 : Disjoint (Finset.range 659) (Finset.Ico 659 1319) := by
  -- Show the two index sets 0..658 and 659..1318 are disjoint
    rw [Finset.disjoint_left]
    intro a ha ha1
    rw [Finset.mem_range] at ha
    rw [Finset.mem_Ico] at ha1
    omega
  have h3 : Finset.range 1319 =
      Finset.disjUnion (Finset.range 659) (Finset.Ico 659 1319) h2 := by
  -- Express 0..1318 as disjoint union of 0..658 and 659..1318
    ext a
    rw [Finset.mem_range, Finset.disjUnion_eq_union, Finset.mem_union,
        Finset.mem_range, Finset.mem_Ico]
    omega
  rw [h3] at h; clear h3
  -- Apply this decomposition to the sum
  rw [Finset.sum_disjUnion, add_sub_cancel_left] at h; clear h2
  -- The full sum minus half equals the other half ⇒ remove the even-index part
  rw [lemma4 659 330] at h
  -- Apply symmetry lemma to rewrite sum from 659 to 1318 into symmetric pairs
  have h4 :
    ∀ i ∈ Finset.range 330,
      1 / ((((659 + i):ℕ):ℚ) + 1) + 1 / ((((659 + (2 * 330 - 1 - i)):ℕ):ℚ) + 1) =
      1979 / ((660 + (i:ℚ)) * (1319 - (i:ℚ))) := by
   -- Main identity: two symmetric terms add to 1979 over a product
    intro i hi
    rw [Finset.mem_range] at hi
    have h5 : (((659 + i) : ℕ) : ℚ) + 1 = 660 + (i : ℚ) := by
     -- First term becomes 660 + i
      push_cast; linarith
    have h6 : (((659 + (2 * 330 - 1 - i)):ℕ):ℚ) + 1 = 1319 - (i:ℚ) := by
    -- Second symmetric term becomes 1319 - i
      rw [show 2 * 330 - 1 - i = 659 - i by omega]
      rw [show 659 + (659 - i) = 1318 - i by omega]
      have h10 : (((1318 - i):ℕ):ℚ) = 1318 - ↑i := by
        have : i ≤ 1318 := by omega
        rw [Nat.cast_sub this]
        rfl
      rw [h10]
      ring
    rw [h5, h6]; clear h5 h6
    -- Both terms now simplified to desired forms
    have : (1319 : ℚ) - i ≠ 0 := by
    -- Show denominator is nonzero
      have h8 : 1319 ≠ i := by omega
      intro H
      have h9 : 1319 = (i : ℚ) := by linarith
      norm_cast at h9
    field_simp; norm_num1
  -- Prove the identity using algebra and simplification
  rw [Finset.sum_congr rfl h4] at h; clear h4
  -- Replace the sum with new expressions involving 1979
  rw [show (1979 : ℚ) = 1979 * 1 by simp +arith] at h
  simp_rw [mul_div_assoc] at h
  rw [←Finset.mul_sum] at h
  -- Combine the 1979 and denominator product into one expression
  let s : ℕ := ∏ i ∈ Finset.range 330, (660 + i) * (1319 - i)
  -- Define s as the full product of the symmetric denominators

  let sq := (s : ℚ)
  -- Let sq be s lifted to ℚ
  have hpp : Nat.Prime 1979 := by norm_num1
 -- 1979 is prime
  have hsqp : ¬ 1979 ∣ s := by
  -- Show 1979 does not divide s
    have h30 : ∀ i ∈ Finset.range 330, ¬ 1979 ∣ (660 + i) * (1319 - i) := fun i hi ↦ by
      rw [Finset.mem_range] at hi
      intro H
      have := (Nat.Prime.dvd_mul hpp).mp H
      omega
    exact Prime.not_dvd_finset_prod (Nat.prime_iff.mp hpp) h30
  obtain ⟨p', rfl⟩ := Int.eq_ofNat_of_zero_le (le_of_lt hp)
  obtain ⟨q', rfl⟩ := Int.eq_ofNat_of_zero_le (le_of_lt hq)
  simp only [Int.cast_natCast] at h
  -- Rewrite p and q as natural numbers and cast to ℚ
  suffices H : 1979 ∣ p' from Int.ofNat_dvd.mpr H
  -- Reduce the goal to showing 1979 divides p'
  have hqq0 : (q':ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp (Int.natCast_pos.mp hq))
    -- Ensure q' ≠ 0 to multiply through
  rw [div_eq_iff hqq0] at h
  apply_fun (· * sq) at h
  -- Clear denominators by multiplying both sides by sq
  have h41 :
     (1979 * ∑ i ∈ Finset.range 330, 1 / ((660 + (i:ℚ)) * (1319 - (i:ℚ)))) * (q':ℚ) * sq
     = 1979 * (q':ℚ) *
        ((∑ i ∈ Finset.range 330, 1 / ((660 + (i:ℚ)) * (1319 - (i:ℚ)))) * sq) := by
   ac_rfl
   -- Rearranged by associativity and commutativity
  rw [h41] at h; clear h41
  rw [lemma9] at h
  -- Apply pre-proved lemma9 to express RHS as sum of partial products
  rw [← Nat.cast_mul, show (1979:ℚ) = ((1979:ℕ):ℚ) by rfl,
      ← Nat.cast_mul, ← Nat.cast_mul] at h
  replace h := Nat.cast_inj.mp h
  -- Cast both sides back to ℕ and compare as natural numbers
  rw [Nat.mul_assoc] at h
  have h20 : 1979 ∣ p' * s :=
    ⟨(q' * ∑ i ∈ Finset.range 330,
       ∏ j ∈ Finset.erase (Finset.range 330) i, (660 + j) * (1319 - j)),
     h⟩
  -- Conclude that 1979 divides p' * s
  have : Nat.Coprime 1979 s := (Nat.Prime.coprime_iff_not_dvd hpp).mpr hsqp
  -- Since 1979 ∤ s and 1979 is prime ⇒ 1979 ⊥ s
  exact (Nat.Coprime.dvd_mul_right this).mp h20
