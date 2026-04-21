import Mathlib
set_option maxHeartbeats 0
/-
Theorem: For a function f defined as the sum of floor functions involving √2008 and √2009,
there are infinitely many odd values and infinitely many even values of f(n)
Specifically, for any M, there exists n > M with f(n) odd, and similarly for even values
-/
theorem padic_thm3 (f : ℕ → ℕ)
(hf: ∀ n, f n = ⌊2 ^ n * Real.sqrt 2008⌋ + ⌊2 ^ n * Real.sqrt 2009⌋) :
∀ M, ∃ n > M, Odd (f n) ∧ ∀ M, ∃ n > M, Even (f n) := by
  -- First part: prove there are infinitely many odd values
  have hm1:∀ M, ∃ n > M, Odd (f n) :=by
    -- Assume the contrary
    by_contra w
    simp at w
    -- Get the point after which all values are even
    obtain⟨x,hx⟩:=w
    -- Define auxiliary function g(n)
    let g n:=⌊2 ^ n * Real.sqrt 2008⌋ - ⌊2 ^ n * Real.sqrt 2009⌋
    -- Key recurrence relation for g
    have h1:∀n≥x,g (n+1)=2*g n:=by
      intro n hx'
      -- Prove the absolute difference is ≤ 1
      have t1:abs (g (n+1) - 2*g n)≤1:=by
        unfold g
        -- Various technical lemmas about floor functions
        have u1:⌊2 ^ (n + 1) * √2008⌋ - ⌊2 ^ (n + 1) * √2009⌋ - 2 * (⌊2 ^ n * √2008⌋ - ⌊2 ^ n * √2009⌋)=(⌊2 ^ (n + 1) * √2008⌋ - 2 * (⌊2 ^ n * √2008⌋))-(⌊2 ^ (n + 1) * √2009⌋  - 2*⌊2 ^ n * √2009⌋):=by ring
        have u2(m:ℝ):⌊m+m⌋≥⌊m⌋+⌊m⌋:=by exact Int.le_floor_add m m
        simp only[← two_mul] at u2
        let r1:=u2 (2 ^ n * √2008)
        rw[← mul_assoc] at r1
        nth_rw 1 [show (2:ℝ)=2^1 by ring] at r1
        rw[← pow_add,add_comm] at r1
        let r2:=u2 (2 ^ n * √2009)
        rw[← mul_assoc] at r2
        nth_rw 1 [show (2:ℝ)=2^1 by ring] at r2
        rw[← pow_add,add_comm] at r2
        have u3'(m:ℝ):⌊2*m⌋=⌊m⌋+⌊m+2⁻¹⌋:=by
          let r := m - ⌊m⌋
          by_cases h : r < 0.5
          ·
            have u1: 2 * m = 2 * ⌊m⌋ + 2 * r := by ring
            have u2: r ≥ 0 ∧ 2 * r < 1:=⟨by simp[r],by linarith⟩
            have u3: ⌊2*r⌋=0 := by simp[u2]
            have u4: ⌊2 * m ⌋= ⌊2 * ⌊m⌋ + 2 * r ⌋:= by exact congrArg Int.floor u1
            have u5: ⌊2 * ⌊m⌋ + 2 * r ⌋ = 2 * ⌊m⌋ + ⌊ 2 * r ⌋:= by
              norm_cast
              apply Int.floor_intCast_add ( (2:ℤ) * (⌊m⌋:ℤ)) (2*r)
            have u6: ⌊m⌋ = ⌊m + 0.5⌋:= by
              refine Eq.symm (Int.floor_eq_on_Ico ⌊m⌋ (m + 0.5) ?_)
              unfold Set.Ico
              simp
              refine⟨by nlinarith[Int.floor_le m],by linarith⟩
            rw[u4,u5,u3,u6]
            simp[two_mul]
            rw[show (0.5:ℝ)=2⁻¹ by ring]
          ·
            push_neg at h
            have u1: 2 * m = 2 * ⌊m⌋ + 2 * r := by ring
            have u2: 2 > 2 * r ∧ 2 * r ≥ 1:=⟨by simp[r, Int.fract_lt_one],by linarith⟩
            have u3: ⌊2*r⌋=1 :=Int.floor_eq_iff.mpr (by ring_nf;rw[mul_comm];tauto)
            have u4: ⌊2 * m ⌋= ⌊2 * ⌊m⌋ + 2 * r ⌋:= by exact congrArg Int.floor u1
            have u5: ⌊2 * ⌊m⌋ + 2 * r ⌋ = 2 * ⌊m⌋ + ⌊ 2 * r ⌋:= by
              norm_cast
              apply Int.floor_intCast_add ( (2:ℤ) * (⌊m⌋:ℤ)) (2*r)
            have u6:⌊1+m⌋ = ⌊m + 0.5⌋:= by
              refine Eq.symm (Int.floor_eq_on_Ico ⌊1 + m⌋ (m + 0.5) ?_)
              unfold Set.Ico
              simp
              rw[add_comm,Int.floor_add_one,add_comm]
              simp
              refine⟨by nlinarith[Int.floor_le m],by linarith⟩
            have r0:1+⌊m⌋=⌊1+m⌋:=by rw[add_comm,← Int.floor_add_one,add_comm]
            rw[u4,u5,u3,show (2⁻¹:ℝ)=0.5 by ring,← u6,← r0]
            ring
        have u3: ⌊2 ^ (n + 1) * √2008⌋-2 * (⌊2 ^ n * √2008⌋)≤1:=by
          simp[pow_add,mul_comm,mul_assoc,u3']
          nth_rw 1 [two_mul]
          have r0(m:ℝ):1+⌊m⌋=⌊1+m⌋:=by rw[add_comm,← Int.floor_add_one,add_comm]
          have r1:1 + (⌊2 ^ n * √2008⌋)=⌊2 ^ n * √2008+1⌋:=by rw[add_comm];exact Eq.symm (Int.floor_add_one (2 ^ n * √2008))
          rw[← add_assoc,r1]
          have r2:⌊2 ^ n * √2008 + 2⁻¹⌋ ≤ ⌊2 ^ n * √2008 + 1⌋:=Int.floor_le_floor (by linarith)
          omega
        have u4: ⌊2 ^ (n + 1) * √2009⌋-2 * (⌊2 ^ n * √2009⌋)≤1:=by
          simp[pow_add,mul_comm,mul_assoc,u3']
          nth_rw 1 [two_mul]
          have r1:1 + (⌊2 ^ n * √2009⌋)=⌊2 ^ n * √2009+1⌋:=by rw[add_comm];exact Eq.symm (Int.floor_add_one (2 ^ n * √2009))
          rw[← add_assoc,r1]
          have r2:⌊2 ^ n * √2009 + 2⁻¹⌋ ≤ ⌊2 ^ n * √2009 + 1⌋:=Int.floor_le_floor (by linarith)
          omega
        rw[u1]
        let A:=⌊2 ^ (n + 1) * √2008⌋ - 2 * ⌊2 ^ n * √2008⌋
        let B:=⌊2 ^ (n + 1) * √2009⌋ - 2 * ⌊2 ^ n * √2009⌋
        have hA:⌊2 ^ (n + 1) * √2008⌋ - 2 * ⌊2 ^ n * √2008⌋=A:=rfl
        have hB:⌊2 ^ (n + 1) * √2009⌋ - 2 * ⌊2 ^ n * √2009⌋=B:=rfl
        simp[hA] at u3
        simp[hB] at u4
        by_cases H:A≥B
        ·
          simp[hA,hB]
          have r1:|A - B|=A-B:=abs_of_nonneg (by omega)
          rw[r1]
          omega
        ·
          simp[hA,hB]
          have r2:|A - B|=abs (B-A):=by exact abs_sub_comm A B
          have r1:abs (B-A)=B-A:=abs_of_nonneg (by omega)
          rw[r2,r1]
          omega
      -- Case analysis based on possible values
      have u1:-1≤g (n + 1) - 2 * g n∧g (n + 1) - 2 * g n≤1:=by exact abs_le.mp t1
      have u2:g (n + 1) - 2 * g n=-1∨g (n + 1) - 2 * g n=0∨g (n + 1) - 2 * g n=1:=by omega
      cases u2
      case inl H=>
        -- First case leads to contradiction
        let r:=hx (n+1) (by omega)
        have r1:Even (2*⌊2 ^ (n+1) * √2009⌋):=by exact even_two_mul ⌊2 ^ (n+1) * √2009⌋
        have r2:Even (f (n+1) - (2*⌊2 ^ (n+1) * √2009⌋)):=by refine Even.sub (by simp;exact r) r1
        simp[hf] at r2
        have r3:⌊2 ^ (n + 1) * √2008⌋ + ⌊2 ^ (n + 1) * √2009⌋ - 2 * ⌊2 ^ (n+1) * √2009⌋=g (n+1) :=by unfold g;ring
        rw[r3] at r2
        have r4:Even (g (n + 1) - 2 * g n):=by refine Even.sub r2 (by exact even_two_mul (g n))
        simp[H] at r4
      case inr H=>
        -- Other cases also lead to contradiction
        cases H
        case inl H1=>
          omega
        case inr H1=>
          let r:=hx (n+1) (by omega)
          have r1:Even (2*⌊2 ^ (n+1) * √2009⌋):=by exact even_two_mul ⌊2 ^ (n+1) * √2009⌋
          have r2:Even (f (n+1) - (2*⌊2 ^ (n+1) * √2009⌋)):=by refine Even.sub (by simp;exact r) r1
          simp[hf] at r2
          have r3:⌊2 ^ (n + 1) * √2008⌋ + ⌊2 ^ (n + 1) * √2009⌋ - 2 * ⌊2 ^ (n+1) * √2009⌋=g (n+1) :=by unfold g;ring
          rw[r3] at r2
          have r4:Even (g (n + 1) - 2 * g n):=by refine Even.sub r2 (by exact even_two_mul (g n))
          simp[H1] at r4
    -- General form of g(n)
    have h2:∀n≥x,g (n+1)=2^(n-x+1)*(g x):=by
      apply Nat.le_induction
      {
        simp
        rw [h1]
        simp
      }
      {
        intro n hn heq
        rw [h1,heq]
        ring_nf
        nth_rewrite 2 [mul_assoc]
        rw [← pow_succ]
        rw [add_comm]
        repeat rw [pow_add]
        simp
        rw [add_tsub_assoc_of_le]
        rw [pow_add]
        simp
        rw [← mul_assoc,← mul_assoc]
        ring
        omega
        omega
      }
    -- Define another auxiliary function g1
    let g1 n:=⌊2 ^ (n+1) * Real.sqrt 2008⌋-⌊2^(n+1)*(Real.sqrt 2009+2^(-(x:ℝ))*g x)⌋
    -- Relation between g1 and g
    have h3:∀n≥x,g1 n=g (n+1)-2^(n-x+1)*(g x):=by
      simp
      intro n hn
      unfold g1 g
      simp
      rw [sub_sub, sub_right_inj, ← sub_left_inj,mul_add,pow_add, add_comm,
        sub_eq_add_neg, ← Nat.sub_add_cancel hn,Nat.sub_add_cancel hn, pow_one, mul_comm]
      have h_coeff : (2:ℝ) ^ (-(x : ℝ)) * (2 ^ n * 2) = 2 ^ (n - x + 1) := by
        rw [pow_add]
        ring_nf
        simp
        norm_cast
        simp
        refine (inv_mul_eq_iff_eq_mul₀ ?_).mpr ?_
        simp
        exact Eq.symm (pow_mul_pow_sub 2 hn)
      rw [mul_right_comm,h_coeff,mul_comm, add_comm]
      set k : ℝ := (⌊(2:ℝ)^x * √2008⌋ - ⌊(2:ℝ)^x * √2009⌋) * (2:ℝ)^(n - x + 1) with hk
      have hk_int : ∃ (z : ℤ), (z : ℝ) = k := by
        let D : ℤ := ⌊(2:ℝ)^x * √2008⌋ - ⌊(2:ℝ)^x * √2009⌋
        let z : ℤ := D * (2^(n - x + 1) : ℤ)
        use z
        show (z : ℝ) = k
        simp [z, D]
        rw [hk]
      have floor_add : ∀ (a : ℤ) (k : ℝ), (⌊a + k⌋) = ⌊k⌋ + a := by
        intros a k
        simp
        ring
      obtain ⟨e,he⟩:=hk_int
      have t:⌊e + 2 ^ n * 2 * √2009⌋=⌊2 ^ n * 2 * √2009⌋+e:=by
        exact floor_add _ _
      rw [← he,t]
      rw [hk] at he
      norm_cast at he
      rw [he]
      simp
      ring
    -- Prove g1 is zero for large n
    have h4:∀n≥x,g1 n=0:=by
      simp
      intro n hn
      rw [h3,h2]
      simp
      omega
      omega
    -- Helper lemma about floor functions
    have helper_le (a b : ℝ) (h : ∃x:ℕ,∀ (n : ℕ) (hn:n≥x), ⌊(2^n : ℝ) * a⌋ = ⌊(2^n : ℝ) * b⌋) : a ≤ b := by
      obtain⟨x,h⟩:=h
      by_contra h_not_le
      push_neg at h_not_le
      let d := a - b
      have hd_pos : 0 < d := sub_pos.mpr h_not_le
      have h_pow:∃n,2^n > 1/d:=by refine pow_unbounded_of_one_lt (1 / d) (by linarith)
      obtain⟨m,hm⟩:=h_pow
      have h_pow':∃n,(2^n > 1/d)∧n≥x:=by
        use (m+x)
        constructor
        rw[pow_add]
        have t1:(2^x:ℝ)≥(1:ℝ):=by refine one_le_pow₀ (by linarith)
        have t2:(2^m)*(2^x)>(1/d )*1:=by refine mul_lt_mul_of_pos_of_nonneg' hm t1 (by linarith) (by refine pow_nonneg (by linarith) m)
        all_goals linarith
      obtain ⟨n, hn0,hn1⟩ := h_pow'
      have h_gt_one : 1 < (2^n : ℝ) * d := by exact (mul_inv_lt_iff₀ hd_pos).mp hn0
      have h_diff : 1 < (2^n : ℝ) * a - (2^n : ℝ) * b := by
        rw[← mul_sub]
        rw[show a-b=d by rfl]
        nlinarith
      have floor_lt : ⌊(2^n : ℝ) * b⌋ < ⌊(2^n : ℝ) * a⌋ := by
        let t:=(2^n : ℝ) * a - (2^n : ℝ) * b
        have h4:t>1:= h_diff
        have h6:1≤t:= by nlinarith
        have h5:⌊t⌋≥(1):= by refine Int.le_floor.mpr (by simp;exact h6)
        have h7:⌊(2^n : ℝ) * b⌋+⌊t⌋≤⌊(2^n : ℝ) * b+t⌋:=Int.le_floor_add (2 ^ n * b) t
        rw[show (2^n : ℝ) * b+t=(2^n : ℝ) * a by exact add_sub_cancel (2 ^ n * b) (2 ^ n * a)] at h7
        nlinarith
      have h':=h n
      omega
    -- Deduce equality of the square roots
    have h5:∃(x:ℕ),∀n≥x,Real.sqrt 2008=Real.sqrt 2009+2^(-(x:ℝ))*g x:=by
      unfold g1 at h4
      have r0:∃x,∀n≥x, ⌊2 ^ n  * (2*√2008)⌋ = ⌊2 ^ n * (2*((√2009 + 2 ^ (-↑x:ℝ) * ((g x):ℝ))))⌋:=by
        use x
        intro n hx
        let y:=h4 n hx
        nth_rw 2 [show (2:ℝ)=2^1 by ring]
        nth_rw 4 [show (2:ℝ)=2^1 by ring]
        rw[← mul_assoc,← pow_add,← mul_assoc,← pow_add]
        linarith
      obtain⟨x,hx⟩:=r0
      let a:=(2*√2008)
      let b:=(2*((√2009 + 2 ^ (-↑x:ℝ) * ((g x):ℝ))))
      have ha:(2*√2008)=a:=rfl
      have hb:(2*((√2009 + 2 ^ (-↑x:ℝ) * ((g x):ℝ))))=b:=rfl
      rw[ha,hb] at hx
      let r1:=helper_le a b (by use x)
      let r2:=helper_le b a (by use x;exact fun n hn =>Eq.symm ((fun {a b} => Int.neg_inj.mp) (congrArg Neg.neg (hx n hn))))
      have r3:a=b:=by apply le_antisymm;all_goals tauto
      simp[a,b] at r3
      use x
      intro n hn
      tauto
    -- Multiply both sides by 2^x
    obtain⟨x,hx⟩:=h5
    let r:=hx x (by exact Nat.le_refl x)
    have eq_mul : 2^(x:ℝ) * (Real.sqrt 2008) = 2^(x:ℝ) * (Real.sqrt 2009) + 2^(x:ℝ)*2 ^ (-x:ℝ) * ↑(g x) := by
      have t:2^(x:ℝ) * (Real.sqrt 2008) = 2^(x:ℝ) * ((Real.sqrt 2009) + 2 ^ (-x:ℝ) * ↑(g x)):=by simp;exact r
      rw [mul_add,← mul_assoc] at t
      exact t
    have t1:(2:ℝ)>0:=by simp
    have t2: 2^(x:ℝ)* (2:ℝ) ^ (-↑x:ℝ) =(2:ℝ)^(x+ -x:ℝ):=by
      rw [← Real.rpow_add t1 (x:ℝ) (-x)]
    have t3:(2:ℝ)^(x+ -x:ℝ)=1:=by simp
    have eq_mul' : 2^(x:ℝ) * (Real.sqrt 2008) = 2^(x:ℝ) * (Real.sqrt 2009) +↑(g x) := by
      rw [eq_mul]
      rw [t2,t3]
      simp
    -- Rearrange to difference form
    have eq_diff : Real.sqrt 2008 - Real.sqrt 2009 = (g x : ℝ) / 2^(x:ℝ) := by
      have h : 2^(x:ℝ) * Real.sqrt 2008 - 2^(x:ℝ) * Real.sqrt 2009 = (g x : ℝ) := by
        rw [eq_mul]
        rw [t2,t3]
        simp
      rw [← mul_sub, mul_comm] at h
      have h2 : (2:ℝ)^(x:ℝ) ≠ 0 := by simp
      apply_fun (· / (2:ℝ)^(x:ℝ)) at h
      rw [← h]
      simp
    -- Prove the difference is irrational
    have irrational_diff : Irrational (Real.sqrt 2008 - Real.sqrt 2009) := by
      have h2 : Irrational (Real.sqrt 2008) := by
        native_decide
      intro ⟨x, hx⟩
      set h := Real.sqrt 2009 - Real.sqrt 2008 with hh
      have h5 : Real.sqrt 2009 = Real.sqrt 2008 + (h : ℝ) := by linarith
      have h6 : (Real.sqrt 2009 : ℝ) ^ 2 = (Real.sqrt 2008 + (h : ℝ)) ^ 2 := by
        rw [h5]
      have h7 : (Real.sqrt 2009 : ℝ) ^ 2 = (2009 : ℝ) := by
        rw [Real.sq_sqrt]
        all_goals norm_num
      have h8 : (Real.sqrt 2008 + (h : ℝ)) ^ 2 = (Real.sqrt 2008 : ℝ) ^ 2 +
        2 * (h : ℝ) * (Real.sqrt 2008 : ℝ) + (h : ℝ) ^ 2 := by
        ring
      have h9 : (Real.sqrt 2008 : ℝ) ^ 2 = (2008 : ℝ) := by
        rw [Real.sq_sqrt]
        all_goals norm_num
      rw [h7, h8, h9] at h6
      have h10 : 2 * (h : ℝ) * (Real.sqrt 2008 : ℝ) = 1 - (h : ℝ) ^ 2 := by
        nlinarith
      have h11 : (Real.sqrt 2008 : ℝ) = (1 - (h : ℝ) ^ 2) / (2 * (h : ℝ)) := by
        have h0 : (h : ℝ) ≠ 0 := by
          by_contra h0
          have : (h : ℝ) = 0 := by linarith
          rw [this] at h10
          nlinarith [Real.sqrt_nonneg 2008]
        field_simp [h0]
        nlinarith
      have h12 : (1 - h ^ 2) / (2 * h) ∈ Set.range Rat.cast := by
        refine Set.mem_range.mpr ?_
        use (-1)*(1 - x ^ 2) / (2 * x)
        simp [← hx]
        have t1:(x:ℝ)=-h:=by simp[hx,hh]
        simp[t1]
        ring_nf
      rw [← h11] at h12
      exact h2 h12
    -- But right side is rational - contradiction
    have rational_right : ¬Irrational ((g x : ℝ) / 2^(x:ℝ)) := by
      set s:ℚ := (g x : ℚ) / ((2:ℚ)^(x):ℚ) with hs
      have rats:¬Irrational s :=by
        apply Rat.not_irrational
      have eq1: (g x:ℝ)=(g x:ℚ):=by simp
      have eq2: ((2:ℝ)^x:ℝ)=(((2:ℚ)^(x)):ℚ):=by simp
      rw [eq1]
      simp
      intro hx
      rw[eq2]
      exact Rat.not_irrational (2 ^ x)
    have contra:Irrational ((g x : ℝ) / 2^(x:ℝ)):=by
      rw [← eq_diff]
      exact irrational_diff
    contradiction
  -- Second part: prove there are infinitely many even values (similar structure)
  have hm2:∀ M, ∃ n > M, Even (f n) :=by
    -- Assume the contrary - that from some point all values are odd
    by_contra w
    simp at w
    -- Get the threshold x beyond which all f(n) are odd
    obtain⟨x,hx⟩:=w
    -- Define auxiliary function g(n) = floor(2^n√2008) + floor(2^n√2009) + 1, the +1 makes it odd when f(n) is even (from our assumption)
    let g n:=⌊2 ^ n * Real.sqrt 2008⌋ + ⌊2 ^ n * Real.sqrt 2009⌋ + 1
    -- Key recurrence relation: g(n+1) = 2*g(n) for n ≥ x
    have h1:∀n≥x,g (n+1)=2*g n:=by
      intro n hx'
      -- Show the difference is bounded by 1
      have t1:abs (g (n+1) - 2*g n)≤1:=by
        unfold g
        -- Technical manipulations of floor functions
        have u1:-1 + ⌊√2008 * 2 ^ n * 2⌋ + ⌊√2009 * 2 ^ n * 2⌋ + (-(⌊√2008 * 2 ^ n⌋ * 2) - ⌊√2009 * 2 ^ n⌋ * 2)=(⌊2 ^ (n + 1) * √2008⌋ - 2 * ⌊2 ^ n * √2008⌋)+(⌊2 ^ (n + 1) * √2009⌋ - 2 * ⌊2 ^ n * √2009⌋)-1:=by ring
        have u2(m:ℝ):⌊m+m⌋≥⌊m⌋+⌊m⌋:=by exact Int.le_floor_add m m
        simp only[← two_mul] at u2
        let r1:=u2 (2 ^ n * √2008)
        rw[← mul_assoc] at r1
        nth_rw 1 [show (2:ℝ)=2^1 by ring] at r1
        rw[← pow_add,add_comm] at r1
        let r2:=u2 (2 ^ n * √2009)
        rw[← mul_assoc] at r2
        nth_rw 1 [show (2:ℝ)=2^1 by ring] at r2
        rw[← pow_add,add_comm] at r2
        have u3'(m:ℝ):⌊2*m⌋=⌊m⌋+⌊m+2⁻¹⌋:=by
          let r := m - ⌊m⌋
          by_cases h : r < 0.5
          ·
            have u1: 2 * m = 2 * ⌊m⌋ + 2 * r := by ring
            have u2: r ≥ 0 ∧ 2 * r < 1:=⟨by simp[r],by linarith⟩
            have u3: ⌊2*r⌋=0 := by simp[u2]
            have u4: ⌊2 * m ⌋= ⌊2 * ⌊m⌋ + 2 * r ⌋:= by exact congrArg Int.floor u1
            have u5: ⌊2 * ⌊m⌋ + 2 * r ⌋ = 2 * ⌊m⌋ + ⌊ 2 * r ⌋:= by
              norm_cast
              apply Int.floor_intCast_add ( (2:ℤ) * (⌊m⌋:ℤ)) (2*r)
            have u6: ⌊m⌋ = ⌊m + 0.5⌋:= by
              refine Eq.symm (Int.floor_eq_on_Ico ⌊m⌋ (m + 0.5) ?_)
              unfold Set.Ico
              simp
              refine⟨by nlinarith[Int.floor_le m],by linarith⟩
            rw[u4,u5,u3,u6]
            simp[two_mul]
            rw[show (0.5:ℝ)=2⁻¹ by ring]
          ·
            push_neg at h
            have u1: 2 * m = 2 * ⌊m⌋ + 2 * r := by ring
            have u2: 2 > 2 * r ∧ 2 * r ≥ 1:=⟨by simp[r, Int.fract_lt_one],by linarith⟩
            have u3: ⌊2*r⌋=1 :=Int.floor_eq_iff.mpr (by ring_nf;rw[mul_comm];tauto)
            have u4: ⌊2 * m ⌋= ⌊2 * ⌊m⌋ + 2 * r ⌋:= by exact congrArg Int.floor u1
            have u5: ⌊2 * ⌊m⌋ + 2 * r ⌋ = 2 * ⌊m⌋ + ⌊ 2 * r ⌋:= by
              norm_cast
              apply Int.floor_intCast_add ( (2:ℤ) * (⌊m⌋:ℤ)) (2*r)
            have u6:⌊1+m⌋ = ⌊m + 0.5⌋:= by
              refine Eq.symm (Int.floor_eq_on_Ico ⌊1 + m⌋ (m + 0.5) ?_)
              unfold Set.Ico
              simp
              rw[add_comm,Int.floor_add_one,add_comm]
              simp
              refine⟨by nlinarith[Int.floor_le m],by linarith⟩
            have r0:1+⌊m⌋=⌊1+m⌋:=by rw[add_comm,← Int.floor_add_one,add_comm]
            rw[u4,u5,u3,show (2⁻¹:ℝ)=0.5 by ring,← u6,← r0]
            ring
        have u3: ⌊2 ^ (n + 1) * √2008⌋-2 * (⌊2 ^ n * √2008⌋)≤1:=by
          simp[pow_add,mul_comm,mul_assoc,u3']
          nth_rw 1 [two_mul]
          have r0(m:ℝ):1+⌊m⌋=⌊1+m⌋:=by rw[add_comm,← Int.floor_add_one,add_comm]
          have r1:1 + (⌊2 ^ n * √2008⌋)=⌊2 ^ n * √2008+1⌋:=by rw[add_comm];exact Eq.symm (Int.floor_add_one (2 ^ n * √2008))
          rw[← add_assoc,r1]
          have r2:⌊2 ^ n * √2008 + 2⁻¹⌋ ≤ ⌊2 ^ n * √2008 + 1⌋:=Int.floor_le_floor (by linarith)
          omega
        have u4: ⌊2 ^ (n + 1) * √2009⌋-2 * (⌊2 ^ n * √2009⌋)≤1:=by
          simp[pow_add,mul_comm,mul_assoc,u3']
          nth_rw 1 [two_mul]
          have r1:1 + (⌊2 ^ n * √2009⌋)=⌊2 ^ n * √2009+1⌋:=by rw[add_comm];exact Eq.symm (Int.floor_add_one (2 ^ n * √2009))
          rw[← add_assoc,r1]
          have r2:⌊2 ^ n * √2009 + 2⁻¹⌋ ≤ ⌊2 ^ n * √2009 + 1⌋:=Int.floor_le_floor (by linarith)
          omega
        have u3:⌊2 ^ (n + 1) * √2008⌋-2 * (⌊2 ^ n * √2008⌋)-1 ≤ 1 :=by omega
        ring_nf
        rw[u1]
        let A:=⌊2 ^ (n + 1) * √2008⌋ - 2 * ⌊2 ^ n * √2008⌋
        let B:=⌊2 ^ (n + 1) * √2009⌋ - 2 * ⌊2 ^ n * √2009⌋
        have hA:⌊2 ^ (n + 1) * √2008⌋ - 2 * ⌊2 ^ n * √2008⌋=A:=rfl
        have hB:⌊2 ^ (n + 1) * √2009⌋ - 2 * ⌊2 ^ n * √2009⌋=B:=rfl
        simp[hA] at u3
        simp[hB] at u4
        by_cases H:A+B≥1
        ·
          simp[hA,hB]
          have r1:|A+B-1|=A+B-1:=abs_of_nonneg (by omega)
          rw[r1]
          omega
        ·
          simp[hA,hB]
          have r2:|A+B- 1|=abs (1-(A+B)):=by exact abs_sub_comm (A+B) 1
          have r1:abs (1-(A+B))=1-(A+B):=abs_of_nonneg (by omega)
          rw[r2,r1]
          omega
      -- Case analysis on possible values
      have u1:-1≤g (n + 1) - 2 * g n∧g (n + 1) - 2 * g n≤1:=by exact abs_le.mp t1
      have u2:g (n + 1) - 2 * g n=-1∨g (n + 1) - 2 * g n=0∨g (n + 1) - 2 * g n=1:=by omega
      cases u2
      case inl H=>
        -- First case leads to contradiction
        let r:=hx (n+1) (by omega)
        have r1:Even (g (n+1)):=by unfold g;refine Int.even_add_one.mpr (by simp;let y:=hf (n+1);simp[← y];exact r)
        have r2:Even (g (n + 1) - 2 * g n):=by refine Even.sub r1 (by exact even_two_mul (g n))
        simp[H] at r2
      case inr H=>
        -- Other cases also lead to contradiction
        cases H
        case inl H1=>
          omega
        case inr H1=>
          let r:=hx (n+1) (by omega)
          have r1:Even (g (n+1)):=by unfold g;refine Int.even_add_one.mpr (by simp;let y:=hf (n+1);simp[← y];exact r)
          have r2:Even (g (n + 1) - 2 * g n):=by refine Even.sub r1 (by exact even_two_mul (g n))
          simp[H1] at r2
    -- General form of g(n): g(n+1) = 2^(n-x+1)*g(x) for n ≥ x
    have h2:∀n≥x,g (n+1)=2^(n-x+1)*(g x):=by
      apply Nat.le_induction
      {
        simp
        rw [h1]
        simp
      }
      {
        intro n hn heq
        rw [h1,heq]
        ring_nf
        nth_rewrite 2 [mul_assoc]
        rw [← pow_succ]
        rw [add_comm]
        repeat rw [pow_add]
        simp
        rw [add_tsub_assoc_of_le]
        rw [pow_add]
        simp
        rw [← mul_assoc,← mul_assoc]
        ring
        omega
        omega
      }
    -- Define another auxiliary function g1
    let g1 n:=⌊2 ^ (n+1) * Real.sqrt 2008⌋+⌊2^(n+1)*(Real.sqrt 2009-2^(-(x:ℝ))*g x)⌋+1
    -- Relation between g1 and g
    have h3:∀n≥x,g1 n=g (n+1)-2^(n-x+1)*(g x):=by
      simp
      intro n hn
      unfold g1 g
      simp
      rw [add_assoc, add_comm _ 1, add_sub_assoc, sub_eq_add_neg, add_comm]
      rw [add_assoc, ← add_left_inj]
      field_simp
      rw [mul_add]
      simp
      rw [← mul_assoc]
      have h_coeff :  (2^(1+n)) *(2:ℝ)^(-(x:ℝ))= 2^(n-x+1) := by
        rw [pow_add]
        ring_nf
        simp
        norm_cast
        simp
        refine (inv_mul_eq_iff_eq_mul₀ ?_).mpr ?_
        simp
        exact Eq.symm (pow_mul_pow_sub 2 hn)
      rw [h_coeff]
      set k : ℝ :=  -(2:ℝ)^(n - x + 1)*(⌊(2:ℝ)^x * √2008⌋ + ⌊(2:ℝ)^x * √2009⌋+1) with hk
      have hk_int : ∃ (z : ℤ), (z : ℝ) = k := by
        let D : ℤ := ⌊(2:ℝ)^x * √2008⌋ + ⌊(2:ℝ)^x * √2009⌋+1
        let z : ℤ := D * -(2^(n - x + 1) : ℤ)
        use z
        show (z : ℝ) = k
        simp [z, D]
        rw [hk]
        simp
        rw [mul_comm]
      -- Use floor_add to process the integer part
      have floor_add : ∀ (a : ℤ) (b : ℝ), ⌊a + b⌋ = ⌊b⌋ + a := by
        intros a b
        simp
        ring
      obtain ⟨e, he⟩ := hk_int
      have t : ⌊e + 2^(1+n) * √2009⌋ = ⌊2^(1+n) * √2009⌋ + e := by
        exact floor_add e (2^(1+n) * √2009)
      -- Simplify the equation
      rw [hk] at he
      have :-(2:ℝ) ^ (n - x + 1) * (↑⌊(2:ℝ) ^ x * √2008⌋ + ↑⌊(2:ℝ) ^ x * √2009⌋ + 1)=-((2:ℝ) ^ (n - x + 1) * (↑⌊(2:ℝ) ^ x * √2008⌋ + ↑⌊(2:ℝ) ^ x * √2009⌋ + 1)):=by simp
      rw [← this,← he]
      norm_cast at he
      simp
      rw [he]
      ring
      simp
      set A := ⌊√2008 * 2 ^ n * 2⌋ with hA
      set B := ⌊√2009 * 2 ^ n * 2⌋ with hB
      set C := ⌊2 ^ x * √2008⌋ with hC
      set D := ⌊√2009 * 2 ^ x⌋  with hD
      set k := 2 ^ (n - x) * 2  with hK
      -- Rewrite the target
      have lhs : 1 + (B - k) + (-(k * C) - k * D) + A =
          1 + A + B - k - k * C - k * D := by ring
      have rhs : 1 + B + (A - C * k) + (-(D * k) - k) =
          1 + A + B - C * k - D * k - k := by ring
      have h_comm : k * C = C * k ∧ k * D = D * k := by
        apply And.intro
        · exact Int.mul_comm (↑k) C
        · exact Int.mul_comm (↑k) D
      have eq:1 + (B - k) + (-(k * C) - k * D) + A =1 + B + (A - C * k) + (-(D * k) - k) :=by
        rw [lhs,rhs]
        rw [h_comm.1,h_comm.2]
        ring
      -- First Prove ⌊√2008 * 2^x⌋ = C
      have hC' : ⌊√2008 * 2^x⌋ = C := by
        rw [hC, mul_comm]
      -- Rewrite ⌊√2008 * 2^x⌋ into C in the target
      rw [hC']
      rw [hK] at eq
      norm_cast
      -- have trans:↑(2 ^ (n - x)) * 2=↑((2 ^ (n - x)) * 2)
      have trans:((2:ℕ)^(n-x)*(2:ℕ))=((2:ℕ)^(n-x):ℤ)*(2:ℤ):=by exact rfl
      simp [trans]
      ring
      exact g (f (f (f x)))
    have h4:∀n≥x,g1 n=0:=by
      simp
      intro n hn
      rw [h3,h2]
      simp
      omega
      omega
    -- First helper lemmas about floor functions
    have helper_le (a b : ℝ) (h : ∃x:ℕ,∀ (n : ℕ) (hn:n≥x),1+ ⌊(2^n : ℝ) * a⌋ =- ⌊(2^n : ℝ) * b⌋) : a ≤ -b := by
      obtain⟨x,h⟩:=h
      by_contra h_not_le
      push_neg at h_not_le
      let d := a + b
      have hd_pos : 0 < d := by simp[d];exact neg_lt_iff_pos_add.mp h_not_le
      have h_pow:∃n,2^n > 1/d:=by refine pow_unbounded_of_one_lt (1 / d) (by linarith)
      obtain⟨m,hm⟩:=h_pow
      have h_pow':∃n,(2^(n-1) > 1/d)∧n≥x∧n≥1:=by
        use (m+x+1)
        split_ands
        rw[show m + x + 1 - 1=m+x by omega,pow_add]
        have t1:(2^x:ℝ)≥(1:ℝ):=by refine one_le_pow₀ (by linarith)
        have t2:(2^m)*(2^x)>(1/d)*1:=by refine mul_lt_mul_of_pos_of_nonneg' hm t1 (by linarith) (by refine pow_nonneg (by linarith) m)
        all_goals linarith
      obtain ⟨n, hn0,hn1⟩ := h_pow'
      have h_gt_one : 1 < (2^(n-1) : ℝ) * d := by exact (mul_inv_lt_iff₀ hd_pos).mp hn0
      have h_diff : 1 < (2^(n-1) : ℝ) * a + (2^(n-1) : ℝ) * b := by
        rw [← mul_add (2^(n-1) : ℝ)]
        exact h_gt_one
      have r0(m:ℝ):1+⌊m⌋=⌊1+m⌋:=by rw[add_comm,← Int.floor_add_one,add_comm]
      let m:=(2^n : ℝ) * b
      have hm:(2^n : ℝ) * b = m:= by exact rfl
      have t1:2 < (2^(n) : ℝ) * a + (2^(n) : ℝ) * b:=by
        have th1: 2*1 < 2*((2^(n-1) : ℝ) * a + (2^(n-1) : ℝ) * b) :=(mul_lt_mul_left (zero_lt_two)).mpr h_diff
        have th2: 2*((2^(n-1) : ℝ) * a + (2^(n-1) : ℝ) * b)=2 ^ n * a + 2 ^ n * b:=by
          ring_nf
          nth_rw 2 [show (2:ℝ)=2^1 by ring]
          nth_rw 4 [show (2:ℝ)=2^1 by ring]
          rw[mul_assoc,← pow_add,mul_assoc,← pow_add,show n-1+1=n by omega]
        rw[th2] at th1
        simp at th1
        tauto
      have t2:(2^(n) : ℝ) * a<⌊(2^n : ℝ) * a⌋+1:=by exact Int.lt_floor_add_one (2 ^ n * a)
      have t3:(2^(n) : ℝ) * b<⌊(2^n : ℝ) * b⌋+1:=by exact Int.lt_floor_add_one (2 ^ n * b)
      have t4:⌊(2^n : ℝ) * a⌋+⌊(2^n : ℝ) * b⌋>(0:ℝ):=by
        have t5:⌊(2^n : ℝ) * a⌋+⌊(2^n : ℝ) * b⌋+2>(2^(n) : ℝ) * a+(2^(n) : ℝ) * b:=by linarith
        have t6:⌊(2^n : ℝ) * a⌋+⌊(2^n : ℝ) * b⌋+2>(2:ℝ):=by exact gt_trans t5 t1
        simp at t6
        tauto
      have h': ∀ n ≥ x, ⌊2 ^ n * a⌋ = -⌊2 ^ n * b⌋-1:=by exact fun n a_1 ↦ eq_sub_of_add_eq' (h n a_1)
      rw [h'] at t4
      revert t4
      simp
      ring_nf
      simp
      omega
    -- Second helper lemmas about floor functions
    have helper_le' (a b : ℝ) (h : ∃x:ℕ,∀ (n : ℕ) (hn:n≥x), ⌊(2^n : ℝ) * a⌋ =- (1+⌊(2^n : ℝ) * b⌋)) : a ≥ -b := by
      by_contra h_neg
      push_neg at h_neg
      obtain ⟨X, hX⟩ := h
      -- Define d = -(a + b) > 0
      set d := -(a + b) with hd_def
      have hd_pos : 0 < d := by
        rw [hd_def]
        linarith
      -- Select a big enough integer n such that 2^n*d>1
      have : ∃ n, 2^n * d > 1 := by
        have : ∃ k, 2^k > 1/d := pow_unbounded_of_one_lt (1/d) (by linarith)
        obtain ⟨k, hk⟩ := this
        use X + k
        rw [pow_add, mul_assoc]
        have d_pos : 0 < d := by linarith
        have powX_pos : 0 < (2:ℝ)^X := by exact_mod_cast Nat.two_pow_pos X
        have step1 :1< d * (2:ℝ)^k := by
          exact (div_lt_iff₀' hd_pos).mp hk
        have : d * (2:ℝ)^X * (2:ℝ)^k = d * (2:ℝ)^(X + k) := by rw [mul_assoc, ←pow_add]
        simp [this]
        -- d * 2^(X+k) > 1 follows from d * 2^k > 1 and 2^X ≥ 1
        have : 1≤ (2:ℝ)^X  := by refine one_le_pow₀ ?_;simp
        rw [← mul_assoc]
        have trans:2 ^ X * 2 ^ k * d=d*2^k*2^X:=by ring
        rw [trans]
        refine one_lt_mul_of_lt_of_le step1 this
      obtain ⟨n, hn, hnX⟩ : ∃ n, 2^n * d > 1 ∧ n ≥ X := by
        obtain ⟨m, hm⟩ := this
        use max m X
        constructor
        · apply lt_of_lt_of_le hm
          ring
          apply mul_le_mul_of_nonneg_left
          · refine (pow_le_pow_iff_right₀ ?_).mpr ?_
            simp
            simp
          · linarith
        · exact le_max_right m X
      -- Apply the assumption relationship
      have hn_rel := hX n hnX
      set A := (2^n : ℝ) * a
      set B := (2^n : ℝ) * b
      -- From the equation we can get ⌊A⌋ + ⌊B⌋ = -1
      have floor_sum : ⌊A⌋ + ⌊B⌋ = -1 := by
        rw [hn_rel, neg_add, add_comm]
        simp
      -- The lower_floor: ⌊A + B⌋ ≥ ⌊A⌋ + ⌊B⌋ = -1
      have floor_lower : ⌊A + B⌋ ≥ -1 := by
        rw [ge_iff_le]
        calc -1 = ⌊A⌋ + ⌊B⌋ := by rw [floor_sum]
            _ ≤ ⌊A + B⌋ := by exact Int.le_floor_add A B
      -- The upper_floor: A + B = 2^n * (a + b) = -2^n * d < -1
      have AB_sum : A + B = - (2^n : ℝ) * d := by
        rw [hd_def]
        ring
      have AB_lt : A + B < -1 := by
        rw [AB_sum]
        simp
        exact hn
      -- So ⌊A + B⌋ ≤ -2
      have floor_upper : ⌊A + B⌋ ≤ -2 := by
        have hlt : ⌊A + B⌋ < -1 := by
          rw [Int.floor_lt]
          norm_num
          exact AB_lt
        exact Int.le_iff_lt_add_one.mpr hlt
      -- Contradiction: -2 ≥ ⌊A + B⌋ ≥ -1
      have : ⌊A + B⌋ ≤ -2 ∧ ⌊A + B⌋ ≥ -1 := ⟨floor_upper, floor_lower⟩
      linarith
    -- Deduce equality relation between the square roots
    have h5:∃(x:ℕ),∀n≥x,Real.sqrt 2008=-(Real.sqrt 2009-2^(-(x:ℝ))*g x):=by
      unfold g1 at h4
      have r0:∃x,∀n≥x, 1+⌊2 ^ n  * (2*√2008)⌋ = -⌊2 ^ n * (2*((√2009 - 2 ^ (-↑x:ℝ) * ((g x):ℝ))))⌋:=by
        use x
        intro n hx
        let y:=h4 n hx
        nth_rw 2 [show (2:ℝ)=2^1 by ring]
        nth_rw 4 [show (2:ℝ)=2^1 by ring]
        rw[← mul_assoc,← pow_add,← mul_assoc,← pow_add]
        linarith
      obtain⟨x,hx⟩:=r0
      let a:=(2*√2008)
      let b:=(2*((√2009 - 2 ^ (-↑x:ℝ) * ((g x):ℝ))))
      have ha:(2*√2008)=a:=rfl
      have hb:(2*((√2009 - 2 ^ (-↑x:ℝ) * ((g x):ℝ))))=b:=rfl
      rw[ha,hb] at hx
      let r1:=helper_le a b (by use x)
      let r2:=helper_le' b a (by use x;exact fun n hn => (fun {a b} => Int.eq_neg_comm.mp) (hx n hn))
      have r3:a=-b:=by apply le_antisymm;exact r1;linarith
      simp[a,b] at r3
      use x
      intro n hn
      let a:=√2008
      let b:=(√2009 - 2 ^ (-↑x:ℝ) * ((g x):ℝ))
      have ha:√2008=a:=rfl
      have hb:(√2009 - 2 ^ (-↑x:ℝ) * ((g x):ℝ))=b:=rfl
      simp[ha,hb]
      simp[ha,hb] at r3
      have r3':2*(a+b)=0:=by ring_nf;rw[mul_comm,r3];ring_nf
      simp at r3'
      linarith
    -- Multiply both sides by 2^x and rearrange
    obtain⟨x,hx⟩:=h5
    let r:=hx x (by exact Nat.le_refl x)
    have r' : Real.sqrt 2008 = -Real.sqrt 2009 + 2^(-(x:ℝ)) * (g x : ℝ) := by
      rw [r]
      ring
    have t1:(2:ℝ)>0:=by simp
    have t2: 2^(x:ℝ)* (2:ℝ) ^ (-↑x:ℝ) =(2:ℝ)^(x+ -x:ℝ):=by
      rw [← Real.rpow_add t1 (x:ℝ) (-x)]
    have t3:(2:ℝ)^(x+ -x:ℝ)=1:=by simp
    have eq_mul : 2^(x:ℝ) * Real.sqrt 2008 = -2^(x:ℝ) * Real.sqrt 2009 + (g x : ℝ) := by
      have t:2^(x:ℝ) * (Real.sqrt 2008) = 2^(x:ℝ) * (-(Real.sqrt 2009) + 2 ^ (-x:ℝ) * ↑(g x)):=by simp;exact r'
      rw [mul_add,← mul_assoc] at t
      rw [t2,t3,one_mul] at t
      rw [t]
      simp
    -- Sum form: √2008 + √2009 = g(x)/2^x
    have eq_sum : Real.sqrt 2008 + Real.sqrt 2009 = (g x : ℝ) / 2^(x:ℝ) := by
      have h : 2^(x:ℝ) * Real.sqrt 2008 + 2^(x:ℝ) * Real.sqrt 2009 = (g x : ℝ) := by
        rw [eq_mul]
        simp
      rw [← mul_add, mul_comm] at h
      have h2 : (2:ℝ)^(x:ℝ) ≠ 0 := by simp
      apply_fun (· / (2:ℝ)^(x:ℝ)) at h
      rw [← h]
      simp
    -- Prove the sum is irrational
    have irrational_sum : Irrational (Real.sqrt 2008 + Real.sqrt 2009) := by
      have h2 : Irrational (Real.sqrt 2008) := by
        native_decide
      intro ⟨x, hx⟩
      set h := Real.sqrt 2009 + Real.sqrt 2008 with hh
      have h5 : Real.sqrt 2009 = (h : ℝ) - Real.sqrt 2008 := by linarith
      have h6 : (Real.sqrt 2009 : ℝ) ^ 2 = (Real.sqrt 2008 - (h : ℝ)) ^ 2 := by
        rw [h5]
        rw [← neg_sq (h - √2008)]
        simp
      have h7 : (Real.sqrt 2009 : ℝ) ^ 2 = (2009 : ℝ) := by
        rw [Real.sq_sqrt]
        all_goals norm_num
      have h8 : (Real.sqrt 2008 - (h : ℝ)) ^ 2 = (Real.sqrt 2008 : ℝ) ^ 2 -
        2 * (h : ℝ) * (Real.sqrt 2008 : ℝ) + (h : ℝ) ^ 2 := by
        ring
      have h9 : (Real.sqrt 2008 : ℝ) ^ 2 = (2008 : ℝ) := by
        rw [Real.sq_sqrt]
        all_goals norm_num
      rw [h7, h8, h9] at h6
      have h10 : 2 * (h : ℝ) * (Real.sqrt 2008 : ℝ) = (h : ℝ) ^ 2 - 1 := by
        nlinarith
      have h11 : (Real.sqrt 2008 : ℝ) = ((h : ℝ) ^ 2 - 1) / (2 * (h : ℝ)) := by
        have h0 : (h : ℝ) ≠ 0 := by
          by_contra h0
          have : (h : ℝ) = 0 := by linarith
          rw [this] at h10
          nlinarith [Real.sqrt_nonneg 2008]
        field_simp [h0]
        nlinarith
      have h12 : (h ^ 2 - 1) / (2 * h) ∈ Set.range Rat.cast := by
        refine Set.mem_range.mpr ?_
        use (x ^ 2 - 1) / (2 * x)
        simp [hx,hh]
        ring_nf
      rw [← h11] at h12
      exact h2 h12
    -- But right side is rational - contradiction
    have rational_right : ¬Irrational ((g x : ℝ) / 2^(x:ℝ)) := by
      set s:ℚ := (g x : ℚ) / ((2:ℚ)^(x):ℚ) with hs
      have rats:¬Irrational s :=by
        apply Rat.not_irrational
      have eq1: (g x:ℝ)=(g x:ℚ):=by simp
      have eq2: ((2:ℝ)^x:ℝ)=(((2:ℚ)^(x)):ℚ):=by simp
      rw [eq1]
      simp
      intro hx
      rw[eq2]
      exact Rat.not_irrational (2 ^ x)
    -- Get the contradiction
    have contra : Irrational ((g x : ℝ) / 2^(x:ℝ)) := by
      rw [← eq_sum]
      exact irrational_sum
    contradiction
  -- Combine both results
  intro M
  obtain⟨n,hn⟩:=hm1 M
  tauto
