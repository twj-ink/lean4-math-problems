import Mathlib

/-
Let $a_1, a_2, a_3, \cdots$ be an infinite increasing sequence of positive integers.
Prove that for every $p \geq 1$ there are infinitely many $a_m$ which can be written in the form \[a_m = xa_p + ya_q\] with $x, y$ positive integers and $q > p$.
-/
open Set

theorem problem (a : ℕ → ℕ) (ha : StrictMono a) (ha1 : ∀ n, 0 < a n) (p : ℕ) (hp : 1 ≤ p):
    {m : ℕ | ∃ x y q : ℕ, 0<x ∧ 0<y ∧ q>p ∧ (a m)=x*(a p)+y*(a q)}.Infinite := by
  -- Define S as indices greater than p
  let S : Set ℕ := {n | n > p}

  -- Prove S is infinite since it contains all integers greater than p
  have hS_infinite : S.Infinite := by
    exact Set.Ioi_infinite p

  -- aₚ is positive by given condition
  have hap_pos : 0 < a p := ha1 p
  -- Define residue function f: for n > p, f(n) = aₙ mod aₚ
  let f : ℕ → Fin (a p) := fun n =>
    if h : p < n then
      ⟨a n % a p, Nat.mod_lt (a n) hap_pos⟩  -- valid residue since aₚ > 0
    else
      ⟨0, hap_pos⟩  -- dummy value (won't be used)

  -- Explicitly declare finiteness instances for Fin (a p)
  haveI : Fintype (Fin (a p)) := Fin.fintype (a p)
  haveI : Finite (Fin (a p)) := inferInstance

  -- Confirm S is infinite as a type
  haveI : Infinite S := Set.infinite_coe_iff.mpr hS_infinite

  -- Restrict f to S to get g: S → Fin (a p)
  let g : S → Fin (a p) := fun ⟨n, hn⟩ => f n

  -- Apply pigeonhole principle: infinite domain + finite codomain
  -- ⇒ infinite fiber for some residue r
  obtain ⟨r, hr⟩ := Finite.exists_infinite_fiber g

  -- Define T as indices > p with fixed residue r
  let T : Set ℕ := {n | p < n ∧ a n % a p = r}
  have hT_infinite : T.Infinite := by
    -- Construct equivalence between the fiber and T
    have h_equiv : {x : S | g x = r} ≃ T := by
      refine {
        toFun := fun ⟨⟨n, hn⟩, h_eq⟩ => ⟨n, ?_, ?_⟩
        invFun := fun ⟨n, hT⟩ => ⟨⟨n, hT.1⟩, ?_⟩
        left_inv := fun ⟨⟨n, hn⟩, h_eq⟩ => by simp
        right_inv := fun ⟨n, hT⟩ => by simp
      }
      · exact hn  -- n > p
      ·
        simp at h_eq
        simp [g,f] at h_eq
        have hpos: p < n := by exact hn
        split_ifs at h_eq  -- extract residue equality
        cases' r with r_val r_is_lt
        simp at *
        exact h_eq  -- aₙ % aₚ = r
      ·
        simp [f, hT.1]  -- reconstruct equality in Fin
        exact Fin.ext_iff.mpr (by
          refine Fin.val_eq_of_eq ?_
          simp [g, f, hT.1]
          exact Fin.ext_iff.mpr hT.2
          )
    -- Transfer infiniteness via equivalence
    simp [hr] at h_equiv
    refine infinite_coe_iff.mp ?_
    exact ((Equiv.infinite_iff (by exact h_equiv)).mp hr)


  -- Extract some q ∈ T (guaranteed since T infinite)
  obtain ⟨q, hqT⟩ := hT_infinite.nonempty
  have hq : q ∈ T := hqT
  have hqp : p < q := hq.1
  have haq_eq : a q % a p = r := hq.2

  -- Define T' = {m ∈ T | m > q} (infinite subset)
  set T' : Set ℕ := {m ∈ T | q < m}
  have hT'_infinite : T'.Infinite := by
      -- Finite set bound: numbers ≤ q
    let B : Set ℕ := {k | k ≤ q}
    have hB_finite : B.Finite := by
      rw [Set.finite_def]
      exact nonempty_fintype ↑B
    -- T' = T \ B (removing finite set preserves infiniteness)
    have hT'_eq : T' = T \ B := by
      ext m
      simp [T', B]
    rw [hT'_eq]
    exact Set.Infinite.diff hT_infinite hB_finite

  -- For each m ∈ T', show aₘ = x·aₚ + a_q
  have h_expr : ∀ m ∈ T', ∃ x, a m = x * a p + a q := by
    intro m hmT'
    have hmT : m ∈ T := hmT'.1
    have ham_eq : a m % a p = r := hmT.2
    have hmq : q < m := hmT'.2

    -- aₘ ≡ a_q mod aₚ by residue equality
    have hmod : a m ≡ a q [MOD a p] := by
      rw [Nat.ModEq, ham_eq, haq_eq]
    -- aₚ divides (aₘ - a_q)
    have hdvd : a p ∣ a m - a q := by
      refine (Nat.modEq_iff_dvd' ?_).mp (id (Nat.ModEq.symm hmod))
      exact Nat.le_of_succ_le (ha hmq)  -- aₘ > a_q by monotonicity

    -- Solve for x
    obtain ⟨x, hx⟩ := hdvd
    use x
    apply_fun (· + (a q)) at hx
    rw [Nat.sub_add_cancel (by linarith [ha hmq])] at hx
    rw [mul_comm] at hx
    exact hx  -- aₘ = x·aₚ + a_q

  -- Prove every element in T' satisfies the target condition
  have h_subset : T' ⊆ {m | ∃ x y q, 0 < x ∧ 0 < y ∧ q > p ∧ a m = x * a p + y * a q} := by
    intro m hmT'
    obtain ⟨x, hx⟩ := h_expr m hmT'
    -- Represent aₘ as x·aₚ + 1·a_q
    refine ⟨x, 1, q, ?_, ?_, ?_, ?_⟩
    ·
      -- Prove x > 0
      have hmq : q < m := hmT'.2
      have hx_pos : 0 < x := by
        apply Nat.pos_of_ne_zero
        intro hx0
        rw [hx0] at hx
        have heq : a m = a q := by
          rw [zero_mul,zero_add] at hx
          exact hx
        apply ne_of_lt (ha hmq) heq.symm  -- contradicts strict monotonicity
      exact hx_pos
    · exact one_pos   -- y = 1 > 0
    · exact hqp      -- q > p by construction
    · rw [hx, one_mul]  -- simplify: x·aₚ + 1·a_q

  -- T' infinite ⇒ target set infinite (by subset relation)
  exact Set.Infinite.mono h_subset hT'_infinite
