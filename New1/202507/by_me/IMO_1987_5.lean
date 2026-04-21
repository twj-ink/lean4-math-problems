import Mathlib
set_option maxHeartbeats 2000000
open EuclideanGeometry Real

notation "ℝ²" => ℝ × ℝ

instance: MetricSpace ℝ² := by exact Prod.metricSpaceMax

noncomputable instance norm_inst : Norm ℝ² where
  norm := λ xy => √(xy.1 ^ 2 + xy.2 ^ 2)

lemma norm2_def { xy : ℝ² } : ‖xy‖ = √(xy.1 ^ 2 + xy.2 ^ 2) := rfl

noncomputable instance dist_inst : Dist ℝ² where
  dist := λ x y => ‖x - y‖

lemma const_mul_norm {a:ℝ²} {b:ℝ}(hb:b≥0) : b * ‖a‖ =‖b • a‖ :=by
  simp[norm2_def]
  rw[show ((b * a.1) ^ 2 + (b * a.2) ^ 2) = b^2 *(((a.1) ^ 2 + (a.2) ^ 2)) by ring]
  nth_rw 1 [show b = Real.sqrt (b^2) by exact Eq.symm (Real.sqrt_sq hb)]
  refine Eq.symm (Real.sqrt_mul ?_ (a.1 ^ 2 + a.2 ^ 2))
  positivity

lemma dist2_def { x y : ℝ² } : dist x y = ‖x - y‖ := rfl

noncomputable instance PseudoMetricSpaceInst : PseudoMetricSpace ℝ² where
  dist_self := by
    intro x
    simp only [dist2_def, sub_self, norm2_def, Prod.fst_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, Prod.snd_zero, add_zero, Real.sqrt_zero]
  dist_comm := by
    intro x y
    simp only [dist2_def, norm2_def, Prod.fst_sub, Prod.snd_sub]
    ring_nf
  dist_triangle := by
    intro x y z
    simp only [dist2_def, norm2_def, Prod.fst_sub, Prod.snd_sub]
    refine Real.sqrt_le_iff.mpr ?_
    constructor; positivity
    simp_rw [pow_two, mul_add, add_mul, ← pow_two]
    rw [Real.sq_sqrt, Real.sq_sqrt]
    repeat on_goal 2 => positivity
    rw [ ← add_assoc, add_assoc ((x.1 - y.1) ^ 2 + (x.2 - y.2) ^ 2), mul_comm, ← two_mul]
    rw [add_right_comm]
    refine sub_le_iff_le_add'.mp ?_
    rw [show (x.1 - z.1) ^ 2 + (x.2 - z.2) ^ 2 - ((x.1 - y.1) ^ 2 + (x.2 - y.2) ^ 2 + ((y.1 - z.1) ^ 2 + (y.2 - z.2) ^ 2))
    = 2 * ((x.1 - y.1) * (y.1 - z.1) + (x.2 - y.2) * (y.2 - z.2)) by ring]
    refine (mul_le_mul_iff_of_pos_left ?_).mpr ?_; positivity
    rw [← Real.sqrt_mul]; on_goal 2 => positivity
    refine Real.le_sqrt_of_sq_le ?_
    generalize x.1 - y.1 = a
    generalize y.1 - z.1 = b
    generalize x.2 - y.2 = c
    generalize y.2 - z.2 = d
    clear x y z
    ring_nf; rw [add_comm _ (a ^ 2 * b ^ 2)]; simp only [add_assoc, add_le_add_iff_left]
    simp only [← add_assoc, add_le_add_iff_right]
    rw [← mul_pow, ← mul_pow, show a * b * c * d * 2 = 2 * (a * d) * (b * c) by ring]
    exact two_mul_le_add_sq (a * d) (b * c)
noncomputable instance: SeminormedAddCommGroup ℝ² where

noncomputable instance NormedAddCommGroupInst: NormedAddCommGroup ℝ² := {
  norm_inst, dist_inst, PseudoMetricSpaceInst with
  dist_eq := λ _ _ => dist2_def
  eq_of_dist_eq_zero := by
    intro x y h
    simp only [dist2_def, norm2_def, Prod.fst_sub, Prod.snd_sub] at h
    rw [← Complex.dist_mk] at h
    rw [@dist_eq_zero] at h
    simp only [Complex.mk.injEq] at h
    exact Prod.ext_iff.mpr h
}

noncomputable instance InnerProductSpaceInst : InnerProductSpace ℝ ℝ² := {
  norm_inst with
  inner := λ a b => a.1 * b.1 + a.2 * b.2
  norm_sq_eq_re_inner := by
    intro x
    simp only [RCLike.re_to_real, norm2_def]
    rw [Real.sq_sqrt]; ring
    positivity
  norm_smul_le := by
    intro c x
    simp only [norm2_def, Prod.smul_fst, smul_eq_mul, Prod.smul_snd, Real.norm_eq_abs]
    rw [mul_pow, mul_pow, ← mul_add, Real.sqrt_mul]
    apply le_of_eq; congr
    exact Real.sqrt_sq_eq_abs c
    positivity
  conj_inner_symm := by
    intro x y
    simp only [conj_trivial]
    ring
  add_left := by
    intro x y z
    simp only [Prod.fst_add, Prod.snd_add]
    ring
  smul_left := by
    intro c x y
    simp only [Prod.smul_fst, smul_eq_mul, Prod.smul_snd, conj_trivial]
    ring
}

noncomputable instance: MetricSpace ℝ² := { NormedAddCommGroupInst with }

instance: NormedAddTorsor ℝ² ℝ² where
  dist_eq_norm' := by
    intro x y
    simp only [dist2_def, vsub_eq_sub]

instance:Fact (Module.finrank ℝ (ℝ × ℝ) = 2):={ out := by simp only [Module.finrank_prod,Module.finrank_self, Nat.reduceAdd] }

noncomputable instance:Module.Oriented ℝ (ℝ × ℝ) (Fin 2) :={ positiveOrientation := (Basis.orientation (Basis.finTwoProd ℝ)) }

noncomputable def S_triangle :ℝ² → ℝ² → ℝ² → ℝ :=fun a b c => ((1:ℝ) / 2) * abs (a.1 * (b.2 - c.2) + b.1 * (c.2 - a.2) + c.1 * (a.2 - b.2))
/-引理-/
theorem injective_pair_iff_ne {α : Type*} {x y : α} :
    Function.Injective ![x, y] ↔ x ≠ y := by
  refine ⟨fun h ↦ ?_, fun h a b h' ↦ ?_⟩
  · simpa using h.ne Fin.zero_ne_one
  · fin_cases a <;> fin_cases b <;> aesop

/-两点仿射无关 ↔ 两点不同-/
@[simp]
theorem two_points_affine_independent_iff_diff (A B : ℝ²) :
  AffineIndependent ℝ ![A, B] ↔ A ≠ B := by
    refine⟨by intro h; exact injective_pair_iff_ne.mp h.injective,
    by intro h; exact affineIndependent_of_ne ℝ h⟩

/-三点共线 → C在AB上-/
theorem collinear_in_line (A B C : ℝ²) (h : Collinear ℝ {A, B, C})
(hab : AffineIndependent ℝ ![A, B]):
  C ∈ affineSpan ℝ {A, B} := by
  replace hab := (two_points_affine_independent_iff_diff A B).mp hab
  rw [collinear_iff_exists_forall_eq_smul_vadd] at h
  obtain ⟨p, (v : ℝ × ℝ), h⟩ := h
  have hA := h A (Set.mem_insert A {B, C})
  rcases hA with ⟨rA, hA⟩
  have hB := h B (Set.mem_insert_of_mem _ (Set.mem_insert B {C}))
  rcases hB with ⟨rB, hB⟩
  have hC := h C (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton C)))
  rcases hC with ⟨rC, hC⟩
  have hAB_vec : B -ᵥ A = (rB - rA) • v := by
    rw [hA, hB]
    simp only [sub_smul, vadd_eq_add, vsub_eq_sub]
    exact add_sub_add_right_eq_sub (rB • v) (rA • v) p
  have hAC_vec : C -ᵥ A = (rC - rA) • v := by
    rw [hA, hC]
    simp only [sub_smul, vadd_eq_add, vsub_eq_sub]
    exact add_sub_add_right_eq_sub (rC • v) (rA • v) p
  have hAB_ne : B -ᵥ A ≠ 0 := by
    rw [vsub_ne_zero]
    exact ne_comm.1 hab
  have hv : v ≠ 0 := by
    contrapose! hAB_ne
    rw [hAB_vec, hAB_ne, smul_zero]
  have hr : rB - rA ≠ 0 := by
    contrapose! hAB_ne
    rw [hAB_vec, hAB_ne, zero_smul]
  have h_ratio : ((rC - rA) / (rB - rA)) • (B -ᵥ A) = (rC - rA) • v := by
    rw [hAB_vec, smul_smul, mul_comm, mul_div, mul_comm, ← mul_div_assoc',
    show (((rB - rA)/(rB - rA))=1) by exact (div_eq_one_iff_eq hr).mpr rfl, mul_one]
  have hC_expr : C -ᵥ A = ((rC - rA) / (rB - rA)) • (B -ᵥ A) := by
    rw [hAC_vec, ← h_ratio]
  refine (mem_affineSpan_iff_exists ℝ).mpr ?_
  use A
  constructor
  · exact Set.mem_insert A {B}
  · use (((rC - rA) / (rB - rA)) • (B -ᵥ A))
    constructor
    · exact smul_vsub_rev_mem_vectorSpan_pair ((rC - rA) / (rB - rA)) A B
    · exact (eq_vadd_iff_vsub_eq C (((rC - rA) / (rB - rA)) • (B -ᵥ A)) A).mpr hC_expr

/-AB仿射无关且C在AB上则ABC共线-/
theorem collinear_line (A B C : ℝ²) (hab : AffineIndependent ℝ ![A, B]) (hc : C ∈ affineSpan ℝ {A, B}):
  Collinear ℝ {A, B, C} := by
  have h : Collinear ℝ {C, A, B} := collinear_insert_of_mem_affineSpan_pair (p₁ := C) (p₂ := A) (p₃ := B) hc
  rw [collinear_iff_exists_forall_eq_smul_vadd] at h ⊢
  obtain ⟨p, d, h⟩ := h
  use p, d
  intro x hx
  cases hx with
  | inl hx => rw [hx]; exact h _ (Or.inr (Or.inl rfl))
  | inr hx => cases hx with
    | inl hx => rw [hx]; exact h _ (Or.inr (Or.inr rfl))
    | inr hx => rw [hx]; exact h _ (Or.inl rfl)

/-三点仿射有关 → 存在两点相同 或 三点共线-/
theorem three_points_affine_independent (A B C : ℝ²) (h : ¬ AffineIndependent ℝ ![A, B, C]) :
  A = B ∨ A = C ∨ B = C ∨ (AffineIndependent ℝ ![A, B] ∧ C ∈ line[ℝ, A, B]):= by
   by_cases hab : A = B
   · exact Or.inl hab
   by_cases hac : A = C
   · exact Or.inr (Or.inl hac)
   by_cases hbc : B = C
   · exact Or.inr (Or.inr (Or.inl hbc))
   have h_aff : ¬ AffineIndependent ℝ ![A, B, C] := h
   have h_dep : ¬ AffineIndependent ℝ ![A, B, C] := h
   rw [← oangle_ne_zero_and_ne_pi_iff_affineIndependent] at h_aff
   simp only [not_and_or, not_not] at h_aff
   rcases h_aff with h_angle
   have h_col : Collinear ℝ ({A, B, C} : Set ℝ²) := by
      rw [collinear_iff_eq_or_eq_or_angle_eq_zero_or_angle_eq_pi]
      right;right
      rcases h_aff with h0|hpi
      · have hcb : C ≠ B := by exact fun a => hbc (id (Eq.symm a))
        apply (oangle_eq_zero_iff_angle_eq_zero hab hcb).mp at h0
        left; exact h0
      · apply (oangle_eq_pi_iff_angle_eq_pi).mp at hpi
        right; exact hpi
   have hAB : AffineIndependent ℝ ![A, B] := by
    exact (two_points_affine_independent_iff_diff A B).mpr hab
   have hC_on_line : C ∈ line[ℝ, A, B] := by
      exact collinear_in_line A B C h_col hAB
   exact Or.inr (Or.inr (Or.inr ⟨hAB, hC_on_line⟩))
/-三点仿射无关 → 三点各不同-/
theorem points_distinct (A B C : ℝ²)
(h : AffineIndependent ℝ ![A, B, C]) :
  A ≠ B ∧ A ≠ C ∧ B ≠ C := by
  have h_inj := h.injective
  refine ⟨by intro h_eq; apply Fin.zero_ne_one; exact h_inj h_eq,
   by intro h_eq; apply (show (0:Fin 3)≠2 by simp only [Fin.isValue, ne_eq, Fin.reduceEq,
     not_false_eq_true]); exact h_inj h_eq,
   by intro h_eq; apply (show (1:Fin 3)≠2 by simp only [Fin.isValue, ne_eq, Fin.reduceEq,
     not_false_eq_true]); exact h_inj h_eq⟩

local notation "√" => Real.sqrt
variable {V : Type*} {P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
  [NormedAddTorsor V P]
theorem heron {p₁ p₂ p₃ : P} (h1 : p₁ ≠ p₂) (h2 : p₃ ≠ p₂) :
    let a := dist p₁ p₂
    let b := dist p₃ p₂
    let c := dist p₁ p₃
    let s := (a + b + c) / 2
    1 / 2 * a * b * Real.sin (∠ p₁ p₂ p₃) = √ (s * (s - a) * (s - b) * (s - c)) := by
  intro a b c s
  let γ := ∠ p₁ p₂ p₃
  obtain := (dist_pos.mpr h1).ne', (dist_pos.mpr h2).ne'
  have cos_rule : Real.cos γ = (a * a + b * b - c * c) / (2 * a * b) := by
    field_simp [a, b, c, γ, mul_comm,
      dist_sq_eq_dist_sq_add_dist_sq_sub_two_mul_dist_mul_dist_mul_cos_angle p₁ p₂ p₃]
  let numerator := (2 * a * b) ^ 2 - (a * a + b * b - c * c) ^ 2
  let denominator := (2 * a * b) ^ 2
  have split_to_frac : ↑1 - Real.cos γ ^ 2 = numerator / denominator := by
    field_simp [numerator, denominator, cos_rule]
  have numerator_nonneg : 0 ≤ numerator := by
    have frac_nonneg : 0 ≤ numerator / denominator :=
      (sub_nonneg.mpr (Real.cos_sq_le_one γ)).trans_eq split_to_frac
    rcases div_nonneg_iff.mp frac_nonneg with h | h
    · exact h.left
    · simpa [numerator, denominator, a, b, c, h1, h2] using le_antisymm h.right (sq_nonneg _)
  have ab2_nonneg : 0 ≤ 2 * a * b := by positivity
  calc
    1 / 2 * a * b * Real.sin γ = 1 / 2 * a * b * (√ numerator / √ denominator) := by
      rw [Real.sin_eq_sqrt_one_sub_cos_sq, split_to_frac, Real.sqrt_div numerator_nonneg] <;>
        simp [γ, angle_nonneg, angle_le_pi]
    _ = 1 / 4 * √ ((2 * a * b) ^ 2 - (a * a + b * b - c * c) ^ 2) := by
      field_simp [numerator, denominator, ab2_nonneg]; ring
    _ = ↑1 / ↑4 * √ (s * (s - a) * (s - b) * (s - c) * ↑4 ^ 2) := by simp only [s]; ring_nf
    _ = √ (s * (s - a) * (s - b) * (s - c)) := by
      rw [Real.sqrt_mul', Real.sqrt_sq, div_mul_eq_mul_div, one_mul, mul_div_cancel_right₀] <;> norm_num
/-点在直线上的等价性质-/
theorem point_in_line (A B P : ℝ²)
(h : A ≠ B) : P ∈ line[ℝ, A, B] ↔
P.1 * (B.2 - A.2) + P.2 * (A.1 - B.1) + (B.1 * A.2 - A.1 * B.2) = 0 := by {
  nth_rw 1 [show P = (P -ᵥ A) +ᵥ A by exact Eq.symm (vsub_vadd P A)]
  rw [vadd_left_mem_affineSpan_pair]
  constructor
  · intro m
    obtain⟨r,hr⟩:=m
    have t:P -ᵥ A= ⟨P.1 - A.1,P.2 - A.2⟩ :=rfl
    have t1:r • (B -ᵥ A)= ⟨r*(B.1 - A.1),r*(B.2 - A.2)⟩ :=rfl
    rw[t,t1] at hr
    simp only [Prod.mk.injEq] at hr
    obtain⟨hr1,hr2⟩:=hr
    have p1: r * (B.1 - A.1) + A.1 = P.1:=by linarith
    have p2: r * (B.2 - A.2) + A.2= P.2 :=by linarith
    simp only [← p1, ← p2]
    ring
  · intro m
    have t:P -ᵥ A= ⟨P.1 - A.1,P.2 - A.2⟩ :=rfl
    have t1:(B -ᵥ A)= ⟨(B.1 - A.1),(B.2 - A.2)⟩ :=rfl
    rw[t,t1]
    simp only [Prod.smul_mk, smul_eq_mul, Prod.mk.injEq]
    by_cases h':B.1 = A.1
    · simp only [h', sub_self, mul_zero, exists_and_left]
      have t1:P.1 * (B.2 - A.2) + (A.1 * A.2 - A.1 * B.2) = (B.2 - A.2) * (P.1 - A.1) :=by ring
      simp only [h', sub_self, mul_zero, add_zero, t1, mul_eq_zero] at m
      cases m
      case pos.inl H=>
        haveI:A = B :=Prod.ext (id (Eq.symm h')) (by linarith)
        exact False.elim (h this)
      case pos.inr H=>
        simp only [H, true_and]
        by_cases h1:B.2 = A.2
        · haveI:A = B :=Prod.ext (id (Eq.symm h')) (by linarith)
          exact False.elim (h this)
        · push_neg at h1
          have I:(B.2 - A.2) ≠ 0:=sub_ne_zero_of_ne h1
          use (P.2 - A.2) / (B.2 - A.2)
          field_simp
    · use ((P.1 - A.1) / (B.1 - A.1))
      have I:B.1 - A.1 ≠ 0:=sub_ne_zero_of_ne h'
      field_simp
      linarith[m]
}

/-三角形面积公式-/
theorem triangle_area_eq_sin (A B C : ℝ²) : S_triangle A B C = (1/2:ℝ) * dist A B * dist C B * Real.sin (∠ A B C) := by
  by_cases h_ind : AffineIndependent ℝ ![A, B, C]
  · -- 仿射无关
    have h_distinct := points_distinct A B C h_ind
    have hAB : A ≠ B := h_distinct.1
    have hCB : C ≠ B := h_distinct.2.2.symm
    set a := dist A B
    set b := dist C B
    set c := dist A C
    set s := (a + b + c) / 2
    have heron' := heron (P := ℝ²) hAB hCB
    have area_eq : S_triangle A B C = Real.sqrt (s * (s - a) * (s - b) * (s - c)) := by
      unfold S_triangle s
      simp [a,b,c,dist2_def,norm2_def]
      set sa := ((√((A.1 - B.1) ^ 2 + (A.2 - B.2) ^ 2) + √((C.1 - B.1) ^ 2 + (C.2 - B.2) ^ 2) + √((A.1 - C.1) ^ 2 + (A.2 - C.2) ^ 2)) / 2 - √((A.1 - B.1) ^ 2 + (A.2 - B.2) ^ 2)) with hsa
      set sb := ((√((A.1 - B.1) ^ 2 + (A.2 - B.2) ^ 2) + √((C.1 - B.1) ^ 2 + (C.2 - B.2) ^ 2) + √((A.1 - C.1) ^ 2 + (A.2 - C.2) ^ 2)) / 2 - √((C.1 - B.1) ^ 2 + (C.2 - B.2) ^ 2)) with hsb
      set sc := ((√((A.1 - B.1) ^ 2 + (A.2 - B.2) ^ 2) + √((C.1 - B.1) ^ 2 + (C.2 - B.2) ^ 2) + √((A.1 - C.1) ^ 2 + (A.2 - C.2) ^ 2)) / 2 - √((A.1 - C.1) ^ 2 + (A.2 - C.2) ^ 2)) with hsc
      set ab := √((A.1 - B.1) ^ 2 + (A.2 - B.2) ^ 2) with hab
      set cb := √((C.1 - B.1) ^ 2 + (C.2 - B.2) ^ 2) with hcb
      set ac := √((A.1 - C.1) ^ 2 + (A.2 - C.2) ^ 2) with hac
      set ab2 := ((A.1 - B.1) ^ 2 + (A.2 - B.2) ^ 2) with hab2
      set cb2 := ((C.1 - B.1) ^ 2 + (C.2 - B.2) ^ 2) with hcb2
      set ac2 := ((A.1 - C.1) ^ 2 + (A.2 - C.2) ^ 2) with hac2
      have sa_nonneg : 0 ≤ sa := by
         rw [hsa,show (ab + cb + ac) / 2 - ab = (cb + ac - ab)/2 by ring]
         apply div_nonneg (by
            rw [show cb=dist C B by exact hcb,show ac=dist A C by exact hac,show ab=dist A B by exact hab]
            exact sub_nonneg_of_le (by rw [add_comm]; exact PseudoMetricSpaceInst.dist_triangle A C B)
            ) (by positivity)
      have sb_nonneg : 0 ≤ sb := by
         rw [hsb,show (ab + cb + ac) / 2 - cb = (ab + ac - cb)/2 by ring]
         apply div_nonneg (by
            rw [show cb=dist C B by exact hcb,show ac=dist A C by exact hac,show ab=dist A B by exact hab,
            show dist A C=dist C A by exact PseudoMetricSpaceInst.dist_comm A C]
            exact sub_nonneg_of_le (by rw [add_comm]; exact PseudoMetricSpaceInst.dist_triangle C A B)
            ) (by positivity)
      have sc_nonneg : 0 ≤ sc := by
         rw [hsc,show (ab + cb + ac) / 2 - ac = (ab + cb - ac)/2 by ring]
         apply div_nonneg (by
            rw [show cb=dist C B by exact hcb,show ac=dist A C by exact hac,show ab=dist A B by exact hab,
            show dist C B=dist B C by exact PseudoMetricSpaceInst.dist_comm C B]
            exact sub_nonneg_of_le (by exact PseudoMetricSpaceInst.dist_triangle A B C)
            ) (by positivity)
      have r_nonneg :  0 ≤ (ab + cb + ac) / 2 * sa * sb * sc := by
         rw [show (ab + cb + ac) / 2 * sa * sb * sc = (ab + cb + ac) / 2 * (sa * sb * sc) by ring]
         apply mul_nonneg
         positivity
         positivity
      -- 两侧平方
      rw [← sq_eq_sq₀]
      repeat rw [Real.sq_sqrt]
      set curr := (A.1 * (B.2 - C.2) + B.1 * (C.2 - A.2) + C.1 * (A.2 - B.2))^2 with hcurr
      -- left = 1 / 4 * curr
      conv_lhs =>
         rw [mul_pow, sq_abs, ← hcurr]
         norm_num1
      -- right
      conv_rhs =>
         calc
            (ab + cb + ac) / 2 * sa * sb * sc = (1/16) * (4 * (ab ^ 2) * (cb ^ 2) - (ab ^ 2 + cb ^ 2 - ac ^ 2) ^ 2) := by ring
            _ = (1/16) * (4 * (ab2) * (cb2) - (ab2 + cb2 - ac2) ^ 2) := by
               rw [show (ab^2=ab2) by simp[ab,ab2];field_simp, show (cb^2=cb2) by simp[cb,cb2];field_simp, show (ac^2=ac2) by simp[ac,ac2];field_simp]
            _ = (1/4) * (A.1 * (B.2 - C.2) + B.1 * (C.2 - A.2) + C.1 * (A.2 - B.2))^2 := by
               field_simp; ring
      -- nonneg
      exact r_nonneg
      positivity
      exact Real.sqrt_nonneg ((ab + cb + ac) / 2 * sa * sb * sc)
    rw [area_eq, ← heron']
  ·
    unfold S_triangle
    apply three_points_affine_independent at h_ind
    cases' h_ind with hab hrest1
    · have h1 : A.1 = B.1 := by exact congrArg Prod.fst hab
      have h2 : A.2 = B.2 := by exact congrArg Prod.snd hab
      have hd : 0 = dist A B := by exact zero_eq_dist.mpr hab
      simp only [h1, h2]
      rw [← hd]
      simp only [one_div, sub_self, mul_zero, add_zero, zero_mul, mul_eq_zero, inv_eq_zero,
        OfNat.ofNat_ne_zero, abs_eq_zero, false_or]
      ring

    · have hbc_res (heq : C = B) :1 / 2 * |A.1 * (B.2 - C.2) + B.1 * (C.2 - A.2) + C.1 * (A.2 - B.2)| = 1 / 2 * dist A B * dist C B * Real.sin (∠ A B C):=by
        have h1 : B.1 = C.1 := by exact congrArg Prod.fst heq.symm
        have h2 : B.2 = C.2 := by exact congrArg Prod.snd heq.symm
        have hd : 0 = dist C B := by exact zero_eq_dist.mpr heq
        simp only [h1, h2]
        rw [← hd]
        simp only [one_div, sub_self, mul_zero, zero_add, zero_mul, mul_eq_zero, inv_eq_zero,
          OfNat.ofNat_ne_zero, abs_eq_zero, false_or]
        ring
      cases' hrest1 with hac hrest2
      · have h1 : A.1 = C.1 := by exact congrArg Prod.fst hac
        have h2 : A.2 = C.2 := by exact congrArg Prod.snd hac
        by_cases hbc : C ≠ B
        · have hsin : ∠ A B C = 0 := by
            rw [hac]
            exact angle_self_of_ne hbc
          simp only [h1, h2, hsin, one_div, sub_self, mul_zero, add_zero, Real.sin_zero, mul_eq_zero, inv_eq_zero,
            OfNat.ofNat_ne_zero, abs_eq_zero, false_or]
          ring
        · push_neg at hbc
          exact hbc_res hbc

      · cases' hrest2 with hbc hcol
        · exact hbc_res hbc.symm
        · have hab : A ≠ B := by apply (two_points_affine_independent_iff_diff A B).mp hcol.1
          have heq := (point_in_line A B C hab).mp hcol.2
          have h : 0 = -(C.1 * (B.2 - A.2) + C.2 * (A.1 - B.1) + (B.1 * A.2 - A.1 * B.2)) := by exact zero_eq_neg.mpr heq
          rw [show (A.1 * (B.2 - C.2) + B.1 * (C.2 - A.2) + C.1 * (A.2 - B.2)=-(C.1 * (B.2 - A.2) + C.2 * (A.1 - B.1) + (B.1 * A.2 - A.1 * B.2))) by ring, ← h]
          have hab : A ≠ B := by apply (two_points_affine_independent_iff_diff A B).mp hcol.1
          have hline := hcol.2
          have hcol : Collinear ℝ {A, B, C} := by apply collinear_line A B C hcol.1 hline
          have h := collinear_iff_eq_or_eq_or_sin_eq_zero.mp hcol
          cases' h with hab' hrest1
          · contradiction
          · cases' hrest1 with hcb hsin
            · have hd : 0 = dist C B := by exact zero_eq_dist.mpr hcb
              rw [← hd]
              simp only [one_div, abs_zero, mul_zero, zero_mul]
            · rw [hsin]
              simp only [one_div, abs_zero, mul_zero]
/-三点仿射无关等价于面积非零-/
theorem independent_iff_area_nonzero {A B C : ℝ²}:
  AffineIndependent ℝ ![A, B, C] ↔ S_triangle A B C ≠ 0 := by
   constructor
   ·  intro h
      have hindep: A ≠ B ∧ A ≠ C ∧ B ≠ C :=points_distinct A B C h
      rw [triangle_area_eq_sin A B C]
      replace h := oangle_ne_zero_and_ne_pi_iff_affineIndependent.mpr h
      simp only [one_div, ne_eq, mul_eq_zero, inv_eq_zero,
        OfNat.ofNat_ne_zero, dist_eq_zero, false_or, not_or]
      split_ands
      · exact Ne.symm (by exact hindep.1.symm)
      · exact Ne.symm (by exact hindep.2.2)
      · by_contra w
        have sin_range1 : 0 ≤ ∠ A B C := by exact angle_nonneg A B C
        have sin_range2 : ∠ A B C ≤ Real.pi := by exact angle_le_pi A B C
        have sin_val : ∠ A B C = 0 ∨ ∠ A B C = Real.pi :=
        sin_eq_zero_iff_angle_eq_zero_or_angle_eq_pi.mp w
        rcases sin_val with sin0|sinpi
        ·  have h1 : ∡ A B C = 0 := by
              rw [angle_eq_abs_oangle_toReal] at sin0
              simp only [abs_eq_zero, Real.Angle.toReal_eq_zero_iff] at sin0
              exact sin0
              exact Ne.symm (by exact hindep.1.symm)
              exact Ne.symm (by exact hindep.2.2)
           exact h.1 h1
        ·  have h2 : ∡ A B C = Real.pi := by
              apply oangle_eq_pi_iff_angle_eq_pi.mpr
              exact sinpi
           exact h.2 h2
   ·  intro h
      apply oangle_ne_zero_and_ne_pi_iff_affineIndependent.mp
      rw [triangle_area_eq_sin] at h
      simp only [one_div, ne_eq, mul_eq_zero, inv_eq_zero,
       OfNat.ofNat_ne_zero, dist_eq_zero, false_or, not_or] at h
      have hsin : Real.sin (∠ A B C) ≠ 0 := by exact h.2
      have h1 : ∠ A B C ≠ 0 := by
         by_contra w; simp [w] at hsin
      have h2 : ∠ A B C ≠ Real.pi := by
         by_contra w; simp [w] at hsin
      have h1' : ∡ A B C ≠ 0 := by
         by_contra w
         have hab := h.1.1
         have hcb := h.1.2
         apply (oangle_eq_zero_iff_angle_eq_zero hab hcb).mp at w
         exact h1 w
      have h2' : ∡ A B C ≠ Real.pi := by
         by_contra w
         apply (oangle_eq_pi_iff_angle_eq_pi).mp at w
         exact h2 w
      exact ⟨h1',h2'⟩


theorem IMO_1987_5 {n} (hn:n ≥ 3):
  ∃ A : ℕ → ℝ²,∀ i ∈ Finset.range n,∀ j ∈ Finset.range n , i ≠ j → (¬ ∃ p q :ℤ ,p ≠ 0 ∧ Int.gcd p q = 1∧ dist (A i) (A j) = (q:ℝ) / p) ∧
  (∀ i∈ Finset.range n,∀ j∈ Finset.range n,∀ k∈ Finset.range n, i ≠ j → i ≠ k → j ≠ k → ((AffineIndependent ℝ ![A i,A j,A k]) ∧ (∃ p q : ℤ , S_triangle (A i) (A j) (A k) = (q:ℝ) / p))):=
by
  use (fun k => (k , k^2))
  intro i hi j hj hij
  constructor
  ·
    by_contra w
    obtain⟨p,q,hp,hpq,w⟩:=w
    simp[dist,norm2_def,show (((i:ℝ) - ↑j) ^ 2 + (↑i ^ 2 - ↑j ^ 2) ^ 2) = (i - j) ^ 2 * (1 + (i + j) ^ 2) by ring] at w
    set d := |(i - j : ℤ)| with hd
    set s := (i + j : ℤ) with hs
    have d_pos : 0 < d := by
      rw [abs_pos, sub_ne_zero]
      exact (Mathlib.Tactic.Zify.natCast_ne i j).mp hij
    have d_real : |(i:ℝ) - j| = d := by rw [Int.cast_abs]; simp
    have : |(i:ℝ) - j| ^ 2 = (↑i - ↑j) ^ 2 := by
      simp [sq_abs]
    have d_real' : ((i:ℝ) - j) ^ 2 = d ^ 2 := by
      rw [← this, d_real]
    rw [d_real'] at w
    have m1 : (d:ℝ) * Real.sqrt (1 + (s:ℝ)^2) = (q:ℝ)/p := by
      field_simp at w
      apply_fun (· / (p:ℝ)) at w
      have hp_pos : (p:ℝ)≠0:=by exact Int.cast_ne_zero.mpr hp
      have : (p:ℝ)/p=1:=by exact (div_eq_one_iff_eq hp_pos).mpr rfl
      simp [← mul_div_assoc', this, mul_one] at w
      simp [s]
      exact w
    clear w
    have m2 : (d:ℝ)^2 * (1 + (s:ℝ)^2) = (q:ℝ)^2 / (p:ℝ)^2 := by
      have h1 : (d : ℝ) * √(1 + (s : ℝ) ^ 2) = (q : ℝ) / (p : ℝ) := by
        exact_mod_cast m1
      have h2 : ((d : ℝ) * √(1 + (s : ℝ) ^ 2)) ^ 2 = ((q : ℝ) / (p : ℝ)) ^ 2 := by
        rw [h1]
      have h3 : ((d : ℝ) * √(1 + (s : ℝ) ^ 2)) ^ 2 = (d : ℝ) ^ 2 * (1 + (s : ℝ) ^ 2) := by
        calc
          ((d : ℝ) * √(1 + (s : ℝ) ^ 2)) ^ 2
              = (d : ℝ) ^ 2 * (√(1 + (s : ℝ) ^ 2) ^ 2) := by ring
          _ = (d : ℝ) ^ 2 * (1 + (s : ℝ) ^ 2) := by
            rw [Real.sq_sqrt]
            positivity
      have h4 : ((q : ℝ) / (p : ℝ)) ^ 2 = (q : ℝ) ^ 2 / (p : ℝ) ^ 2 := by
        field_simp
      rw [h3, h4] at h2
      exact_mod_cast h2
    have m3 : (q:ℝ)^2 = (d:ℝ)^2 * (1 + (s:ℝ)^2) * (p:ℝ)^2 := by
      rw [m2]
      field_simp
    norm_cast at m3
    have hs_pos : s > 0 := by
      simp [s]
      simp only [Finset.mem_range] at hi hj
      -- We know that $i$ and $j$ are natural numbers, so they are non-negative
      have h3 : i ≥ 0 := by omega
      have h4 : j ≥ 0 := by omega
      -- When cast to integers, they are still non-negative
      have h5 : (i : ℤ) ≥ 0 := by exact_mod_cast h3
      have h6 : (j : ℤ) ≥ 0 := by exact_mod_cast h4
      -- Assume for contradiction that their sum is less or equal to 0
      by_contra h
      push_neg at h
      -- Since they are non-negative integers, the only way their sum is <= 0 is if both are 0
      have h9 : (i : ℤ) = 0 := by omega
      have h10 : (j : ℤ) = 0 := by omega
      -- Cast back to natural numbers
      have h11 : i = 0 := by exact_mod_cast h9
      have h12 : j = 0 := by exact_mod_cast h10
      -- But then i = j, contradicting hij
      have h13 : i = j := by omega
      tauto
    have h_sq_lt : s^2 < s^2 + 1 := by linarith
    have h_sq_lt' : s^2 + 1 < (s + 1)^2 := by
      have h1 : (s + 1 : ℤ) ^ 2 = s^2 + 2 * s + 1 := by
        ring
      rw [h1]
      have h2 : s > 0 := hs_pos
      have h3 : 2 * s > 0 := by linarith
      linarith
    have helper_lemma1 {s t : ℤ} (h₀ : s^2 < t) (h₁ : t < (s + 1)^2) (hs : s > 0): ¬ IsSquare t := by
      intro h
      rcases h with ⟨k, hk⟩
      have h2 : s ^ 2 < k ^ 2 := by nlinarith
      have h3 : k ^ 2 < (s + 1) ^ 2 := by nlinarith
      by_cases hk2 : k ≥ 0
      · -- Case k ≥ 0
        have h4 : k < s + 1 := by
          nlinarith [sq_nonneg (k - (s + 1) : ℤ), sq_nonneg (k : ℤ), sq_nonneg ((s : ℤ)), sq_nonneg ((s + 1 : ℤ)), mul_pos (show 0 < s by linarith) (show 0 < s + 1 by nlinarith)]
        have h5 : s < k := by
          nlinarith [sq_nonneg (k - s : ℤ), sq_nonneg (k : ℤ), sq_nonneg ((s : ℤ)), mul_pos (show 0 < s by linarith) (show 0 < s + 1 by nlinarith), sq_nonneg (k + s : ℤ)]
        have h7 : k ≥ s + 1 := by omega
        linarith
      · -- Case k < 0
        have hk2 : k < 0 := by omega
        have h4 : s < -k := by
          nlinarith [sq_nonneg (k : ℤ), sq_nonneg ((-k : ℤ)), sq_nonneg ((s : ℤ)), sq_nonneg ((s + 1 : ℤ)), mul_pos (show 0 < s by linarith) (show 0 < s + 1 by nlinarith), sq_nonneg (k + s : ℤ), sq_nonneg (k - s : ℤ)]
        have h5 : -k < s + 1 := by
          nlinarith [sq_nonneg (k : ℤ), sq_nonneg ((-k : ℤ)), sq_nonneg ((s : ℤ)), sq_nonneg ((s + 1 : ℤ)), mul_pos (show 0 < s by linarith) (show 0 < s + 1 by nlinarith), sq_nonneg (k + s : ℤ), sq_nonneg (k - s : ℤ)]
        have h6 : k > -s - 1 := by omega
        have h7 : k ≤ -s - 1 := by omega
        linarith
    have m4 : ¬IsSquare (s^2 + 1) := by
      intro ⟨t, ht⟩
      rw [← pow_two] at ht
      have t1 : s ^ 2 < t ^ 2 := by exact Int.lt.intro ht
      have t2 : t ^ 2 < (s + 1) ^ 2 := by rw [ht] at h_sq_lt'; exact h_sq_lt'
      have t3 : ¬IsSquare (t^2) := by
        set t' := t^2 with ht'
        exact helper_lemma1 t1 t2 hs_pos
      have t4 : IsSquare (t^2) := by exact IsSquare.sq t
      contradiction
    have helper_lemma2 {a b c : ℤ} (h : a^2 = b^2 * c) (hb : b ≠ 0): IsSquare c := by
      have h2 : b^2 ∣ a^2 := by
        use c
      have h7 : b ∣ a := by
        have h8 : b^2 ∣ a^2 := h2
        have h11 : (b : ℤ) ∣ (a : ℤ) := by
          apply (Int.pow_dvd_pow_iff (by norm_num)).mp at h8
          exact h8
        exact h11
      rcases h7 with ⟨k, hk⟩
      have h12 : (b * k) ^ 2 = b^2 * c := by
        have h13 : (b * k : ℤ) = (a : ℤ) := by
          linarith
        have h14 : (b * k : ℤ) ^ 2 = (a : ℤ) ^ 2 := by
          rw [show (b * k : ℤ) = (a : ℤ) by linarith]
        have h15 : (a : ℤ) ^ 2 = b^2 * c := by
          nlinarith
        nlinarith
      have h13 : (b * k) ^ 2 = b^2 * (k ^ 2 : ℤ) := by
        ring
      have h14 : c = k ^ 2 := by
        have h15 : b^2 * (k ^ 2 : ℤ) = b^2 * c := by
          nlinarith [h13, h12]
        have h16 : b^2 ≠ 0 := by
          apply pow_ne_zero 2
          exact hb
        have h17 : k ^ 2 = c := by
          apply (mul_left_inj' (show (b ^ 2 : ℤ) ≠ 0 by
            exact h16
          )).mp
          linarith
        linarith
      have h18 : IsSquare (c : ℤ) := by
        use k
        all_goals nlinarith
      exact h18
    have m5 : IsSquare (s^2 + 1) := by
      let a : ℤ := q
      let b : ℤ := (d * p)
      let c : ℤ := (1 + s ^ 2)
      have hb : b ≠ 0 := by
        simp [b, mul_nonneg]
        omega
      have heq : a^2=b^2*c := by
        nth_rw 2 [mul_comm] at m3
        rw [mul_assoc, mul_comm] at m3
        simp [a,b,c,mul_pow]
        exact m3
      have final : IsSquare c := by exact helper_lemma2 heq hb
      simp [c] at final
      rw [add_comm]
      exact final
    contradiction
  ·
    intro i hi j hj k hk hij hik hjk
    constructor
    ·
      simp
      simp [independent_iff_area_nonzero, S_triangle]
      simp only [Finset.mem_range] at hi hj hk
      intro h
      have eq1 : (i : ℤ) * ((j : ℤ) ^ 2 - (k : ℤ) ^ 2) + (j : ℤ) * ((k : ℤ) ^ 2 - (i : ℤ) ^ 2) + (k : ℤ) * ((i : ℤ) ^ 2 - (j : ℤ) ^ 2) = (0 : ℤ) := by
        exact_mod_cast h
      have eq2 : (i : ℤ) * ((j : ℤ) ^ 2 - (k : ℤ) ^ 2) + (j : ℤ) * ((k : ℤ) ^ 2 - (i : ℤ) ^ 2) + (k : ℤ) * ((i : ℤ) ^ 2 - (j : ℤ) ^ 2) = (i - j : ℤ) * (j - k : ℤ) * (k - i : ℤ) := by
        ring
      rw [eq2] at eq1
      have h4 : (i - j : ℤ) * (j - k : ℤ) * (k - i : ℤ) = 0 := by
        linarith
      cases' (mul_eq_zero.mp h4) with h5 h6
      cases' (mul_eq_zero.mp h5) with h7 h8
      · -- Case `i - j = 0`, so `i = j`.
        have h9 : i = j := by
          omega
        exfalso
        exact hij (by omega)
      · -- Case `j - k = 0`, so `j = k`.
        have h11 : j = k := by
          omega
        exfalso
        exact hjk (by omega)
      · -- Case `k - i = 0`, so `k = i`.
        have h12 : k = i := by
          omega
        exfalso
        have h13 : i = k := by omega
        tauto

    ·
      simp[S_triangle]
      use 2,(abs (i * (j ^ 2 - k ^ 2) + ↑j * (↑k ^ 2 - ↑i ^ 2) + ↑k * (↑i ^ 2 - ↑j ^ 2)))
      field_simp
