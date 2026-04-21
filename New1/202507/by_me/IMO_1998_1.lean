import Mathlib

namespace Geo

open EuclideanGeometry

/-基础定义-/
notation "ℝ²" => ℝ × ℝ

instance: MetricSpace ℝ² :=Prod.metricSpaceMax

noncomputable instance norm_inst : Norm ℝ² where
  norm := fun xy => √(xy.1 ^ 2 + xy.2 ^ 2)

lemma norm_def { xy : ℝ² } : ‖xy‖ = √(xy.1 ^ 2 + xy.2 ^ 2) := rfl

noncomputable instance dist_inst : Dist ℝ² where
  dist := fun x y => ‖x - y‖

lemma const_mul_norm {a:ℝ²} {b:ℝ}(hb:b ≥ 0) : b * ‖a‖ =‖b • a‖ :=by
  simp only [norm, Prod.smul_fst, smul_eq_mul, Prod.smul_snd]
  rw[show ((b * a.1) ^ 2 + (b * a.2) ^ 2) = b^2 *(((a.1) ^ 2 + (a.2) ^ 2)) by ring]
  nth_rw 1 [show b = Real.sqrt (b ^ 2) by exact Eq.symm (Real.sqrt_sq hb)]
  refine Eq.symm (Real.sqrt_mul (sq_nonneg b) (a.1 ^ 2 + a.2 ^ 2))

lemma dist_def { x y : ℝ² } : dist x y = ‖x - y‖ := rfl

noncomputable instance PseudoMetricSpaceInst : PseudoMetricSpace ℝ² where
  dist_self := by
    intro x
    simp only [dist, sub_self, norm, Prod.fst_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, Prod.snd_zero, add_zero, Real.sqrt_zero]
  dist_comm := by
    intro x y
    simp only [dist, norm, Prod.fst_sub, Prod.snd_sub]
    ring_nf
  dist_triangle := by
    intro x y z
    simp only [dist, norm, Prod.fst_sub, Prod.snd_sub]
    refine Real.sqrt_le_iff.mpr ?_
    constructor
    · simp only[add_nonneg,Real.sqrt_nonneg]
    simp_rw [pow_two, mul_add, add_mul, ← pow_two]
    rw [Real.sq_sqrt, Real.sq_sqrt]
    repeat on_goal 2 => positivity
    rw [← add_assoc, add_assoc ((x.1 - y.1) ^ 2 + (x.2 - y.2) ^ 2), mul_comm, ← two_mul]
    rw [add_right_comm]
    refine sub_le_iff_le_add'.mp ?_
    rw [show (x.1 - z.1) ^ 2 + (x.2 - z.2) ^ 2 - ((x.1 - y.1) ^ 2 +
     (x.2 - y.2) ^ 2 + ((y.1 - z.1) ^ 2 + (y.2 - z.2) ^ 2))
    = 2 * ((x.1 - y.1) * (y.1 - z.1) + (x.2 - y.2) * (y.2 - z.2)) by ring]
    refine (mul_le_mul_iff_of_pos_left ?_).mpr ?_
    · positivity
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
  dist_eq := fun _ _ => dist_def
  eq_of_dist_eq_zero := by
    intro x y h
    simp only [dist, norm, Prod.fst_sub, Prod.snd_sub] at h
    rw [← Complex.dist_mk] at h
    rw [@dist_eq_zero] at h
    simp only [Complex.mk.injEq] at h
    exact Prod.ext_iff.mpr h
}

noncomputable instance InnerProductSpaceInst : InnerProductSpace ℝ ℝ² := {
  norm_inst with
  inner := fun a b => a.1 * b.1 + a.2 * b.2
  norm_sq_eq_inner := by
    intro x
    simp only [RCLike.re_to_real, norm]
    rw [Real.sq_sqrt];
    · simp only[pow_two]
    refine add_nonneg (sq_nonneg x.1) (sq_nonneg x.2)
  norm_smul_le := by
    intro c x
    simp only [norm, Prod.smul_fst, smul_eq_mul, Prod.smul_snd]
    rw [mul_pow, mul_pow, ← mul_add, Real.sqrt_mul]
    · apply le_of_eq
      congr
      exact Real.sqrt_sq_eq_abs c
    positivity
  conj_symm := by
    intro x y
    simp only [conj_trivial]
    rw[mul_comm]
    nth_rw 2 [mul_comm]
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
    simp only [dist, vsub_eq_sub]

instance:Fact (Module.finrank ℝ (ℝ × ℝ) = 2):=
{ out := by simp only [Module.finrank_prod,Module.finrank_self, Nat.reduceAdd] }

noncomputable instance:Module.Oriented ℝ (ℝ × ℝ) (Fin 2) :=
{ positiveOrientation := (Basis.orientation (Basis.finTwoProd ℝ)) }


/-三角形面积定义-/
noncomputable def S_triangle :ℝ² → ℝ² → ℝ² → ℝ :=
fun a b c => ((1:ℝ) / 2) * abs (a.1 * (b.2 - c.2) + b.1 * (c.2 - a.2) + c.1 * (a.2 - b.2))

scoped notation "S▵" => Geo.S_triangle

/-三角形面积字母交换性-/
@[simp]
theorem S_tri_eq_A_C_B {A B C : ℝ²}:S▵ A B C = S▵ A C B :=by
  simp only [S_triangle, one_div, mul_eq_mul_left_iff, inv_eq_zero, OfNat.ofNat_ne_zero, or_false]
  refine abs_eq_abs.mpr (by right;ring)

@[simp]
theorem S_tri_eq_C_B_A {A B C : ℝ²}:S▵ A B C = S▵ C B A :=by
  simp only [S_triangle, one_div, mul_eq_mul_left_iff, inv_eq_zero, OfNat.ofNat_ne_zero, or_false]
  refine abs_eq_abs.mpr (by right;ring)

@[simp]
theorem S_tri_eq_B_A_C {A B C : ℝ²}:S▵ A B C = S▵ B A C :=by
  simp only [S_triangle, one_div, mul_eq_mul_left_iff, inv_eq_zero, OfNat.ofNat_ne_zero, or_false]
  refine abs_eq_abs.mpr (by right;ring)

@[simp]
theorem S_tri_eq_B_C_A {A B C : ℝ²}:S▵ A B C = S▵ B C A :=by
  simp only [S_triangle, one_div, mul_eq_mul_left_iff, inv_eq_zero, OfNat.ofNat_ne_zero, or_false]
  refine abs_eq_abs.mpr (by left;ring)

@[simp]
theorem S_tri_eq_C_A_B {A B C : ℝ²}:S▵ A B C = S▵ C A B :=by
  simp only [S_triangle, one_div, mul_eq_mul_left_iff, inv_eq_zero, OfNat.ofNat_ne_zero, or_false]
  refine abs_eq_abs.mpr (by left;ring)

/-引理-/
theorem injective_pair_iff_ne {α : Type*} {x y : α} :
    Function.Injective ![x, y] ↔ x ≠ y := by
  refine ⟨fun h ↦ ?_, fun h a b h' ↦ ?_⟩
  · simpa using h.ne Fin.zero_ne_one
  · fin_cases a <;> fin_cases b <;> aesop

/-两点仿射无关 ↔ 两点不同-/
@[simp]
theorem two_points_affine_independent_iff_diff {A B : ℝ²} :
  AffineIndependent ℝ ![A, B] ↔ A ≠ B := by
    refine⟨by intro h; exact injective_pair_iff_ne.mp h.injective,
    by intro h; exact affineIndependent_of_ne ℝ h⟩

/-三点仿射无关 → 三点各不同-/
theorem points_distinct {A B C : ℝ²}
(h : AffineIndependent ℝ ![A, B, C]) :
  A ≠ B ∧ A ≠ C ∧ B ≠ C := by
  have h_inj := h.injective
  refine ⟨by intro h_eq; apply Fin.zero_ne_one; exact h_inj h_eq,
   by intro h_eq; apply (show (0:Fin 3)≠2 by simp only [Fin.isValue, ne_eq, Fin.reduceEq,
     not_false_eq_true]); exact h_inj h_eq,
   by intro h_eq; apply (show (1:Fin 3)≠2 by simp only [Fin.isValue, ne_eq, Fin.reduceEq,
     not_false_eq_true]); exact h_inj h_eq⟩

/-- The condition for a point to be in the affine span, in terms of `vectorSpan`. -/
lemma mem_affineSpan_iff_exists {p : P} {s : Set P}
[Ring k] [AddCommGroup V] [Module k V] [AddTorsor V P] : p ∈ affineSpan k s ↔
    ∃ p₁ ∈ s, ∃ v ∈ vectorSpan k s, p = v +ᵥ p₁ :=
  Iff.rfl

/-共线交换律-/
@[simp]
theorem collinear_eq_A_C_B {A B C : ℝ²}: Collinear ℝ {A, B, C} ↔ Collinear ℝ {A, C, B} := by
  sorry

/-三点共线 → C在AB上-/
theorem collinear_in_line {A B C : ℝ²} (h : Collinear ℝ {A, B, C})
(hab : A ≠ B):
  C ∈ affineSpan ℝ {A, B} := by
  rw [collinear_iff_exists_forall_eq_smul_vadd] at h
  obtain ⟨p, (v : ℝ × ℝ), h⟩ := h
  have hA := h A (Set.mem_insert A {B, C})
  rcases hA with ⟨rA, hA⟩
  have hB := h B (Set.mem_insert_of_mem _ (Set.mem_insert B {C}))
  rcases hB with ⟨rB, hB⟩
  have hC := h C (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton C)))
  rcases hC with ⟨rC, hC⟩
  have hAB_vec : B -ᵥ A = (rB - rA) • v := by
    rw [hA, hB,sub_smul, vadd_eq_add, vsub_eq_sub]
    exact add_sub_add_right_eq_sub (rB • v) (rA • v) p
  have hAC_vec : C -ᵥ A = (rC - rA) • v := by
    rw [hA, hC,sub_smul, vadd_eq_add, vsub_eq_sub]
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
  refine (mem_affineSpan_iff_exists).mpr ?_
  use A
  constructor
  · exact Set.mem_insert A {B}
  · use (((rC - rA) / (rB - rA)) • (B -ᵥ A))
    constructor
    · exact smul_vsub_rev_mem_vectorSpan_pair ((rC - rA) / (rB - rA)) A B
    · exact (eq_vadd_iff_vsub_eq C (((rC - rA) / (rB - rA)) • (B -ᵥ A)) A).mpr hC_expr

/-A = B 与 AB仿射相关-/
@[simp]
theorem affine_independent_same_false (A B : ℝ²) (h : A = B):
  AffineIndependent ℝ ![A, B] → False := by
  intro h_ind
  exact (two_points_affine_independent_iff_diff).mp h_ind h

/-A = B 与 ABC仿射无关-/
@[simp]
theorem affine_independent_same_false' (A B C : ℝ²) (h : A = B):
  AffineIndependent ℝ ![A, B, C] → False := by
  intro h_ind
  replace h_ind :=points_distinct h_ind
  exact h_ind.1 h

/-三点仿射有关 → 存在两点相同 或 三点共线-/
theorem three_points_affine_independent (A B C : ℝ²) (h : ¬ AffineIndependent ℝ ![A, B, C]) :
  A = B ∨ A = C ∨ B = C ∨ (A ≠ B ∧ C ∈ line[ℝ, A, B]):= by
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
   have hC_on_line : C ∈ line[ℝ, A, B] := by
      exact collinear_in_line h_col hab
   exact Or.inr (Or.inr (Or.inr ⟨hab, hC_on_line⟩))

/-C在AB上则ABC共线-/
theorem collinear_line (A B C : ℝ²) (hc : C ∈ affineSpan ℝ {A, B}):
  Collinear ℝ {A, B, C} := by
  have h : Collinear ℝ {C, A, B} :=
  collinear_insert_of_mem_affineSpan_pair (p₁ := C) (p₂ := A) (p₃ := B) hc
  rw [collinear_iff_exists_forall_eq_smul_vadd] at h ⊢
  obtain ⟨p, d, h⟩ := h
  use p, d
  intro x hx
  cases hx with
  | inl hx => rw [hx]; exact h _ (Or.inr (Or.inl rfl))
  | inr hx => cases hx with
    | inl hx => rw [hx]; exact h _ (Or.inr (Or.inr rfl))
    | inr hx => rw [hx]; exact h _ (Or.inl rfl)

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
      linarith[m]}

/-海伦公式-/
local notation "√" => Real.sqrt
theorem heron {p₁ p₂ p₃ : ℝ²} (h1 : p₁ ≠ p₂) (h2 : p₃ ≠ p₂) :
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
    · have denom_pos : 0 < denominator := by
        simp only [denominator]; apply pow_pos
        exact mul_pos (mul_pos (zero_lt_two) (dist_pos.mpr h1)) (dist_pos.mpr h2)
      exfalso; exact not_le_of_gt denom_pos h.2
  have ab2_nonneg : 0 ≤ 2 * a * b := by positivity
  calc
    1 / 2 * a * b * Real.sin γ = 1 / 2 * a * b * (√ numerator / √ denominator) := by
      rw [Real.sin_eq_sqrt_one_sub_cos_sq, split_to_frac, Real.sqrt_div numerator_nonneg] <;>
        simp only [γ, angle_nonneg, angle_le_pi]
    _ = 1 / 4 * √ ((2 * a * b) ^ 2 - (a * a + b * b - c * c) ^ 2) := by
      field_simp [numerator, denominator, ab2_nonneg]; ring
    _ = ↑1 / ↑4 * √ (s * (s - a) * (s - b) * (s - c) * ↑4 ^ 2) := by simp only [s]; ring_nf
    _ = √ (s * (s - a) * (s - b) * (s - c)) := by
      rw [Real.sqrt_mul', Real.sqrt_sq, div_mul_eq_mul_div, one_mul, mul_div_cancel_right₀]
      <;> norm_num

/-三角形面积公式-/
theorem triangle_area_eq_sin (A B C : ℝ²) :
S▵ A B C = (1/2:ℝ) * dist A B * dist C B * Real.sin (∠ A B C) := by
  by_cases h_ind : AffineIndependent ℝ ![A, B, C]
  · have h_distinct := points_distinct h_ind
    set a := dist A B
    set b := dist C B
    set c := dist A C
    set s := (a + b + c) / 2
    have heron' := heron h_distinct.1 h_distinct.2.2.symm
    have area_eq : S_triangle A B C = Real.sqrt (s * (s - a) * (s - b) * (s - c)) := by
      unfold S_triangle s
      simp [a,b,c,dist_def,norm_def]
      set sa := ((√((A.1 - B.1) ^ 2 + (A.2 - B.2) ^ 2) + √((C.1 - B.1) ^ 2 +
      (C.2 - B.2) ^ 2) + √((A.1 - C.1) ^ 2 + (A.2 - C.2) ^ 2)) / 2 -
      √((A.1 - B.1) ^ 2 + (A.2 - B.2) ^ 2)) with hsa
      set sb := ((√((A.1 - B.1) ^ 2 + (A.2 - B.2) ^ 2) + √((C.1 - B.1) ^ 2 +
      (C.2 - B.2) ^ 2) + √((A.1 - C.1) ^ 2 + (A.2 - C.2) ^ 2)) / 2 -
      √((C.1 - B.1) ^ 2 + (C.2 - B.2) ^ 2)) with hsb
      set sc := ((√((A.1 - B.1) ^ 2 + (A.2 - B.2) ^ 2) + √((C.1 - B.1) ^ 2 +
      (C.2 - B.2) ^ 2) + √((A.1 - C.1) ^ 2 + (A.2 - C.2) ^ 2)) / 2 -
      √((A.1 - C.1) ^ 2 + (A.2 - C.2) ^ 2)) with hsc
      set ab := √((A.1 - B.1) ^ 2 + (A.2 - B.2) ^ 2) with hab
      set cb := √((C.1 - B.1) ^ 2 + (C.2 - B.2) ^ 2) with hcb
      set ac := √((A.1 - C.1) ^ 2 + (A.2 - C.2) ^ 2) with hac
      set ab2 := ((A.1 - B.1) ^ 2 + (A.2 - B.2) ^ 2) with hab2
      set cb2 := ((C.1 - B.1) ^ 2 + (C.2 - B.2) ^ 2) with hcb2
      set ac2 := ((A.1 - C.1) ^ 2 + (A.2 - C.2) ^ 2) with hac2
      have sa_nonneg : 0 ≤ sa := by
         rw [hsa,show (ab + cb + ac) / 2 - ab = (cb + ac - ab)/2 by ring]
         apply div_nonneg (by
            rw [show cb=dist C B by exact hcb,show ac=dist A C by exact hac,
            show ab=dist A B by exact hab]
            exact sub_nonneg_of_le (by
            rw [add_comm];exact PseudoMetricSpaceInst.dist_triangle A C B)
            ) (zero_le_two)
      have sb_nonneg : 0 ≤ sb := by
         rw [hsb,show (ab + cb + ac) / 2 - cb = (ab + ac - cb)/2 by ring]
         apply div_nonneg (by
            rw [show cb=dist C B by exact hcb,show ac=dist A C by exact hac,
            show ab=dist A B by exact hab,
            show dist A C=dist C A by exact PseudoMetricSpaceInst.dist_comm A C]
            exact sub_nonneg_of_le (by
            rw [add_comm];exact PseudoMetricSpaceInst.dist_triangle C A B)
            ) (zero_le_two)
      have sc_nonneg : 0 ≤ sc := by
         rw [hsc,show (ab + cb + ac) / 2 - ac = (ab + cb - ac)/2 by ring]
         apply div_nonneg (by
            rw [show cb=dist C B by
            exact hcb,show ac=dist A C by exact hac,show ab=dist A B by exact hab,
            show dist C B=dist B C by exact PseudoMetricSpaceInst.dist_comm C B]
            exact sub_nonneg_of_le (PseudoMetricSpaceInst.dist_triangle A B C)
            ) (zero_le_two)
      have r_nonneg :  0 ≤ (ab + cb + ac) / 2 * sa * sb * sc := by
         rw [show (ab + cb + ac) / 2 * sa * sb * sc = (ab + cb + ac) / 2 * (sa * sb * sc) by
         simp only [mul_assoc]]
         apply mul_nonneg
         positivity
         positivity
      rw [← sq_eq_sq₀]
      repeat rw [Real.sq_sqrt]
      set curr := (A.1 * (B.2 - C.2) + B.1 * (C.2 - A.2) + C.1 * (A.2 - B.2))^2 with hcurr
      conv_lhs =>
         rw [mul_pow, sq_abs, ← hcurr]
         norm_num1
      conv_rhs =>
         calc
            (ab + cb + ac) / 2 * sa * sb * sc = (1/16) * (4 * (ab ^ 2) * (cb ^ 2)
             - (ab ^ 2 + cb ^ 2 - ac ^ 2) ^ 2) := by ring
            _ = (1/16) * (4 * (ab2) * (cb2) - (ab2 + cb2 - ac2) ^ 2) := by
               rw [show (ab^2=ab2) by simp only [ab, ab2];field_simp,
                show (cb^2=cb2) by simp only[cb,cb2];field_simp,
                show (ac^2=ac2) by simp only[ac,ac2];field_simp]
            _ = (1/4) * (A.1 * (B.2 - C.2) + B.1 * (C.2 - A.2) + C.1 * (A.2 - B.2))^2 := by
               field_simp; ring
      exact r_nonneg
      positivity
      exact Real.sqrt_nonneg ((ab + cb + ac) / 2 * sa * sb * sc)
    rw [area_eq, ← heron']
  · unfold S_triangle
    apply three_points_affine_independent at h_ind
    rcases h_ind with hab|hrest1
    · simp only [congrArg Prod.fst hab, congrArg Prod.snd hab,
      ← zero_eq_dist.mpr hab,one_div, sub_self, mul_zero, add_zero, zero_mul,
      mul_eq_zero, inv_eq_zero,OfNat.ofNat_ne_zero, abs_eq_zero, false_or]
      ring
    · have hbc_res (heq : C = B) :1 / 2 * |A.1 * (B.2 - C.2) + B.1 * (C.2 - A.2) +
      C.1 * (A.2 - B.2)| = 1 / 2 * dist A B * dist C B * Real.sin (∠ A B C):=by
        simp only [congrArg Prod.fst heq.symm, congrArg Prod.snd heq.symm,← zero_eq_dist.mpr heq,
        one_div, sub_self, mul_zero, zero_add, zero_mul, mul_eq_zero, inv_eq_zero,
        OfNat.ofNat_ne_zero, abs_eq_zero, false_or]
        ring
      rcases hrest1 with hac|hrest2
      · by_cases hbc : C ≠ B
        · have hsin : ∠ A B C = 0 := by
            rw [hac]
            exact angle_self_of_ne hbc
          simp only [congrArg Prod.fst hac, congrArg Prod.snd hac,
          hsin, one_div, sub_self, mul_zero, add_zero,
            Real.sin_zero, mul_eq_zero, inv_eq_zero,
            OfNat.ofNat_ne_zero, abs_eq_zero, false_or]
          ring
        · push_neg at hbc
          exact hbc_res hbc
      · rcases hrest2 with hbc|hcol
        · exact hbc_res hbc.symm
        · have hab : A ≠ B :=hcol.1
          have h : 0 = -(C.1 * (B.2 - A.2) + C.2 * (A.1 - B.1) + (B.1 * A.2 - A.1 * B.2)) :=
          zero_eq_neg.mpr ((point_in_line A B C hab).mp hcol.2)
          rw [show (A.1 * (B.2 - C.2) + B.1 * (C.2 - A.2) + C.1 * (A.2 - B.2)=
          -(C.1 * (B.2 - A.2) + C.2 * (A.1 - B.1) + (B.1 * A.2 - A.1 * B.2))) by ring, ← h]
          rcases (collinear_iff_eq_or_eq_or_sin_eq_zero.mp (collinear_line A B C (hcol.2))) with
          hab'|hrest1
          · contradiction
          · rcases hrest1 with hcb|hsin
            · rw [← zero_eq_dist.mpr hcb]
              simp only [one_div, abs_zero, mul_zero, zero_mul]
            · rw [hsin]
              simp only [one_div, abs_zero, mul_zero]

/-三点仿射无关等价于面积非零-/
theorem independent_iff_area_nonzero {A B C : ℝ²}:
  AffineIndependent ℝ ![A, B, C] ↔ S_triangle A B C ≠ 0 := by
   constructor
   ·  intro h
      have hindep: A ≠ B ∧ A ≠ C ∧ B ≠ C :=points_distinct h
      rw [triangle_area_eq_sin A B C]
      replace h := oangle_ne_zero_and_ne_pi_iff_affineIndependent.mpr h
      simp only [one_div, ne_eq, mul_eq_zero, inv_eq_zero,
        OfNat.ofNat_ne_zero, dist_eq_zero, false_or, not_or]
      split_ands
      · exact Ne.symm (hindep.1.symm)
      · exact Ne.symm (hindep.2.2)
      · by_contra w
        have sin_val : ∠ A B C = 0 ∨ ∠ A B C = Real.pi :=
        sin_eq_zero_iff_angle_eq_zero_or_angle_eq_pi.mp w
        rcases sin_val with sin0|sinpi
        ·  have h1 : ∡ A B C = 0 := by
              rw [angle_eq_abs_oangle_toReal] at sin0
              simp only [abs_eq_zero, Real.Angle.toReal_eq_zero_iff] at sin0
              exact sin0
              exact Ne.symm (hindep.1.symm)
              exact Ne.symm (hindep.2.2)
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
         by_contra w;simp only [w, Real.sin_zero, ne_eq, not_true_eq_false] at hsin
      have h2 : ∠ A B C ≠ Real.pi := by
         by_contra w;simp only [w, Real.sin_pi, ne_eq, not_true_eq_false] at hsin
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

/-仿射无关字母交换性-/
@[simp]
theorem affine_independent_eq_A_C_B {A B C : ℝ²}: AffineIndependent ℝ ![A, B, C] ↔
  AffineIndependent ℝ ![A, C, B] := by
  simp only [Nat.succ_eq_add_one, Nat.reduceAdd, independent_iff_area_nonzero, ne_eq,
    S_tri_eq_A_C_B]

@[simp]
theorem affine_independent_eq_C_B_A {A B C : ℝ²}: AffineIndependent ℝ ![A, B, C] ↔
  AffineIndependent ℝ ![C, B, A] := by
  simp only [Nat.succ_eq_add_one, Nat.reduceAdd, independent_iff_area_nonzero, ne_eq,
    S_tri_eq_C_B_A]

@[simp]
theorem affine_independent_eq_C_A_B {A B C : ℝ²}: AffineIndependent ℝ ![A, B, C] ↔
  AffineIndependent ℝ ![C, A, B] := by
  simp only [Nat.succ_eq_add_one, Nat.reduceAdd, independent_iff_area_nonzero, ne_eq,
    S_tri_eq_C_A_B]

@[simp]
theorem affine_independent_eq_B_A_C {A B C : ℝ²}: AffineIndependent ℝ ![A, B, C] ↔
  AffineIndependent ℝ ![B, A, C] := by
  simp only [Nat.succ_eq_add_one, Nat.reduceAdd, independent_iff_area_nonzero, ne_eq,
    S_tri_eq_B_A_C]

@[simp]
theorem affine_independent_eq_B_C_A {A B C : ℝ²}: AffineIndependent ℝ ![A, B, C] ↔
  AffineIndependent ℝ ![B, C, A] := by
  simp only [Nat.succ_eq_add_one, Nat.reduceAdd, independent_iff_area_nonzero, ne_eq,
  S_tri_eq_A_C_B, S_tri_eq_B_A_C]

noncomputable def den :ℝ² → ℝ² → ℝ² → ℝ² → ℝ :=
fun A B C D => (B.2 - A.2) * (C.1 - D.1) - (A.1 - B.1) * (D.2 - C.2)

/-平行的代数判据-/
open Affine in theorem parallel_iff {A B C D : ℝ²}:line[ℝ, A, B] ∥ line[ℝ, C, D] ↔
den A B C D= 0 :=by
  constructor
  · sorry
  · intro h
    refine AffineSubspace.affineSpan_pair_parallel_iff_vectorSpan_eq.mpr ?_
    sorry

/-三角形两边不平行-/
open Affine Real EuclideanGeometry in theorem lines_not_parallel {A B C : ℝ²}
(hABC : AffineIndependent ℝ ![A, B, C]):¬(line[ℝ, A, B] ∥ line[ℝ, B, C]):=by
  by_contra w
  simp only[parallel_iff,den] at w
  simp only [Nat.succ_eq_add_one, Nat.reduceAdd, independent_iff_area_nonzero, S_triangle, one_div,
    ne_eq, mul_eq_zero, inv_eq_zero, OfNat.ofNat_ne_zero, abs_eq_zero, false_or] at hABC
  revert hABC
  simp only [imp_false, Decidable.not_not,← w]
  ring

/-相交-/
open Affine in noncomputable def lineIntersection {A B C D : ℝ²}
(h1 : A ≠ B)
(h2 : C ≠ D)
(h : ¬ line[ℝ, A, B] ∥ line[ℝ, C, D])
: ∃! P , P ∈ line[ℝ, A, B] ∧ P ∈ line[ℝ, C, D] := by {
  set den := den A B C D
  have h_den : den ≠ 0 := by {
    by_contra w
    revert h
    simp only [imp_false, not_not]
    refine parallel_iff.mpr w}
  set px := - ((B.1 * A.2 - A.1 * B.2) * (C.1 - D.1) - (D.1 * C.2 - C.1 * D.2) * (A.1 - B.1)) / den
  set py := - ((B.2 - A.2) * (D.1 * C.2 - C.1 * D.2) - (B.1 * A.2 - A.1 * B.2) * (D.2 - C.2)) / den
  use ⟨px, py⟩
  constructor
  · simp only
    rw [point_in_line _ _ _ h1,
    point_in_line _ _ _ h2]
    constructor
    · change px * (B.2 - A.2) + py * (A.1 - B.1) + (B.1 * A.2 - A.1 * B.2) = 0
      simp only [px, py]
      field_simp [h_den]
      simp only [den,Geo.den]
      ring
    · change px * (D.2 - C.2) + py * (C.1 - D.1) + (D.1 * C.2 - C.1 * D.2) = 0
      simp only [px, py]
      field_simp [h_den]
      simp only [den,Geo.den]
      ring
  · intro (qx,qy) hq
    obtain⟨hq1,hq2⟩:=hq
    apply (point_in_line A B (qx,qy) h1).mp at hq1
    apply (point_in_line C D (qx,qy) h2).mp at hq2
    simp only [neg_sub, Prod.mk.injEq, px, py] at hq1 hq2 ⊢
    field_simp [h_den, den, Geo.den]
    replace hq1 := Eq.symm (neg_eq_of_add_eq_zero_left hq1)
    replace hq2 := Eq.symm (neg_eq_of_add_eq_zero_left hq2)
    rw [mul_comm qx, mul_comm qy] at hq1 hq2
      -- 提取系数和常数项
    set a := B.2 - A.2
    set b := A.1 - B.1
    set e := -(B.1 * A.2 - A.1 * B.2)
    set c := D.2 - C.2
    set d := C.1 - D.1
    set f := -(D.1 * C.2 - C.1 * D.2)
    have h_den_eq : (B.2 - A.2) * (C.1 - D.1) - (A.1 - B.1) * (D.2 - C.2) = a * d - b * c := rfl

    -- 重写假设方程为标准形式
    have hq1' : a * qx + b * qy = e := by
      rw [← eq_sub_iff_add_eq] at hq1
      linear_combination hq1
    have hq2' : c * qx + d * qy = f := by
      rw [← eq_sub_iff_add_eq] at hq2
      linear_combination hq2

    -- 使用克拉默法则求解qx
    have qx_eq : den * qx = d * e - b * f := by
      have h1 := congrArg (d * .) hq1'  -- d * (a * qx + b * qy) = d * e
      have h2 := congrArg (b * .) hq2'  -- b * (c * qx + d * qy) = b * f
      simp only [mul_eq_mul_left_iff] at h1 h2
      simp only [den, Geo.den, h_den_eq]
      rcases h1 with h1|h1'
      · rcases h2 with h2|h2'
        · calc
            (a * d - b * c) * qx = d * (a * qx + b * qy) - b * (c * qx + d * qy) := by ring
            _ = d * e - b * f := by rw [h1, h2]
        · simp only [h2',zero_mul,add_zero,sub_zero] at h1 hq1' ⊢
          rw [mul_comm a d, mul_assoc]; exact congrArg (HMul.hMul d) h1
      · rcases h2 with h2|h2'
        · simp only [h1',zero_mul,add_zero,mul_zero,zero_sub] at hq2' h2 ⊢
          simp only [HasDistribNeg.neg_mul (b * c) qx,neg_inj, mul_assoc]
          exact congrArg (HMul.hMul b) hq2'
        · simp only [h1', h2',zero_mul,mul_zero,add_zero,zero_sub,zero_mul] at hq1' hq2' ⊢
          simp only [neg_zero, zero_mul]
    -- 使用克拉默法则求解qy
    have qy_eq : den * qy = a * f - c * e := by
      have h3 := congrArg (c * .) hq1'  -- c * (a * qx + b * qy) = c * e
      have h4 := congrArg (a * .) hq2'  -- a * (c * qx + d * qy) = a * f
      sorry
    constructor
    · apply_fun (· / den) at qx_eq
      rw [mul_comm,← mul_div, show (den/den=1) by exact (div_eq_one_iff_eq h_den).mpr h_den_eq,mul_one] at qx_eq
      rw [qx_eq]
      simp only [den, Geo.den, h_den_eq]
      ring
    · apply_fun (· / den) at qy_eq
      rw [mul_comm,← mul_div, show (den/den=1) by exact (div_eq_one_iff_eq h_den).mpr h_den_eq,mul_one] at qy_eq
      rw [qy_eq]
      simp only [den, Geo.den, h_den_eq]
      ring
    }

/-相交常用结论-/
theorem points_on_distinct_lines {A B C} (D E : ℝ²) (h : AffineIndependent ℝ ![A, B, C])
(h1 : D ∈ line[ℝ, A, B]) (h2 : E ∈ line[ℝ, B, C]) (h3 : E ≠ B):
  AffineIndependent ℝ ![D,E]:=by
  simp only [Nat.succ_eq_add_one, Nat.reduceAdd, two_points_affine_independent_iff_diff, ne_eq]
  by_contra w
  rw[w] at h1
  let h':=h
  apply points_distinct at h
  let R:=lineIntersection h.1 h.2.2 (lines_not_parallel h')
  obtain⟨P,hP1,hP2⟩:=R
  let P1:=hP2 E ⟨h1, h2⟩
  let P2:=hP2 B ⟨right_mem_affineSpan_pair ℝ A B,left_mem_affineSpan_pair ℝ B C⟩
  rw[← P1] at P2
  exact h3 (id (Eq.symm P2))

/-中点的性质1-/
theorem midpoint_eq (A B : ℝ²) : midpoint ℝ A B = (A + B) / 2 := by {
  refine Eq.symm (eq_midpoint_of_dist_eq_half ?_ ?_)
  · simp only [dist]
    haveI:A - (A + B) / 2 = (A - B) / 2 :=by
      refine Eq.symm (Prod.ext ?_ ?_)
      · simp only [Prod.fst_div, Prod.fst_sub, Prod.fst_ofNat, Prod.fst_add]
        ring
      · simp only [Prod.snd_div, Prod.snd_sub, Prod.snd_ofNat, Prod.snd_add]
        ring
    simp only [this]
    refine CancelDenoms.cancel_factors_eq_div ?_ (Ne.symm (NeZero.ne' 2))
    simp only [const_mul_norm (show 2 ≥ 0 by exact zero_le_two)]
    congr
    refine Prod.ext_iff.mpr ?_
    constructor
    · simp only [Prod.smul_fst, Prod.fst_div, Prod.fst_sub, Prod.fst_ofNat, smul_eq_mul]
      ring
    · simp only [Prod.smul_snd, Prod.snd_div, Prod.snd_sub, Prod.snd_ofNat, smul_eq_mul]
      ring
  · simp only [dist]
    haveI:(A + B) / 2 - B = (A - B) / 2 :=by
      refine Eq.symm (Prod.ext ?_ ?_)
      · simp only [Prod.fst_div, Prod.fst_sub, Prod.fst_ofNat, Prod.fst_add]
        ring
      · simp only [Prod.snd_div, Prod.snd_sub, Prod.snd_ofNat, Prod.snd_add]
        ring
    simp only [this]
    refine CancelDenoms.cancel_factors_eq_div ?_ (Ne.symm (NeZero.ne' 2))
    simp only [const_mul_norm (show 2 ≥ 0 by exact zero_le_two)]
    congr
    refine Prod.ext_iff.mpr ?_
    constructor
    · simp only [Prod.smul_fst, Prod.fst_div, Prod.fst_sub, Prod.fst_ofNat, smul_eq_mul]
      refine mul_div_cancel₀ (A.1 - B.1) (Ne.symm (NeZero.ne' 2))
    · simp only [Prod.smul_snd, Prod.snd_div, Prod.snd_sub, Prod.snd_ofNat, smul_eq_mul]
      ring
}

/-中点的性质2-/
theorem dist_midpoint_eq (A B : ℝ²) : dist A (midpoint ℝ A B) = dist (midpoint ℝ A B) B := by {
  simp[midpoint_eq,dist]
  have t1:A - (A + B) / 2 = (A - B) / 2 :=by
    refine Eq.symm (Prod.ext ?_ ?_)
    all_goals simp
    all_goals ring
  have t2:(A + B) / 2 - B = (A - B) / 2 :=by
    refine Eq.symm (Prod.ext ?_ ?_)
    all_goals simp
    all_goals ring
  rw[t1,t2]
}

/-Wbtw的对称性-/
@[simp]
theorem wbtw_swap_endpoints{A B C : ℝ²}:Wbtw ℝ B A C ↔ Wbtw ℝ C A B:=by
  exact wbtw_comm

-- 为inner定义全局简化符号
macro "⟪" x:term ", " y:term "⟫" : term =>
  `(@inner ℝ _ _ $x $y)

/-垂足向量表示-/
theorem orthogonalProjection_line_eq {A B C : ℝ²} (h : B ≠ C) :
    orthogonalProjection (line[ℝ, B, C]) A =
    let v := C - B
    let t := ⟪(A - B), v⟫ / ⟪v, v⟫
    B + t • v := by
  let v := C - B
  let t := ⟪(A - B), v⟫ / ⟪v, v⟫
  let P := B + t • v
  have P_mem : P ∈ affineSpan ℝ {B, C} := by
    have weight_sum : (1 - t) + t = 1 := by ring
    refine (mem_affineSpan_iff_exists).mpr ?_
    use B
    refine ⟨by simp only [Set.mem_insert_iff, Set.mem_singleton_iff, true_or],
    by
      use (t • (C - B))
      constructor
      · refine mem_vectorSpan_pair_rev.mpr (by use t;exact rfl)
      · simp only [P, v, vadd_eq_add, add_comm]⟩
  have P_ortho : (P -ᵥ A) ∈ (affineSpan ℝ {B, C}).direction.orthogonal := by
    set dir := (affineSpan ℝ {B, C}).direction with hdir
    have dir_eq : dir = Submodule.span ℝ {v} := by
      simp only [v, dir]
      sorry
    rw [dir_eq]
    rw [Submodule.mem_orthogonal']
    intro w hw
    simp only [vsub_eq_sub]
    rw [add_sub_right_comm]
    simp [t,v,]
    sorry
  sorry

/-垂足坐标表示-/
theorem orthogonalProjection_eq{A B C : ℝ²} (h : B ≠ C):
  orthogonalProjection line[ℝ,B,C] A =
    let num := (A.1 - B.1) * (C.1 - B.1) + (A.2 - B.2) * (C.2 - B.2)
    let den := (C.1 - B.1)^2 + (C.2 - B.2)^2
    (B.1 + (num / den) * (C.1 - B.1),
    B.2 + (num / den) * (C.2 - B.2)) := by
    simp only []
    let v := C - B
    set t := ⟪(A - B), v⟫ / ⟪v, v⟫ with ht
    have key : orthogonalProjection (affineSpan ℝ {B, C}) A = B + t • v := by
      refine orthogonalProjection_line_eq ?_
      rw [ne_eq, ← sub_eq_zero, Prod.ext_iff]
      simp only [Prod.fst_sub, Prod.fst_zero, Prod.snd_sub, Prod.snd_zero, not_and]
      intro h'
      by_contra w
      have : B = C := by refine Prod.ext ?_ ?_; linarith; linarith
      exact h this
    rw [key]
    have inner_AB_v :⟪(A-B), v⟫ = (A.1 - B.1) * (C.1 - B.1) + (A.2 - B.2) * (C.2 - B.2)
    :=rfl
    have inner_v_v :⟪v,v⟫ = (C.1 - B.1)^2 + (C.2 - B.2)^2 := by simp_rw [v,pow_two]; rfl
    simp only [inner_AB_v, inner_v_v] at ht
    have smul_x : (t • v).1 = t * (C.1 - B.1) := by rfl
    have smul_y : (t • v).2 = t * (C.2 - B.2) := by rfl
    have den_ne_zero : (C.1 - B.1)^2 + (C.2 - B.2)^2 ≠ 0 := by
      contrapose! h
      have hx : C.1 - B.1 = 0 := by sorry
      have hy : C.2 - B.2 = 0 := by sorry
      ext <;> dsimp <;> linarith
    rw [ht] at smul_x smul_y ⊢
    rw [← smul_x, ← smul_y]
    simp only [Prod.smul_fst, smul_eq_mul, Prod.smul_snd, v]
    congr
/-中线不小于高线-/
theorem midline_ge_altitude {A B C : ℝ²}:dist A (midpoint ℝ B C) ≥ dist A (orthogonalProjection line[ℝ,B,C] A):=by
  simp only [dist_orthogonalProjection_eq_infDist, coe_affineSpan, ge_iff_le]
  refine Metric.infDist_le_dist_of_mem (by
  rw[midpoint_eq];unfold spanPoints;refine Set.mem_setOf.mpr (by
  use B
  constructor
  · exact Set.mem_insert B {C}
  · use (C - B) / 2
    constructor
    · refine mem_vectorSpan_pair.mpr (by
      use (-1 / 2)
      refine Prod.ext (by simp only [vsub_eq_sub, Prod.smul_fst, Prod.fst_sub, smul_eq_mul,
        Prod.fst_div, Prod.fst_ofNat];ring) (by simp only [vsub_eq_sub, Prod.smul_snd, Prod.snd_sub,
          smul_eq_mul, Prod.snd_div, Prod.snd_ofNat];ring))
    · refine Prod.ext_iff.mpr (by refine ⟨by simp only [Prod.fst_div, Prod.fst_add,
      Prod.fst_ofNat, vadd_eq_add, Prod.fst_sub];ring,by
      simp only [Prod.snd_div, Prod.snd_add,Prod.snd_ofNat, vadd_eq_add, Prod.snd_sub];ring⟩)))

/-在▵ABC中，A到BC的中线长度 > BC中点到AC的垂线长度-/
theorem midline_gt_mid_altitude {A B C : ℝ²}(h : A≠B ∧ A≠C ∧ B≠C):dist A (midpoint ℝ B C) > dist (midpoint ℝ B C) (orthogonalProjection line[ℝ,A,C] (midpoint ℝ B C)):=by
  sorry

/-在▵ABC中，A到BC的中线长度的2倍 > B到AC的垂线长度-/
theorem midline_gt_mid_altitude_helper {A B C : ℝ²}(h : A≠B ∧ A≠C ∧ B≠C):2 * dist A (midpoint ℝ B C) > dist B (orthogonalProjection line[ℝ,A,C] B):=by
  have double_mid : 2 * dist (midpoint ℝ B C) (orthogonalProjection line[ℝ,A,C] (midpoint ℝ B C)) = dist B (orthogonalProjection line[ℝ,A,C] B) := by
    sorry
  have h1 := @midline_gt_mid_altitude A B C
  rw [← double_mid]
  simp only [AffineMap.map_midpoint, gt_iff_lt, Nat.ofNat_pos, mul_lt_mul_left]
  specialize h1 h
  sorry

/-垂足的角度性质-/
open Real in @[simp] theorem right_angle_at_altitude_foot {A B C : ℝ²}
(h : AffineIndependent ℝ ![A, B, C]):
∠ A (orthogonalProjection line[ℝ ,B ,C] A) B = π / 2:=by sorry

/-高的计算公式-/
open Real in theorem height_eq_sin {A B C : ℝ²}:
dist A (orthogonalProjection line[ℝ ,B ,C] A) = (dist A C) * sin (∠ A C B):=by
  sorry

/-三角形面积公式——1/2*底*高-/
theorem area_eq_half_base_times_height {A B C : ℝ²}:
2 * S▵ A B C = dist B C * dist A (orthogonalProjection line[ℝ ,B ,C] A):=by
  rw[height_eq_sin,S_tri_eq_A_C_B,triangle_area_eq_sin]
  ring

/-高的恒等式-/
theorem base_times_height_eq {A B C : ℝ²} :
dist B C * dist A (orthogonalProjection line[ℝ ,B ,C] A) = dist A C * dist B (orthogonalProjection line[ℝ ,A ,C] B):=by
simp only [← area_eq_half_base_times_height, S_tri_eq_B_A_C]

/-中垂线定义-/
noncomputable def PerpendicularBisector (A B : ℝ²) : AffineSubspace ℝ ℝ² :=
  { carrier := { p : ℝ² | (p - midpoint ℝ A B) • (B - A) = 0 },
    smul_vsub_vadd_mem := by
      intro c p₁ p₂ p₃ hp₁ hp₂ hp₃
      have h1 : (p₁ - midpoint ℝ A B) • (B - A) = 0 := hp₁
      have h2 : (p₂ - midpoint ℝ A B) • (B - A) = 0 := hp₂
      have h3 : (p₃ - midpoint ℝ A B) • (B - A) = 0 := hp₃
      have h4 : (c • (p₁ - p₂) + p₃ - midpoint ℝ A B) • (B - A) = 0 := by
        have h5 : (p₁ - p₂) • (B - A) = 0 := by
          calc
            (p₁ - p₂) • (B - A)
              = ((p₁ - midpoint ℝ A B) - (p₂ - midpoint ℝ A B)) • (B - A) := by simp only [smul_eq_mul, sub_sub_sub_cancel_right]
            _ = (p₁ - midpoint ℝ A B) • (B - A) - (p₂ - midpoint ℝ A B) • (B - A) := by rw [sub_smul]
            _ = (0 : ℝ²) := by rw [h1, h2]; norm_num
        calc
          (c • (p₁ - p₂) + p₃ - midpoint ℝ A B) • (B - A)
            = (c • (p₁ - p₂)) • (B - A) + (p₃ - midpoint ℝ A B) • (B - A) := by rw [← add_sub, add_smul]
          _ = c • ((p₁ - p₂) • (B - A)) + (p₃ - midpoint ℝ A B) • (B - A) := by simp only [smul_eq_mul, Algebra.smul_mul_assoc]
          _ = (0 : ℝ²) := by simp only [h5, h3, smul_zero, add_zero]
      show (c • (p₁ - p₂) + p₃) ∈ {p | (p - midpoint ℝ A B) • (B - A) = 0}
      exact h4
    }

end Geo


open Geo
open EuclideanGeometry
open Real
open Affine

theorem IMO_1998_1 {A B C D : ℝ²} (hABCD : AffineIndependent ℝ ![A, B, C, D])
  (h_convex : ∠ A B C < π ∧ ∠ B C D < π ∧ ∠ C D A < π ∧ ∠ D A B < π)
  (h_perp : (line[ℝ, A ,C]).direction = (line[ℝ, B ,D]).directionᗮ)
  (h_no_parallel : ¬ line[ℝ, A, B] ∥ line[ℝ, D, C])
  (h_intersection : P ∈ PerpendicularBisector A B ∧ P ∈ PerpendicularBisector C D)
  (h_P_int : ∠ A P B < π ∧ ∠ B P C < π ∧ ∠ C P D < π ∧ ∠ D P A < π):
  Cospherical {A, B, C, D} ↔ S▵ A B P = S▵ C D P :=by
constructor
· intro h
  unfold Cospherical at h
  obtain⟨O,R,hR⟩:=h
  have h1: P = O :=by
    have t1: O ∈ PerpendicularBisector A B ∧ O ∈ PerpendicularBisector C D :=by sorry
    sorry
  rw[S_tri_eq_A_C_B]
  nth_rw 2 [S_tri_eq_A_C_B]
  rw[h1,triangle_area_eq_sin,triangle_area_eq_sin]
  haveI:∠ A O B + ∠ C O D = π :=by
    have t1: ∡ A O B = (2:ℤ) • (∡ A C B) :=by
      sorry
    have t2: ∡ C O D = (2:ℤ) • (∡ C B D) :=by
      sorry
    have t3:¬ line[ℝ, A, C] ∥ line[ℝ, B ,D] :=by
      by_contra w
      haveI:(line[ℝ, A ,C]).direction = (line[ℝ, B ,D]).direction :=by
        exact AffineSubspace.Parallel.direction_eq w
      rw[this] at h_perp
      sorry
    have t4: ∃! P , P ∈ line[ℝ, A, B] ∧ P ∈ line[ℝ, C, D] :=by sorry
    obtain⟨P,hP,hP1⟩:=t4
    have t5: P = orthogonalProjection line[ℝ ,B ,D] A :=by sorry
    have t6: ∠ B P C = π / 2:=by
      rw[t5]
      sorry
    sorry
  sorry
· intro h
  sorry
