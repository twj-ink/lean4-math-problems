import Mathlib

/- Using leanprover/lean4:v4.21.0-rc3 -/

set_option maxHeartbeats 50000000
set_option maxRecDepth 8000000
open EuclideanGeometry

namespace Geo

open EuclideanGeometry

/-基础定义-/
notation "ℝ²" => ℝ × ℝ

instance: MetricSpace ℝ² := by exact Prod.metricSpaceMax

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
  norm_sq_eq_re_inner := by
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
  conj_inner_symm := by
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
  refine (mem_affineSpan_iff_exists ℝ).mpr ?_
  use A
  constructor
  · exact Set.mem_insert A {B}
  · use (((rC - rA) / (rB - rA)) • (B -ᵥ A))
    constructor
    · exact smul_vsub_rev_mem_vectorSpan_pair ((rC - rA) / (rB - rA)) A B
    · exact (eq_vadd_iff_vsub_eq C (((rC - rA) / (rB - rA)) • (B -ᵥ A)) A).mpr hC_expr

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

@[simp]
theorem S_tri_eq_C_A_B {A B C : ℝ²}:S▵ A B C = S▵ C A B :=by
  simp only [S_triangle, one_div, mul_eq_mul_left_iff, inv_eq_zero, OfNat.ofNat_ne_zero, or_false]
  refine abs_eq_abs.mpr (by left;ring)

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

@[simp]
theorem S_tri_eq_B_A_C {A B C : ℝ²}:S▵ A B C = S▵ B A C :=by
  simp only [S_triangle, one_div, mul_eq_mul_left_iff, inv_eq_zero, OfNat.ofNat_ne_zero, or_false]
  refine abs_eq_abs.mpr (by right;ring)

@[simp]
theorem affine_independent_eq_B_A_C {A B C : ℝ²}: AffineIndependent ℝ ![A, B, C] ↔
  AffineIndependent ℝ ![B, A, C] := by
  simp only [Nat.succ_eq_add_one, Nat.reduceAdd, independent_iff_area_nonzero, ne_eq,
    S_tri_eq_B_A_C]

/-中线不小于高线-/
theorem midline_ge_altitude {A B C : ℝ²}:dist A (midpoint ℝ B C) ≥ dist A (Pr line[ℝ,B,C] A):=by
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

/-在▵ABC中，A到BC的中线长度 ≥ BC中点到AC的垂线长度-/
theorem midline_gt_mid_altitude {A B C : ℝ²}:dist A (midpoint ℝ B C) ≥ dist (midpoint ℝ B C) (orthogonalProjection line[ℝ,A,C] (midpoint ℝ B C)):=by
  have h1 := dist_orthogonalProjection_eq_infDist line[ℝ,A,C]
  specialize h1 (midpoint ℝ B C)
  rw [h1]
  have : Metric.infDist (midpoint ℝ B C) (affineSpan ℝ {A, C}) ≤ dist (midpoint ℝ B C) A := by
    exact Metric.infDist_le_dist_of_mem (SetLike.mem_coe.mpr (left_mem_affineSpan_pair ℝ A C))
  simp only [ge_iff_le]
  rw [dist_comm]
  exact this

@[simp]
theorem affine_independent_eq_C_A_B {A B C : ℝ²}: AffineIndependent ℝ ![A, B, C] ↔
  AffineIndependent ℝ ![C, A, B] := by
  simp only [Nat.succ_eq_add_one, Nat.reduceAdd, independent_iff_area_nonzero, ne_eq,
    S_tri_eq_C_A_B]

/-垂足的角度性质-/
open Real in @[simp] theorem right_angle_at_altitude_foot {A B C : ℝ²}:
∠ A (orthogonalProjection line[ℝ ,B ,C] A) C = π / 2:=by
  have:dist C A * dist C A =
      dist C (orthogonalProjection line[ℝ ,B ,C] A) * dist C (orthogonalProjection line[ℝ ,B ,C] A) +
      dist A (orthogonalProjection line[ℝ ,B ,C] A) * dist A (orthogonalProjection line[ℝ ,B ,C] A):=by
      apply dist_sq_eq_dist_orthogonalProjection_sq_add_dist_orthogonalProjection_sq
      exact right_mem_affineSpan_pair ℝ B C
  apply (dist_sq_eq_dist_sq_add_dist_sq_iff_angle_eq_pi_div_two C (orthogonalProjection line[ℝ ,B ,C] A) A).mp at this
  rw [← this, angle_comm]

/-高的计算公式-/
open Real in theorem height_eq_sin {A B C : ℝ²}(h:AffineIndependent ℝ ![A, B ,C]):
dist A (orthogonalProjection line[ℝ ,B ,C] A) = (dist A C) * sin (∠ A C B):=by
  have hcol : Collinear ℝ {(B:ℝ²), C, ((orthogonalProjection line[ℝ ,B ,C] A):ℝ²)} := by
    have : ((orthogonalProjection line[ℝ ,B ,C] A):ℝ²) ∈ affineSpan ℝ {B, C} := by exact orthogonalProjection_mem A
    apply @collinear_line B C ((orthogonalProjection line[ℝ ,B ,C] A):ℝ²) this
  have sin_eq : sin (∠ A C B) = sin (∠ A C (orthogonalProjection line[ℝ ,B ,C] A)) := by
    by_cases R:(orthogonalProjection line[ℝ ,B ,C] A) = C ∨ (orthogonalProjection line[ℝ ,B ,C] A) = B
    · rcases R with p | p
      simp only [← p, left_angle_at_altitude_foot, sin_pi_div_two, angle_self_right]
      rw[p]
    · by_cases H:Sbtw ℝ (orthogonalProjection line[ℝ ,B ,C] A:ℝ²) B C
      · suffices ∠ A C B = ∠ A C (orthogonalProjection line[ℝ ,B ,C] A) by rw[this]
        apply angle_eq_angle_of_angle_eq_pi
        exact Sbtw.angle₃₂₁_eq_pi H
      · have:Sbtw ℝ B (orthogonalProjection line[ℝ ,B ,C] A:ℝ²) C ∨ Sbtw ℝ B C (orthogonalProjection line[ℝ ,B ,C] A:ℝ²) ∨ B = (orthogonalProjection line[ℝ ,B ,C] A:ℝ²) ∨ C = (orthogonalProjection line[ℝ ,B ,C] A:ℝ²) :=by
          --Collinear.wbtw_or_wbtw_or_wbtw
          unfold Sbtw at H
          have h' := Collinear.wbtw_or_wbtw_or_wbtw hcol
          apply points_distinct at h
          rcases h' with p | p | p
          unfold Sbtw
          tauto
          apply wbtw_comm.mp at p
          unfold Sbtw
          tauto
          unfold Sbtw
          tauto
        rcases this with p | p | p | p
        · suffices ∠ A C B = ∠ A C (orthogonalProjection line[ℝ ,B ,C] A) by rw[this]
          symm
          apply angle_eq_angle_of_angle_eq_pi
          refine Sbtw.angle₁₂₃_eq_pi ?_
          apply sbtw_comm.mpr at p
          exact p
        · suffices ∠ A C B = π - ∠ A C (orthogonalProjection line[ℝ ,B ,C] A) by rw[this];simp only [sin_pi_sub]
          suffices ∠ A C B + ∠ A C (orthogonalProjection line[ℝ ,B ,C] A) = π by rw[← this];simp only [add_sub_cancel_right]
          apply angle_add_angle_eq_pi_of_angle_eq_pi
          refine Sbtw.angle₁₂₃_eq_pi p
        . rw[← p]
        . simp only [p, left_angle_at_altitude_foot, sin_pi_div_two, angle_self_right]
  rw [sin_eq]
  have : sin (∠ ((EuclideanGeometry.orthogonalProjection line[ℝ ,B ,C] A):ℝ²) (C:ℝ²) A) = dist A ↑((EuclideanGeometry.orthogonalProjection (affineSpan ℝ {B, C})) A) / dist A C := by
    apply sin_angle_of_angle_eq_pi_div_two
    have : ∠ A (↑((EuclideanGeometry.orthogonalProjection (affineSpan ℝ {B, C})) A)) C = π / 2 := by
      exact right_angle_at_altitude_foot
    exact this
    left
    by_contra w
    have hcol' : Collinear ℝ {(B:ℝ²), C, A} := by
      rw [← w] at hcol
      exact hcol
    apply collinear_iff_not_affineIndependent_set.mp hcol'
    exact affine_independent_eq_C_A_B.mpr h
  rw [angle_comm,this, mul_div, mul_comm, ← mul_div, show dist A C / dist A C = 1 by
    have : dist A C ≠ 0 := by refine dist_ne_zero.mpr (points_distinct h).2.1
    exact (div_eq_one_iff_eq this).mpr rfl, mul_one]

/-在▵ABC中，A到BC的中线长度的2倍 ≥ B到AC的垂线长度-/
theorem midline_gt_mid_altitude_helper {A B C : ℝ²}(h:AffineIndependent ℝ ![A, B, C]):2 * dist (midpoint ℝ B C) A ≥ dist B (orthogonalProjection line[ℝ,A,C] B):=by
  have ang_eq: ∠ A C (midpoint ℝ B C) = ∠ A C B := by
    apply angle_eq_angle_of_angle_eq_pi
    apply Sbtw.angle₃₂₁_eq_pi
    apply sbtw_midpoint_of_ne
    exact (points_distinct h).2.2
  have double_mid : 2 * dist (midpoint ℝ B C) (orthogonalProjection line[ℝ,A,C] (midpoint ℝ B C)) = dist B (orthogonalProjection line[ℝ,A,C] B) := by
    rw[height_eq_sin,height_eq_sin,← mul_assoc]
    have:2 * dist (midpoint ℝ B C) C = dist B C :=by
      simp only [dist, midpoint_eq, ge_iff_le, Nat.ofNat_nonneg, const_mul_norm]
      congr
      refine Prod.ext (by field_simp;ring) (by field_simp;ring)
    rw[this]
    simp only [mul_eq_mul_left_iff, dist_eq_zero]
    left
    rw[show ∠ (midpoint ℝ B C) C A = ∠ B C A by simp_rw [angle_comm]; exact ang_eq]
    simp only[affine_independent_eq_B_A_C.mpr h]
    have h' := independent_iff_area_nonzero.mp h
    apply independent_iff_area_nonzero.mpr
    have : S▵ B C A = 2 * S▵ (midpoint ℝ B C) C A := by
      rw [triangle_area_eq_sin, triangle_area_eq_sin]
      field_simp
      ring_nf
      rw [angle_comm] at ang_eq
      rw [ang_eq, angle_comm]
    rw [Eq.symm S_tri_eq_C_A_B] at h'
    rw [this] at h'
    rw [S_tri_eq_A_C_B]
    exact right_ne_zero_of_mul h'
  have h1 := @midline_gt_mid_altitude A B C
  rw [← double_mid]
  simp only [coe_affineSpan, ge_iff_le, Nat.ofNat_pos, mul_le_mul_left,h1]


end Geo

open Geo
open Real
open EuclideanGeometry
theorem IMO_1960_4 (h_a h_b m_a :ℝ) (ha: h_a > 0) (hb: h_b > 0) (ma: m_a > 0)
  (valid : m_a ≥ h_a) (valid2 : 2 * m_a > h_b):
  ∃ A B C : ℝ², AffineIndependent ℝ ![A, B, C] ∧ dist A (orthogonalProjection line[ℝ,B,C] A) = h_a ∧
  dist B (orthogonalProjection line[ℝ,A,C] B) = h_b ∧ dist A (midpoint ℝ B C) = m_a :=
by
  let x := √(m_a ^ 2 - h_a ^ 2)
  let y := h_a
  have hx : m_a ^ 2 - h_a ^ 2 ≥ 0 := by
    simp only [ge_iff_le, sub_nonneg, y, x]
    refine sq_le_sq' (by linarith) valid
  haveI : ∃ a≠0, h_b ^ 2 * ((x - a) ^ 2 + y ^ 2)  = 4 * a ^ 2 * y ^ 2 := by
    by_cases wx : x≠0
    · -- x ≠ 0 → m_a ≠ h_a
      have heq : ∃ a, (h_b^2 - 4 * y^2) * (a*a) + -(2 * x * h_b^2) * a + ((x^2+y^2)*h_b^2) = 0 :=by
        by_cases w : (h_b ^ 2 - 4 * y ^ 2) ≠ 0
        · -- 二次项系数 w ≠ 0, 求 Δ
          refine exists_quadratic_eq_zero ?_ ?_
          exact w
          simp [discrim]
          rw [show (((2 * x * h_b ^ 2) ^ 2 - 4 * (h_b ^ 2 - 4 * y ^ 2) * ((x ^ 2 + y ^ 2) * h_b ^ 2))=(x ^ 2 * h_b ^ 2 * y ^ 2 * 16 + (h_b ^ 2 * y ^ 4 * 16 - h_b ^ 4 * y ^ 2 * 4))) by ring]
          have : x ^ 2 * h_b ^ 2 * y ^ 2 * 16 + (h_b ^ 2 * y ^ 4 * 16 - h_b ^ 4 * y ^ 2 * 4) ≥0:=by
            calc
              x ^ 2 * h_b ^ 2 * y ^ 2 * 16 + (h_b ^ 2 * y ^ 4 * 16 - h_b ^ 4 * y ^ 2 * 4)
                = (h_b^2 * y^2 * 4) * (4 * (x^2 + y^2) - h_b^2) := by ring
              _ = (h_b^2 * y^2 * 4) * (4 * (m_a^2) - h_b^2) := by
                simp only [x,y]
                simp only [mul_eq_mul_left_iff, sub_left_inj, OfNat.ofNat_ne_zero, or_false,
                  mul_eq_zero, ne_eq, not_false_eq_true, pow_eq_zero_iff, y, x]
                have key : (Real.sqrt (m_a ^ 2 - h_a ^ 2)) ^ 2 = m_a ^ 2 - h_a ^ 2 := by
                  exact Real.sq_sqrt hx
                rw [key]
                ring_nf
                exact Or.symm (Or.inr trivial)
            have hl : h_b^2 * y^2 * 4 ≥ 0 := by positivity
            have hr : 4 * m_a^2 - h_b^2 ≥ 0 := by
              simp only [ge_iff_le, sub_nonneg, y, x]
              rw [show (4*m_a^2=(2*m_a)^2) by ring]
              apply (sq_le_sq₀ (le_of_lt hb) (by simp;exact le_of_lt ma)).mpr
              exact le_of_lt valid2
            positivity
          use √(x ^ 2 * h_b ^ 2 * y ^ 2 * 16 + (h_b ^ 2 * y ^ 4 * 16 - h_b ^ 4 * y ^ 2 * 4))
          field_simp
        · -- 二次项系数 w = 0, 一次方程
          push_neg at w
          simp [w]
          use (((x ^ 2 + y ^ 2) * h_b ^ 2) / (2 * x * h_b ^ 2))
          rw [mul_div,mul_comm,← mul_div]
          have : (2*x*h_b^2)/(2*x*h_b^2)=1 := by
            have : 2*x*h_b^2≠0:=by
              have h1 : x≠0:= wx
              have h2 : h_b≠0:=by exact Ne.symm (ne_of_lt hb)
              simp only [ne_eq, mul_eq_zero, OfNat.ofNat_ne_zero, false_or, not_false_eq_true,
                pow_eq_zero_iff, not_or]
              exact Decidable.not_imp_iff_and_not.mp fun a ↦ h2 (a h1)
            exact (div_eq_one_iff_eq this).mpr rfl
          simp only [this,mul_one,neg_add_cancel, y, x]
      obtain⟨p,hp⟩:=heq
      have hp_pos : p ≠ 0 := by
        by_contra w
        simp only [w, mul_zero, add_zero, zero_add, mul_eq_zero, ne_eq, OfNat.ofNat_ne_zero,
          not_false_eq_true, pow_eq_zero_iff] at hp
        rcases hp with hp1|hp2
        · have hx2 : x^2≥0:=by
            unfold x
            rw [Real.sq_sqrt hx]
            exact hx
          have hy2 : y^2>0:=by
            simp only [gt_iff_lt, y, x]
            exact sq_pos_of_pos ha
          have hxy : x^2+y^2>0:=by exact add_pos_of_nonneg_of_pos hx2 hy2
          linarith [hp1, hxy]
        · linarith [hp2, hb]
      use p
      constructor
      · exact hp_pos
      ·
        have h1 : (x - p) ^ 2 + y ^ 2 = x ^ 2 - 2 * x * p + p ^ 2 + y ^ 2 := by ring
        have h2 : (h_b ^ 2 - 4 * y ^ 2) * p ^ 2 - 2 * x * h_b ^ 2 * p + (x ^ 2 + y ^ 2) * h_b ^ 2 = 0 := by
          rw [← hp]
          ring
        have h3 : (x - p) ^ 2 + y ^ 2 = 4 * p ^ 2 * y ^ 2 / h_b ^ 2 := by
          rw [h1]
          have t1 : (x ^ 2 + y ^ 2) * h_b ^ 2 = 2 * x * h_b ^ 2 * p - (h_b ^ 2 - 4 * y ^ 2) * p ^ 2 := by
            linarith [h2]
          have t2 : x ^ 2 + y ^ 2 = 2 * x * p - (h_b ^ 2 - 4 * y ^ 2) * p ^ 2 / h_b ^ 2 := by
            have hb_pos : h_b ^ 2 > 0 := by
              apply sq_pos_of_pos hb
            have hb_ne_zero : h_b ^ 2 ≠ 0 := ne_of_gt hb_pos
            have : x ^ 2 + y ^ 2 = (2 * x * h_b ^ 2 * p - (h_b ^ 2 - 4 * y ^ 2) * p ^ 2) / h_b ^ 2 := by
              rw [← t1]
              field_simp [hb_ne_zero]
            have : x ^ 2 + y ^ 2 = (2 * x * h_b ^ 2 * p - (h_b ^ 2 - 4 * y ^ 2) * p ^ 2) / h_b ^ 2 := by
              rw [← t1]
              field_simp [hb_ne_zero]
            rw [this]
            field_simp [hb_ne_zero]
            ring
          calc x ^ 2 - 2 * x * p + p ^ 2 + y ^ 2
            = (x ^ 2 + y ^ 2) - 2 * x * p + p ^ 2 := by ring
            _ = (2 * x * p - (h_b ^ 2 - 4 * y ^ 2) * p ^ 2 / h_b ^ 2) - 2 * x * p + p ^ 2 := by rw [t2]
            _ = -(h_b ^ 2 - 4 * y ^ 2) * p ^ 2 / h_b ^ 2 + p ^ 2 := by ring
            _ = p ^ 2 * (1 - (h_b ^ 2 - 4 * y ^ 2) / h_b ^ 2) := by ring
            _ = p ^ 2 * (h_b ^ 2 - (h_b ^ 2 - 4 * y ^ 2)) / h_b ^ 2 := by
              have hb_pos : h_b ^ 2 > 0 := sq_pos_of_pos hb
              field_simp [ne_of_gt hb_pos]
            _ = p ^ 2 * (4 * y ^ 2) / h_b ^ 2 := by ring
            _ = 4 * p ^ 2 * y ^ 2 / h_b ^ 2 := by ring
        have h4 : Real.sqrt ((x - p) ^ 2 + y ^ 2) = Real.sqrt (4 * p ^ 2 * y ^ 2 / h_b ^ 2) := by
          rw [h3]
        have h5 : Real.sqrt (4 * p ^ 2 * y ^ 2 / h_b ^ 2) = 2 * |p| * |y| / |h_b| := by
          have hb_ne_zero : h_b ≠ 0 := ne_of_gt hb
          have hb_sq_pos : h_b ^ 2 > 0 := sq_pos_of_pos hb
          have hb_sq_ne_zero : h_b ^ 2 ≠ 0 := ne_of_gt hb_sq_pos
          have step1 : Real.sqrt (4 * p ^ 2 * y ^ 2 / h_b ^ 2) = Real.sqrt (4 * p ^ 2 * y ^ 2) / Real.sqrt (h_b ^ 2) := by
            field_simp [hb_sq_ne_zero]
          have step2 : Real.sqrt (h_b ^ 2) = |h_b| := by
            exact sqrt_sq_eq_abs h_b
          have step3 : Real.sqrt (4 * p ^ 2 * y ^ 2) = 2 * |p| * |y| := by
            have h_4_pos : (4 : ℝ) ≥ 0 := by norm_num
            have h_p_sq_pos : p ^ 2 ≥ 0 := sq_nonneg p
            have h_y_sq_pos : y ^ 2 ≥ 0 := sq_nonneg y
            rw [← sq_eq_sq₀ (by positivity) (by positivity),sq_sqrt (by positivity),mul_pow,mul_pow,sq_abs,sq_abs]
            norm_num
          have step4 : |h_b| = h_b := by
            exact abs_of_pos hb
          calc Real.sqrt (4 * p ^ 2 * y ^ 2 / h_b ^ 2)
            = Real.sqrt (4 * p ^ 2 * y ^ 2) / Real.sqrt (h_b ^ 2) := step1
            _ = Real.sqrt (4 * p ^ 2 * y ^ 2) / |h_b| := by rw [step2]
            _ = 2 * |p| * |y| / |h_b| := by rw [step3]
        field_simp at h3
        rw [mul_comm] at h3
        exact h3
    · -- x = 0 → m_a = h_a
      push_neg at wx; simp [wx]
      have mh : m_a=h_a:=by
        unfold x at wx
        rw [← sq_eq_sq₀ (by positivity) (by trivial), sq_sqrt (by positivity), zero_pow] at wx
        rw [← sq_eq_sq₀ (by positivity) (by positivity)]
        linarith; trivial
      use (h_b*y)/√(4*y^2-h_b^2)
      have pos : 2*y-h_b>0:=by unfold y; rw [← mh]; linarith
      have pos' : 2*y-h_b≠0:=by exact Ne.symm (ne_of_lt pos)
      have pos1:(4*y^2-h_b^2)>0:=by
        have:h_b<2*y:=by exact lt_of_lt_of_eq (valid2) (congrArg (HMul.hMul 2) mh)
        rw [← sq_lt_sq₀ (by positivity) (by positivity), mul_pow, pow_two] at this
        linarith
      have pos1':√(4*y^2-h_b^2)>0:=by exact sqrt_pos_of_pos pos1
      have pos1'':√(4*y^2-h_b^2)≠0:=by exact sqrt_ne_zero'.mpr pos1
      constructor
      · push_neg
        positivity
      · field_simp
        rw [← sq_eq_sq₀ (by positivity) (by positivity)]
        rw [mul_pow]
        ring

  obtain ⟨a, ha'⟩ := this
  use (x, y), (-a, (0:ℝ)), (a, (0:ℝ))
  have aff_ind : AffineIndependent ℝ ![(x, y), (-a, (0:ℝ)), (a, (0:ℝ))] := by
    refine independent_iff_area_nonzero.mpr ?_
    simp only [S_triangle,sub_zero,zero_sub,mul_zero,zero_add]
    rw [show (1 / 2 * |-a * -y + a * y| = |a * y * 2| * (1 / 2)) by ring_nf]
    field_simp
    push_neg
    have hpos_a : a ≠ 0 := ha'.1
    have hpos_y : y ≠ 0 := by simp [y];push_neg;exact Ne.symm (ne_of_lt ha)
    field_simp [hpos_a, hpos_y]
  split_ands
  · exact aff_ind
  · -- 证明BC边上的高
    have proj : orthogonalProjection line[ℝ,(-a,(0:ℝ)),(a,0)] (x, y) = (x, (0:ℝ)) := by
      have heq := @Pr_eq (x,y) (-a,(0:ℝ)) (a,(0:ℝ))
        (by simp only [ne_eq, Prod.mk.injEq,and_true, y, x]
            push_neg;by_contra w;exact ha'.1 (eq_zero_of_neg_eq w))
      simp only [sub_neg_eq_add, sub_zero, sub_self, mul_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow] at heq
      rw [heq]
      simp only [Prod.mk.injEq, and_true]
      have h1 : a + a = 2 * a := by ring
      rw [h1]
      have denom_ne : (2 * a) ^ 2 ≠ 0 := by
        apply pow_ne_zero
        exact mul_ne_zero two_ne_zero ha'.left
      field_simp [denom_ne]
      ring
    rw [proj, dist_def]
    simp [inner, sub_zero, Real.sq_sqrt (sq_nonneg y)]
    rw [norm_def,show (√((0, y).1 ^ 2 + (0, y).2 ^ 2)=√(y^2)) by ring_nf,sqrt_sq (le_of_lt ha)]
  · -- 证明AC边上的高
    have proj : orthogonalProjection line[ℝ,(x,y),(a,(0:ℝ))] (-a,(0:ℝ)) = ((x+(((a - x)*(y^2 - (a - x) * (a + x))) / ((a - x) ^ 2 + y ^ 2)):ℝ),((2 * a * y * (a - x)) / (y^2 + (a - x)^2):ℝ)) := by
      have step1 :  orthogonalProjection line[ℝ,(x,y),(a,(0:ℝ))] (-a,(0:ℝ)) = (x + ((-a - x) * (a - x) + y * y) / ((a - x) ^ 2 + y ^ 2) * (a - x),
    y + -(((-a - x) * (a - x) + y * y) / ((a - x) ^ 2 + y ^ 2) * y)) := by
        have heq := @Pr_eq (-a,(0:ℝ)) (x,y) (a,(0:ℝ))
          ((@points_distinct (x, y) (-a, (0:ℝ)) (a, (0:ℝ)) aff_ind).2.1)
        simp only [zero_sub, ← pow_two, even_two, Even.neg_pow, sub_sq_comm a x, mul_neg] at heq
        rw [heq]
        simp only [← pow_two, sub_sq_comm a x, y, x] at heq ⊢
      have step2 :  (x + ((-a - x) * (a - x) + y * y) / ((a - x) ^ 2 + y ^ 2) * (a - x),y + -(((-a - x) * (a - x) + y * y) / ((a - x) ^ 2 + y ^ 2) * y))=
      ((x+(((a - x)*(y^2 - (a - x) * (a + x))) / ((a - x) ^ 2 + y ^ 2)):ℝ),((2 * a * y * (a - x)) / (y^2 + (a - x)^2):ℝ)):=by
        simp only [Prod.mk.injEq, add_right_inj]
        field_simp
        ring
        exact ⟨trivial, trivial⟩
      rw [step1,step2]
    have h_b_eq2 : (((x - a) ^ 2 + y ^ 2)) = (4*a^2*y^2)/h_b^2:=by
      field_simp [ha'.2]
      rw [mul_comm]
      exact ha'.2
    have h_b_eq3 : h_b^2= (4*a^2*y^2)/(((x - a) ^ 2 + y ^ 2)) :=by
      field_simp [ha'.2]
    rw [proj, dist_def]
    simp [inner, sub_zero, Real.sq_sqrt (sq_nonneg y)]
    simp_rw [norm_def,sub_sq_comm a x, add_comm (y ^ 2) ((x - a) ^ 2)]
    have l : 0≤√((-a - (x + (a - x) * (y ^ 2 - (a - x) * (a + x)) / ((x - a) ^ 2 + y ^ 2))) ^ 2 +
      (-(2 * a * y * (a - x) / ((x - a) ^ 2 + y ^ 2))) ^ 2):=by positivity
    have : 0≤h_b:=by exact le_of_lt hb
    have eq : (√((-a - (x + (a - x) * (y ^ 2 - (a - x) * (a + x)) / ((x - a) ^ 2 + y ^ 2))) ^ 2 +
      (-(2 * a * y * (a - x) / ((x - a) ^ 2 + y ^ 2))) ^ 2))^2 = h_b^2 := by
      have h1 : x ^ 2 = m_a ^ 2 - h_a ^ 2 := by
        unfold x
        have h2 : (√(m_a ^ 2 - h_a ^ 2) : ℝ) ^ 2 = m_a ^ 2 - h_a ^ 2 := by
          rw [Real.sq_sqrt]
          linarith
        linarith

      have h2 : y ^ 2 = h_a ^ 2 := by
        unfold y
        rfl

      have h3 : x ^ 2 + y ^ 2 = m_a ^ 2 := by
        nlinarith [h1, h2]

      have hx2 : (x - a) ^ 2 + y ^ 2 ≠ 0 := by
        by_contra h
        have h6 : (x - a) ^ 2 + y ^ 2 = 0 := by
          linarith
        have h7 : (x - a) ^ 2 ≥ 0 := by apply sq_nonneg
        have h8 : y ^ 2 ≥ 0 := by apply sq_nonneg
        have h9 : (x - a) ^ 2 = 0 := by
          linarith [h6, h7, h8]
        have h10 : y ^ 2 = 0 := by
          linarith [h6, h7, h8]
        have h11 : x - a = 0 := by
          rwa [sq_eq_zero_iff] at h9
        have h12 : y = 0 := by
          rwa [sq_eq_zero_iff] at h10
        have h13 : h_a = 0 := by
          unfold y at h12
          nlinarith [h12]
        linarith

      field_simp [hx2]
      nlinarith [sq_nonneg (x ^ 2 + y ^ 2 - a ^ 2), sq_nonneg (x - a), sq_nonneg (y), sq_nonneg (x - a + y), sq_nonneg (x - a - y), sq_nonneg (x ^ 2 + y ^ 2 - m_a ^ 2), sq_nonneg (x - a), sq_nonneg (y), sq_nonneg (x * y), sq_nonneg (a * y - x * y), sq_nonneg (x ^ 2 + y ^ 2 - a ^ 2)]
    rw [sq_eq_sq₀] at eq
    exact eq
    exact l
    exact this

  · -- 证明中线长
    simp [midpoint_eq, dist, norm_def, x, y]
    rw [sq_sqrt hx,sub_add_cancel, sqrt_sq (le_of_lt ma)]
