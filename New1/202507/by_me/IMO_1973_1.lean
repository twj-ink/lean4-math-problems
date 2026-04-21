import Mathlib

/-
Point $O$ lies on line $g;$ $\overrightarrow{OP_1}, \overrightarrow{OP_2},\cdots, \overrightarrow{OP_n}$ are unit vectors such that points $P_1, P_2, \cdots, P_n$ all lie in a plane containing $g$ and on one side of $g.$ Prove that if $n$ is odd, \[\left|\overrightarrow{OP_1}+\overrightarrow{OP_2}+\cdots+ \overrightarrow{OP_n}\right|\ge1.\]
Here $\left|\overrightarrow{OM}\right|$ denotes the length of vector $\overrightarrow{OM}.$
-/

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
theorem two_points_affine_independent_iff_diff (A B : ℝ²) :
  AffineIndependent ℝ ![A, B] ↔ A ≠ B := by
    refine⟨by intro h; exact injective_pair_iff_ne.mp h.injective,
    by intro h; exact affineIndependent_of_ne ℝ h⟩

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

/-A = B 与 AB仿射相关-/
@[simp]
theorem affine_independent_same_false (A B : ℝ²) (h : A = B):
  AffineIndependent ℝ ![A, B] → False := by
  intro h_ind
  exact (two_points_affine_independent_iff_diff A B).mp h_ind h

/-A = B 与 ABC仿射无关-/
@[simp]
theorem affine_independent_same_false' (A B C : ℝ²) (h : A = B):
  AffineIndependent ℝ ![A, B, C] → False := by
  intro h_ind
  replace h_ind :=points_distinct A B C h_ind
  exact h_ind.1 h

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
    · have a_pos : 0 < a := dist_pos.mpr h1
      have b_pos : 0 < b := dist_pos.mpr h2
      have denom_pos : 0 < denominator := by
        simp only [denominator]; apply pow_pos
        exact mul_pos (mul_pos (by norm_num) a_pos) b_pos
      exfalso; exact not_le_of_gt denom_pos h.2
  have ab2_nonneg : 0 ≤ 2 * a * b := by positivity
  calc
    1 / 2 * a * b * Real.sin γ = 1 / 2 * a * b * (√ numerator / √ denominator) := by
      rw [Real.sin_eq_sqrt_one_sub_cos_sq, split_to_frac, Real.sqrt_div numerator_nonneg] <;>
        simp only [angle_nonneg, γ]; exact angle_le_pi p₁ p₂ p₃
    _ = 1 / 4 * √ ((2 * a * b) ^ 2 - (a * a + b * b - c * c) ^ 2) := by
      field_simp [numerator, denominator, ab2_nonneg]; ring
    _ = ↑1 / ↑4 * √ (s * (s - a) * (s - b) * (s - c) * ↑4 ^ 2) := by simp only [s]; ring_nf
    _ = √ (s * (s - a) * (s - b) * (s - c)) := by
      rw [Real.sqrt_mul', Real.sqrt_sq, div_mul_eq_mul_div, one_mul, mul_div_cancel_right₀] <;> norm_num

/-三角形面积公式-/
theorem triangle_area_eq_sin (A B C : ℝ²) :
S▵ A B C = (1/2:ℝ) * dist A B * dist C B * Real.sin (∠ A B C) := by
  by_cases h_ind : AffineIndependent ℝ ![A, B, C]
  · have h_distinct := points_distinct A B C h_ind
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
        · have hab : A ≠ B :=(two_points_affine_independent_iff_diff A B).mp hcol.1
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
      have hindep: A ≠ B ∧ A ≠ C ∧ B ≠ C :=points_distinct A B C h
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

noncomputable def den :ℝ² → ℝ² → ℝ² → ℝ² → ℝ :=
fun A B C D => (B.2 - A.2) * (C.1 - D.1) - (A.1 - B.1) * (D.2 - C.2)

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

open Real EuclideanGeometry
open Geo
-- 定义半平面条件：所有向量与某方向点积非负
def same_half_plane (vs : List (EuclideanSpace ℝ (Fin 2))) : Prop :=
  ∃ (d : EuclideanSpace ℝ (Fin 2)), ∀ v ∈ vs, inner ℝ v d ≥ 0

-- 辅助引理：若向量和与某单位向量点积 ≥ 1，则其模 ≥ 1
lemma norm_ge_one_of_inner_ge_one {v : EuclideanSpace ℝ (Fin 2)} {c : EuclideanSpace ℝ (Fin 2)}
    (hc : ‖c‖ = 1) (h : inner ℝ v c ≥ 1) : ‖v‖ ≥ 1 := by
  calc
    ‖v‖ = ‖v‖ * ‖c‖ := by rw [hc, mul_one]
    _ ≥ inner ℝ v c := by exact real_inner_le_norm v c
    _ ≥ 1 := h

-- 主定理
theorem vector_sum_norm_ge_one (n : ℕ) (hn : Odd n)
  (vs : List (EuclideanSpace ℝ (Fin 2))) (h_length : vs.length = n)
  (h_unit : ∀ v ∈ vs, ‖v‖ = 1)
  (h_plane : same_half_plane vs) :
  ‖vs.sum‖ ≥ 1 := by
  -- 获取半平面方向 d
  obtain ⟨d, hd⟩ := h_plane
  -- 计算向量与 d 的夹角
  let signed_angle (v : EuclideanSpace ℝ (Fin 2)) : ℝ :=
    let x := inner ℝ v d
    let y := inner ℝ v ![-d 1, d 0]  -- 旋转90度的向量
    arctan y/x
  -- 按夹角排序
  let sorted_vs := vs.toArray.qsort (λ v w => signed_angle v ≤ signed_angle w) |>.toList
  have h_sorted_length : sorted_vs.length = n := by sorry
    -- simp [List.length_toArray, Array.toList, List.length_qsort]
  rcases hn with ⟨k, hk⟩  -- n = 2k + 1
  rw [hk] at h_sorted_length
  let m := k  -- 中间索引
  -- 获取中间向量 c
  have h_m : m < sorted_vs.length := by
    unfold m
    rw [h_sorted_length, ← hk]; omega
  let c := sorted_vs.get ⟨m, h_m⟩
  -- 配对外部向量
  let lower := sorted_vs.take m
  let upper := sorted_vs.drop (m + 1)
  have h_len_lower : lower.length = m := by
    simp [lower]
    rw [h_sorted_length]
    unfold m
    omega
  have h_len_upper : upper.length = m := by
    simp [upper]
    rw [h_sorted_length]
    unfold m
    omega
  -- 构造配对向量和列表
  let paired_sums : List (EuclideanSpace ℝ (Fin 2)) :=
    List.map (λ i =>
      have h_i : i < lower.length := by rw [h_len_lower];
      have h_j : (m - 1 - i) < upper.length := by
        rw [h_len_upper, Nat.sub_sub, Nat.sub_lt_iff (by linarith)]
        · apply Nat.sub_lt; linarith; exact i.2
        · exact Nat.le_refl m
      let v_i := lower.get ⟨i, h_i⟩
      let v_j := upper.get ⟨m - 1 - i, h_j⟩
      v_i + v_j
    ) (List.finRange m)
  -- 总向量和分解
  have h_sum : vs.sum = paired_sums.sum + c := by

    rw [List.sum_cons, List.sum_append, List.sum_map]
    simp [sorted_vs, lower, upper, List.get, m, k, h_sorted_length, hk]
  -- 计算总向量和与 c 的点积
  have h_inner : inner ℝ (vs.sum) c = inner ℝ paired_sums.sum c + inner ℝ c c := by
    rw [h_sum, inner_add_right]
  -- 证明每对向量和与 c 的点积非负
  have h_pairs_nonneg : ∀ p ∈ paired_sums, inner ℝ p c ≥ 0 := by
    intro p hp
    -- 从配对列表获取原始向量
    obtain ⟨i, hi⟩ := List.mem_map.mp hp
    -- 获取夹角范围
    have h_angle_i : signed_angle (lower.get ⟨i, ?_⟩) ≤ signed_angle c := by
      simp
      sorry
    have h_angle_j : signed_angle c ≤ signed_angle (upper.get ⟨m - 1 - i, ?_⟩) := by
      simp
      sorry
    -- 夹角差至多 π/2
    have h_angle_diff : |signed_angle (upper.get _) - signed_angle (lower.get _)| ≤ π := sorry
    have h_angle_c : |signed_angle p - signed_angle c| ≤ π/2 := sorry
    -- 点积 =  ||p|| ||c|| cosθ ≥ 0
    calc
      inner ℝ p c = ‖p‖ * ‖c‖ * Real.cos (signed_angle p - signed_angle c) := sorry
      _ ≥ 0 := by nlinarith [abs_cos_nonneg_iff.mpr (by linarith)]
  -- 配对向量和与 c 的点积非负
  have h_sum_nonneg : inner ℝ paired_sums.sum c ≥ 0 := by
    simp
    sorry
    -- rw [inner_sum]
    -- apply sum_nonneg
    -- intro p hp
    -- exact h_pairs_nonneg p hp
  -- c 与自身点积 = 1
  have h_self_inner : inner ℝ c c = 1 := by
    sorry
    -- rw [← norm_sq_eq_inner_self, (h_unit _ (List.get_mem _ _ _)), one_pow]
  -- 总点积 ≥ 1
  have h_total_inner : inner ℝ (vs.sum) c ≥ 1 := by linarith [h_inner, h_sum_nonneg, h_self_inner]
  -- 最终结果
  have : c ∈ vs := by
    have cin : c ∈ sorted_vs := by exact List.get_mem sorted_vs ⟨m, h_m⟩
    sorry
  apply norm_ge_one_of_inner_ge_one (h_unit _ (by exact this)) h_total_inner
-- -- 定义半平面条件：所有向量与某方向点积非负
-- def same_half_plane (vs : List (EuclideanSpace ℝ (Fin 2))) : Prop :=
--   ∃ (d : EuclideanSpace ℝ (Fin 2)), ∀ v ∈ vs, inner ℝ v d ≥ 0

-- -- 关键引理：点积非负
-- lemma dot_product_nonneg {a1 aj an : ℝ} (ha : 0 < a1 ∧ a1 ≤ aj ∧ aj ≤ an ∧ an < π) :
--   cos (aj - a1) + cos (aj - an) ≥ 0 := by
--   sorry  -- 基于三角恒等式和角度范围证明

-- -- 主定理
-- theorem vector_sum_norm_ge_one (n : ℕ) (hn : Odd n)
--   (g : AffineSubspace ℝ ℝ² := affineSpan ℝ {(0, 0), (1, 0)})
--   (O : ℝ²) (hO : O ∈ g)
--   (vs : List (EuclideanSpace ℝ (Fin 2))) (h_unit : ∀ v ∈ vs, ‖v‖ = 1)
--   (h_plane : same_half_plane vs) : ‖List.sum vs‖ ≥ 1 := by
--   obtain ⟨h, vh⟩ := h_plane
--   obtain ⟨k, hn⟩ := hn
--   rcases k with k | k'
--   . simp at hn
--     sorry
--   . rw [mul_add, add_assoc] at hn
--     norm_num at hn
--     -- 开始归纳，此时已有n=2*k'+3
--     sorry
