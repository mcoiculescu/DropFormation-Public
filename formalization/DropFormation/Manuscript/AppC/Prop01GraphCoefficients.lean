import DropFormation.Manuscript.AppC.Prop01GraphWeakStress

/-!
# The pointwise stress perturbation

The three terms in the bound are the change of volume density, the
change of physical gradient, and the change of the test gradient.
-/

namespace DropFormation.Manuscript.AppC.Prop01GraphCoefficients

open ContinuousLinearMap
open Prop01GraphChange Prop01GraphWeakStress

noncomputable section

abbrev Tensor := Cartesian →L[ℝ] Cartesian

private theorem stress_one (p : ℝ) (A : Tensor) :
    stress 1 p A = (-p) • ContinuousLinearMap.id ℝ Cartesian + A + A.adjoint := by
  simp only [stress, strain, mul_one, smul_smul, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_smul, add_assoc]

private theorem norm_stress (p : ℝ) (A : Tensor) : ‖stress 1 p A‖ ≤ 2 * ‖A‖ + |p| := by
  let I := ContinuousLinearMap.id ℝ Cartesian
  have hI : ‖(-p) • I‖ ≤ |p| := by
    rw [norm_smul, norm_neg, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le (abs_nonneg _)).trans_eq (mul_one _)
  rw [stress_one]
  calc
    _ ≤ (‖(-p) • I‖ + ‖A‖) + ‖A.adjoint‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ _ := by
      rw [ContinuousLinearMap.adjoint.norm_map]
      linarith only [hI]

private theorem norm_stress_sub (p : ℝ) (A B : Tensor) :
    ‖stress 1 p A - stress 1 p B‖ ≤ 2 * ‖A - B‖ := by
  have h : stress 1 p A - stress 1 p B = (A - B) + (A - B).adjoint := by
    simp only [stress_one, map_sub]
    abel
  rw [h]
  exact (norm_add_le _ _).trans_eq (by rw [ContinuousLinearMap.adjoint.norm_map, two_mul])

/-- Isolate the pointwise difference between the fixed-cylinder and pulled stresses. -/
theorem norm_stress_perturbation (g p : ℝ) (A J : Tensor) :
    ‖g • (stress 1 p (A.comp J)).comp J.adjoint - stress 1 p A‖ ≤
      |g - 1| * ((2 * (‖A‖ * ‖J‖) + |p|) * ‖J‖) +
        (2 * (‖A‖ * ‖J - ContinuousLinearMap.id ℝ Cartesian‖)) * ‖J‖ +
          (2 * ‖A‖ + |p|) * ‖J - ContinuousLinearMap.id ℝ Cartesian‖ := by
  let I := ContinuousLinearMap.id ℝ Cartesian
  let S := stress 1 p (A.comp J)
  let S₀ := stress 1 p A
  let T := S.comp J.adjoint
  let X := (g - 1) • T
  let Y := (S - S₀).comp J.adjoint
  let Z := S₀.comp (J.adjoint - I)
  have hSplit : g • T - S₀ = X + Y + Z := by
    apply ContinuousLinearMap.ext
    intro v
    simp only [X, Y, Z, T, I, sub_apply, add_apply, comp_apply, id_apply, smul_apply,
      map_sub, sub_smul, one_smul]
    abel
  have hDiffAdjoint : ‖J.adjoint - I‖ = ‖J - I‖ := by
    rw [← ContinuousLinearMap.adjoint.norm_map (J - I), map_sub, ContinuousLinearMap.adjoint_id]
  have hDiffGrad : ‖A.comp J - A‖ ≤ ‖A‖ * ‖J - I‖ := by
    rw [show A.comp J - A = A.comp (J - I) by rw [comp_sub, comp_id]]
    exact opNorm_comp_le _ _
  have hT : ‖T‖ ≤ (2 * (‖A‖ * ‖J‖) + |p|) * ‖J‖ := by
    have hS : ‖S‖ ≤ 2 * (‖A‖ * ‖J‖) + |p| :=
      (norm_stress p (A.comp J)).trans (add_le_add (mul_le_mul_of_nonneg_left (opNorm_comp_le _ _) (by norm_num)) le_rfl)
    refine (opNorm_comp_le S J.adjoint).trans ?_
    rw [ContinuousLinearMap.adjoint.norm_map]
    exact mul_le_mul_of_nonneg_right hS (norm_nonneg _)
  have hX : ‖X‖ ≤ |g - 1| * ((2 * (‖A‖ * ‖J‖) + |p|) * ‖J‖) := by
    change ‖(g - 1) • T‖ ≤ _
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left hT (abs_nonneg _)
  have hY : ‖Y‖ ≤ (2 * (‖A‖ * ‖J - I‖)) * ‖J‖ := by
    have hS : ‖S - S₀‖ ≤ 2 * (‖A‖ * ‖J - I‖) :=
      (norm_stress_sub p (A.comp J) A).trans (mul_le_mul_of_nonneg_left hDiffGrad (by norm_num))
    refine (opNorm_comp_le (S - S₀) J.adjoint).trans ?_
    rw [ContinuousLinearMap.adjoint.norm_map]
    exact mul_le_mul_of_nonneg_right hS (norm_nonneg _)
  have hZ : ‖Z‖ ≤ (2 * ‖A‖ + |p|) * ‖J - I‖ := by
    refine (opNorm_comp_le S₀ (J.adjoint - I)).trans ?_
    rw [hDiffAdjoint]
    exact mul_le_mul_of_nonneg_right (norm_stress p A) (norm_nonneg _)
  change ‖g • T - S₀‖ ≤ _
  rw [hSplit]
  exact ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans
    (add_le_add (add_le_add hX hY) hZ)

private def axialCoordinate : Cartesian →L[ℝ] ℝ := EuclideanSpace.proj (2 : Fin 3)

private def transverseProjection : Tensor := ContinuousLinearMap.id ℝ Cartesian -
  axialCoordinate.smulRight (EuclideanSpace.single 2 1)

private theorem transverseProjection_apply (v : Cartesian) :
    transverseProjection v = WithLp.toLp 2 ![v 0, v 1, (0 : ℝ)] := by
  ext i
  fin_cases i <;> simp [transverseProjection, axialCoordinate, EuclideanSpace.proj]

private theorem norm_transverseProjection_le_one : ‖transverseProjection‖ ≤ 1 := by
  apply opNorm_le_bound _ zero_le_one
  intro v
  rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), transverseProjection_apply]
  simp only [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  change v 0 ^ 2 + v 1 ^ 2 + (0 : ℝ) ^ 2 ≤ v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2
  nlinarith only [sq_nonneg (v 2)]

private theorem norm_axialCoordinate_le_one : ‖axialCoordinate‖ ≤ 1 := by
  apply opNorm_le_bound _ zero_le_one
  intro v
  change ‖v 2‖ ≤ 1 * ‖v‖
  rw [one_mul]
  exact PiLp.norm_apply_le v (2 : Fin 3)

/-- The deviation of the triangular differential from the identity is
the transverse scaling deviation plus the axial shear. -/
theorem norm_radialDifferential_sub_id_le (a b : ℝ) (x : Cartesian) :
    ‖radialDifferential a b x - ContinuousLinearMap.id ℝ Cartesian‖ ≤
      |a - 1| + |b| * ‖(WithLp.toLp 2 ![x 0, x 1] : Transverse)‖ := by
  let T := transverseProjection
  let G := axialCoordinate.smulRight (T x)
  have hDiff : radialDifferential a b x - ContinuousLinearMap.id ℝ Cartesian = (a - 1) • T + b • G := by
    apply ContinuousLinearMap.ext
    intro v
    ext i
    fin_cases i <;> simp [T, G, transverseProjection_apply, axialCoordinate, EuclideanSpace.proj] <;> ring
  have hTrans : ‖T x‖ = ‖(WithLp.toLp 2 ![x 0, x 1] : Transverse)‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [show T x = _ from transverseProjection_apply x]
    simp only [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_two]
    change x 0 ^ 2 + x 1 ^ 2 + (0 : ℝ) ^ 2 = x 0 ^ 2 + x 1 ^ 2
    simp
  have hG : ‖G‖ ≤ ‖(WithLp.toLp 2 ![x 0, x 1] : Transverse)‖ := by
    change ‖axialCoordinate.smulRight (T x)‖ ≤ _
    rw [norm_smulRight_apply, hTrans]
    exact (mul_le_mul_of_nonneg_right norm_axialCoordinate_le_one (norm_nonneg _)).trans_eq (one_mul _)
  rw [hDiff]
  calc
    _ ≤ ‖(a - 1) • T‖ + ‖b • G‖ := norm_add_le _ _
    _ = |a - 1| * ‖T‖ + |b| * ‖G‖ := by rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    _ ≤ _ := add_le_add
      ((mul_le_mul_of_nonneg_left norm_transverseProjection_le_one (abs_nonneg _)).trans_eq (mul_one _))
      (mul_le_mul_of_nonneg_left hG (abs_nonneg _))

theorem norm_inverseDifferential_sub_id_le {R : ℝ} {h : ℝ → ℝ} {x : Cartesian}
    (hx : x ∈ graphTube (fun _ => R)) :
    ‖inverseDifferential R h x - ContinuousLinearMap.id ℝ Cartesian‖ ≤
      |R / h (x 2) - 1| + |deriv h (x 2) / h (x 2)| * R := by
  have hx' : ‖(WithLp.toLp 2 ![x 0, x 1] : Transverse)‖ ≤ R := le_of_lt hx
  unfold inverseDifferential
  refine (norm_radialDifferential_sub_id_le _ _ x).trans ?_
  rw [abs_neg]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hx' (abs_nonneg _))

end

end DropFormation.Manuscript.AppC.Prop01GraphCoefficients
