import DropFormation.Manuscript.AppC.Prop01Perturbation
import Mathlib.Analysis.Normed.Operator.Bilinear

/-!
# Variation of the top derivative in Lemma D.2

The term `b³ DG(b)[v] - Pθ(b³v)` is estimated by the multiplier identity
at the cylinder and the second derivative bound along the graph segment.
-/

namespace DropFormation.Manuscript.AppD.Lemma02LinearVariation

open Set
open AppC.Prop01Perturbation

theorem norm_cube_weighted_linearVariation_le {X Y Z : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (MX : Z →L[ℝ] X →L[ℝ] X) (MY : Z →L[ℝ] Y →L[ℝ] Y)
    (A P : X →L[ℝ] Y) (cube one : Z) (v w : X) {M K B : ℝ}
    (hX : ∀ a, MX one a = a) (hY : ∀ a, MY one a = a)
    (hMX : ‖MX‖ ≤ M) (hMY : ‖MY‖ ≤ M) (hA : ‖A‖ ≤ K) (hP : ‖P‖ ≤ K)
    (hCube : ‖cube - one‖ ≤ B * ‖w‖)
    (hDiff : ‖A v - P v‖ ≤ K * ‖w‖ * ‖v‖) :
    ‖MY cube (A v) - P (MX cube v)‖ ≤ (2 * M * B * K + K) * ‖w‖ * ‖v‖ := by
  have hM₀ : 0 ≤ M := (norm_nonneg MX).trans hMX
  have hK₀ : 0 ≤ K := (norm_nonneg A).trans hA
  have hBw : 0 ≤ B * ‖w‖ := (norm_nonneg _).trans hCube
  have hA₀ : ‖A v‖ ≤ K * ‖v‖ := (A.le_opNorm v).trans
    (mul_le_mul_of_nonneg_right hA (norm_nonneg _))
  have hMY₀ : ‖MY (cube - one) (A v)‖ ≤ M * (B * ‖w‖) * (K * ‖v‖) := by
    have h := ((MY (cube - one)).le_opNorm (A v)).trans
      (mul_le_mul_of_nonneg_right (MY.le_opNorm _) (norm_nonneg _))
    exact h.trans (mul_le_mul (mul_le_mul hMY hCube (norm_nonneg _) hM₀) hA₀
      (norm_nonneg _) (mul_nonneg hM₀ hBw))
  have hMX₀ : ‖MX (cube - one) v‖ ≤ M * (B * ‖w‖) * ‖v‖ := by
    have h := ((MX (cube - one)).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (MX.le_opNorm _) (norm_nonneg _))
    exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul hMX hCube (norm_nonneg _) hM₀) (norm_nonneg _))
  have hPMX : ‖P (MX (cube - one) v)‖ ≤ K * (M * (B * ‖w‖) * ‖v‖) :=
    (P.le_opNorm _).trans (mul_le_mul hP hMX₀ (norm_nonneg _) hK₀)
  rw [show MY cube (A v) - P (MX cube v) =
      MY (cube - one) (A v) + (A v - P v) - P (MX (cube - one) v) by
    simp only [map_sub, sub_apply, hX, hY]
    abel]
  calc
    _ ≤ ‖MY (cube - one) (A v)‖ + ‖A v - P v‖ + ‖P (MX (cube - one) v)‖ :=
      (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ M * (B * ‖w‖) * (K * ‖v‖) + K * ‖w‖ * ‖v‖ + K * (M * (B * ‖w‖) * ‖v‖) :=
      add_le_add (add_le_add hMY₀ hDiff) hPMX
    _ = _ := by ring

/-- The norm estimate applied to the first derivative of the fixed-force graph map. -/
theorem norm_cube_weighted_fderivVariation_le {X Y Z : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (MX : Z →L[ℝ] X →L[ℝ] X) (MY : Z →L[ℝ] Y →L[ℝ] Y)
    (G : X → Y) (P : X →L[ℝ] Y) (cube one : Z) (v w : X) {M K B : ℝ}
    (hX : ∀ a, MX one a = a) (hY : ∀ a, MY one a = a)
    (hMX : ‖MX‖ ≤ M) (hMY : ‖MY‖ ≤ M)
    (hCylinder : fderiv ℝ G 0 = P) (hA : ‖fderiv ℝ G w‖ ≤ K) (hP : ‖P‖ ≤ K)
    (hCube : ‖cube - one‖ ≤ B * ‖w‖)
    (hDiff : ∀ z ∈ segment ℝ 0 w, DifferentiableAt ℝ (fderiv ℝ G) z)
    (hBound : ∀ z ∈ segment ℝ 0 w, ‖fderiv ℝ (fderiv ℝ G) z‖ ≤ K) :
    ‖MY cube (fderiv ℝ G w v) - P (MX cube v)‖ ≤ (2 * M * B * K + K) * ‖w‖ * ‖v‖ := by
  apply norm_cube_weighted_linearVariation_le MX MY (fderiv ℝ G w) P cube one v w
    hX hY hMX hMY hA hP hCube
  have h := norm_fderiv_sub_apply_le G w v K hDiff hBound
  simpa only [hCylinder, sub_apply] using h

end DropFormation.Manuscript.AppD.Lemma02LinearVariation
