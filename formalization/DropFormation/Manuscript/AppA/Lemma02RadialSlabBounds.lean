import DropFormation.Manuscript.AppA.Lemma02RadialCoefficientBounds
import DropFormation.Manuscript.AppC.Lemma02GraphChartBounds
import DropFormation.Manuscript.AppC.Prop01GraphL2

/-!
# First derivative bounds for the radial slab chart

The normalized height and slope bounds control both chart derivatives and
both volume factors. These bounds apply to the C¹ limits of the slab family.
-/

open ContinuousLinearMap Set

namespace DropFormation.Manuscript.AppA.Lemma02RadialSlabBounds

open AppB.ScreenedPressureSlab AppC.Lemma02RadiusSlab AppC.Prop01GraphChange
  AppC.Prop01GraphL2 Lemma01Piola Lemma02RadialCoefficientBounds

/-- The normalized C¹ chart and its inverse have common bounds for the
operator norm of the derivative and the magnitude of the Jacobian. -/
theorem normalizedSlab_firstDerivative_bounds {h : ℝ → ℝ} (hc : ContDiff ℝ 1 h)
    (hp : ∀ z, 0 < h z)
    (hh : ∀ z ∈ Icc (-1) 1, (9 / 10 : ℝ) ≤ h z ∧ h z ≤ 11 / 10)
    (hh' : ∀ z ∈ Icc (-1) 1, |deriv h z| ≤ 1 / 40) :
    let F := graphChart (show 0 < (1 : ℝ) by norm_num) hc.continuous hp
    (∀ x ∈ unitSlab (fun _ => 1) 1, ‖fderiv ℝ F x‖ ≤ 2 ∧ jacobian F x ≤ 2) ∧
      ∀ y ∈ unitSlab h 1, ‖fderiv ℝ F.symm y‖ ≤ 2 ∧ jacobian F.symm y ≤ 2 := by
  let rPos : 0 < (1 : ℝ) := by norm_num
  let F := graphChart rPos hc.continuous hp
  let U := unitSlab (fun _ => 1) 1
  let V := unitSlab h 1
  let I := ContinuousLinearMap.id ℝ Cartesian
  have hId : ‖I‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  have hPre : F ⁻¹' V = U := graphChart_preimage_unitSlab rPos hc.continuous hp
  constructor
  · intro x hx
    change ‖fderiv ℝ F x‖ ≤ 2 ∧ jacobian F x ≤ 2
    have hx₀ : x ∈ U := hx
    have hz : x 2 ∈ Icc (-1 : ℝ) 1 := ⟨(abs_lt.mp hx₀.1).1.le, (abs_lt.mp hx₀.1).2.le⟩
    have hHeight : |h (x 2) - 1| ≤ 1 / 10 := by
      obtain ⟨hLo, hHi⟩ := hh (x 2) hz
      exact abs_le.mpr ⟨by linarith only [hLo], by linarith only [hHi]⟩
    have hDiff : fderiv ℝ F x = radialDifferential (h (x 2)) (deriv h (x 2)) x := by
      simpa only [differential, div_one] using
        (hasFDerivAt_graphChart rPos hc.continuous hp (hc.differentiable one_ne_zero (x 2))).fderiv
    have hBound : ‖fderiv ℝ F x - I‖ ≤ 1 / 10 + 1 / 40 := by
      rw [hDiff]
      refine (norm_radialDifferential_sub_id_le _ _ x).trans ?_
      refine add_le_add hHeight ?_
      have hR : ‖(WithLp.toLp 2 ![x 0, x 1] : Transverse)‖ ≤ 1 := hx₀.2.le
      exact ((mul_le_mul_of_nonneg_left hR (abs_nonneg _)).trans_eq (mul_one _)).trans (hh' _ hz)
    constructor
    · calc
        ‖fderiv ℝ F x‖ = ‖fderiv ℝ F x - I + I‖ := by rw [sub_add_cancel]
        _ ≤ ‖fderiv ℝ F x - I‖ + ‖I‖ := norm_add_le _ _
        _ ≤ 2 := by linarith only [hBound, hId]
    · rw [graphChart_jacobian rPos hc hp, div_one]
      have hW := (radialKornCoefficients_bound hh hh' hx₀).2
      rwa [abs_of_nonneg (sq_nonneg _)] at hW
  · intro y hy
    change ‖fderiv ℝ F.symm y‖ ≤ 2 ∧ jacobian F.symm y ≤ 2
    have hy₀ : y ∈ V := hy
    have hz : y 2 ∈ Icc (-1 : ℝ) 1 := ⟨(abs_lt.mp hy₀.1).1.le, (abs_lt.mp hy₀.1).2.le⟩
    constructor
    · obtain ⟨x, rfl⟩ := F.surjective y
      have hx : x ∈ U := by
        rw [← hPre]
        exact hy₀
      rw [fderiv_graphChart_symm_image rPos hc hp x]
      exact (radialKornCoefficients_bound hh hh' hx).1
    · rw [inverseJacobian rPos hc hp y]
      have hR : 1 / h (y 2) ≤ 10 / 9 := by
        calc
          _ ≤ 1 / (9 / 10 : ℝ) := div_le_div_of_nonneg_left zero_le_one (by norm_num) (hh _ hz).1
          _ = _ := by norm_num
      have hSq := (sq_le_sq₀ (div_nonneg zero_le_one (hp (y 2)).le) (by norm_num : (0 : ℝ) ≤ 10 / 9)).mpr hR
      exact hSq.trans (by norm_num)

end DropFormation.Manuscript.AppA.Lemma02RadialSlabBounds
