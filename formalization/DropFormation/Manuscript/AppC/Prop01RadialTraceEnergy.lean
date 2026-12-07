import DropFormation.Definitions.AxisymmetricDivergence
import DropFormation.Manuscript.AppC.Lemma02Stress
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Radial trace energy on the cylinder

Apply the fundamental theorem to `r V_r` and the weighted Cauchy–Schwarz
inequality for the radial measure `r dr`. The azimuthal Cartesian
gradient supplies the `V_r/r` term at a meridian.
-/

namespace DropFormation.Manuscript.AppC.Prop01RadialTraceEnergy

open MeasureTheory Set
open Lemma02Stress (gradientDensity)
open scoped Interval

theorem radialTrace_sq_le_weighted {R : ℝ} (hR : 0 < R) {f d : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 0 R)) (hd : ContinuousOn d (Icc 0 R))
    (hDeriv : ∀ r ∈ Ioo 0 R, HasDerivAt (fun s => s * f s) (r * d r) r) :
    f R ^ 2 ≤ (1 / 2 : ℝ) * ∫ r in 0..R, r * d r ^ 2 := by
  let c := 2 * f R / R
  let N := ∫ r in 0..R, r * d r ^ 2
  have hI : IntervalIntegrable (fun r => r * d r) volume 0 R :=
    (continuousOn_id.mul hd).intervalIntegrable_of_Icc hR.le
  have hN : IntervalIntegrable (fun r => r * d r ^ 2) volume 0 R :=
    (continuousOn_id.mul (hd.pow 2)).intervalIntegrable_of_Icc hR.le
  have hFTC : (∫ r in 0..R, r * d r) = R * f R := by
    simpa only [Pi.mul_apply, id_eq, zero_mul, sub_zero] using intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
      hR.le (continuousOn_id.mul hf) hDeriv hI
  have hLin : IntervalIntegrable (fun r => (2 * c) * (r * d r)) volume 0 R := hI.const_mul _
  have hConst : IntervalIntegrable (fun r => c ^ 2 * r) volume 0 R :=
    (continuous_const.mul continuous_id).intervalIntegrable _ _
  have hPoly (r : ℝ) : r * (d r - c) ^ 2 = r * d r ^ 2 - (2 * c) * (r * d r) + c ^ 2 * r := by ring
  have hNon : 0 ≤ ∫ r in 0..R, r * (d r - c) ^ 2 :=
    intervalIntegral.integral_nonneg hR.le fun r hr => mul_nonneg hr.1 (sq_nonneg _)
  have hRearrange : N - (2 * c) * (R * f R) + c ^ 2 * (R ^ 2 / 2) = N - 2 * f R ^ 2 := by
    dsimp only [c]
    field_simp [hR.ne']
    ring
  simp_rw [hPoly] at hNon
  rw [intervalIntegral.integral_add (hN.sub hLin) hConst,
    intervalIntegral.integral_sub hN hLin, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, hFTC, integral_id, zero_pow (by norm_num), sub_zero] at hNon
  change 0 ≤ N - (2 * c) * (R * f R) + c ^ 2 * (R ^ 2 / 2) at hNon
  rw [hRearrange] at hNon
  linarith only [hNon]

theorem meridianRadialTrace_sq_le_gradient {R : ℝ} (hR : 0 < R) (z : ℝ)
    {s : Set Cartesian} {v : Cartesian → Cartesian} (hv : ContDiff ℝ 1 v)
    (hAxis : CartesianAxisymmetricOn s v) (hMerid : ∀ r ∈ Icc 0 R, meridianPoint r z ∈ s) :
    (v (meridianPoint R z) 0) ^ 2 ≤ ∫ r in 0..R, r * gradientDensity (fderiv ℝ v (meridianPoint r z)) := by
  let A (r : ℝ) := fderiv ℝ v (meridianPoint r z)
  let e (i : Fin 3) : Cartesian := EuclideanSpace.single i 1
  let f (r : ℝ) := v (meridianPoint r z) 0
  let d (r : ℝ) := A r (e 0) 0 + A r (e 1) 1
  have hm : Continuous (fun r => meridianPoint r z) := by
    apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
    apply continuous_pi
    intro i
    fin_cases i
    · exact continuous_id
    · exact continuous_const
    · exact continuous_const
  have hA : Continuous A := (hv.continuous_fderiv one_ne_zero).comp hm
  have hEntry (i j : Fin 3) : Continuous (fun r => A r (e i) j) :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp (hA.clm_apply continuous_const)
  have hf : Continuous f := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.comp (hv.continuous.comp hm)
  have hd : Continuous d := (hEntry 0 0).add (hEntry 1 1)
  have hDeriv (r : ℝ) (hr : r ∈ Ioo 0 R) : HasDerivAt (fun t => t * f t) (r * d r) r := by
    refine (hasDerivAt_mul_meridianRadialCartesian hAxis (hMerid r (Ioo_subset_Icc_self hr))
      (hv.differentiable_one (meridianPoint r z)).hasFDerivAt).congr_deriv ?_
    simp only [A, e, d, divergenceOf, Fin.sum_univ_three]
    ring
  refine (radialTrace_sq_le_weighted hR hf.continuousOn hd.continuousOn hDeriv).trans ?_
  have hg : Continuous (fun r => gradientDensity (A r)) := by
    unfold gradientDensity
    exact continuous_finsetSum _ fun i _ => ((hA.clm_apply continuous_const).norm.pow 2)
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on hR.le
    ((continuous_const.mul (continuous_id.mul (hd.pow 2))).intervalIntegrable _ _)
    ((continuous_id.mul hg).intervalIntegrable _ _)
  intro r hr
  have h₀ := sq_le_sq₀ (norm_nonneg (A r (e 0) 0)) (norm_nonneg (A r (e 0)))
    |>.2 (PiLp.norm_apply_le (A r (e 0)) 0)
  have h₁ := sq_le_sq₀ (norm_nonneg (A r (e 1) 1)) (norm_nonneg (A r (e 1)))
    |>.2 (PiLp.norm_apply_le (A r (e 1)) 1)
  simp only [Real.norm_eq_abs, sq_abs] at h₀ h₁
  have hD : d r ^ 2 / 2 ≤ gradientDensity (A r) := by
    rw [gradientDensity, Fin.sum_univ_three]
    change (A r (e 0) 0 + A r (e 1) 1) ^ 2 / 2 ≤
      ‖A r (e 0)‖ ^ 2 + ‖A r (e 1)‖ ^ 2 + ‖A r (e 2)‖ ^ 2
    nlinarith only [h₀, h₁, sq_nonneg (A r (e 0) 0 - A r (e 1) 1), sq_nonneg ‖A r (e 2)‖]
  calc
    (1 / 2 : ℝ) * (r * d r ^ 2) = r * (d r ^ 2 / 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hD hr.1

end DropFormation.Manuscript.AppC.Prop01RadialTraceEnergy
