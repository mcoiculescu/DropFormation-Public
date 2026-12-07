import DropFormation.Definitions.SimilarityProfile
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Moment formula in Proposition 3.1

On the positive branch, changing variables by the height coordinate and
integrating by parts gives the integral of the coordinate against a power
of the height. The primitive combines these two operations before the
limits at the endpoints are taken.
-/

namespace DropFormation
namespace Similarity

open Asymptotics Filter MeasureTheory Set
open scoped Topology

theorem half_moment_eq_integral_heightCoordinate_wide (δ : ℝ) (hδ : 1 < δ)
    (k : ℕ) (hk : δ < (k : ℝ)) :
    (∫ y in Ioi (0 : ℝ), (wideProfile δ hδ y ^ k)⁻¹) =
      (k : ℝ) * ∫ x in Ioi (1 : ℝ), heightCoordinate δ x * x ^ (-(k : ℝ) - 1) := by
  let f := fun y : ℝ => (wideProfile δ hδ y ^ k)⁻¹
  let Z := heightCoordinate δ
  let A := fun y : ℝ => ∫ v in (0 : ℝ)..y, f v
  let W := fun x : ℝ => x ^ (-(k : ℝ))
  let G := fun x : ℝ => A (Z x) - Z x * W x
  have hfcont : Continuous f := ((continuous_wideProfile δ hδ).pow k).inv₀ (fun y =>
    (pow_pos (zero_lt_one.trans_le (one_le_wideProfile δ hδ y)) k).ne')
  have hA (y : ℝ) : HasDerivAt A (f y) y :=
    intervalIntegral.integral_hasDerivAt_right (hfcont.intervalIntegrable _ _)
      (hfcont.stronglyMeasurableAtFilter _ _) hfcont.continuousAt
  have hAcont : Continuous A := continuous_iff_continuousAt.mpr (fun y => (hA y).continuousAt)
  have hZcont : Continuous Z := continuous_heightCoordinate_wide hδ
  have hWcont : ContinuousAt W 1 :=
    continuousAt_id.rpow_const (Or.inl (one_ne_zero : (1 : ℝ) ≠ 0))
  have hGcont : ContinuousWithinAt G (Ici 1) 1 :=
    ((hAcont.comp hZcont).continuousAt.sub
      (hZcont.continuousAt.mul hWcont)).continuousWithinAt
  have hG1 : G 1 = 0 := by simp [G, Z, A, heightCoordinate_one]
  have hGderiv (x : ℝ) (hx : x ∈ Ioi (1 : ℝ)) :
      HasDerivAt G ((k : ℝ) * (Z x * x ^ (-(k : ℝ) - 1))) x := by
    have hx₁ : 1 < x := hx
    have hx₀ : 0 < x := zero_lt_one.trans hx₁
    have hZ : HasDerivAt Z (deriv Z x) x :=
      (hasDerivAt_heightCoordinate (δ := δ) (by linarith) hx₁).differentiableAt.hasDerivAt
    have hW : HasDerivAt W (-(k : ℝ) * x ^ (-(k : ℝ) - 1)) x := by
      simpa only [id_eq, one_mul] using
        (hasDerivAt_id x).rpow_const (p := -(k : ℝ)) (Or.inl hx₀.ne')
    have hprof : wideProfile δ hδ (Z x) = x :=
      (eq_wideProfile_of_heightCoordinate_eq hδ hx₁.le
        (abs_of_nonneg (heightCoordinate_nonneg_wide hδ hx₁.le)).symm).symm
    have hfZ : f (Z x) = W x := by
      dsimp only [f, W]
      rw [hprof, Real.rpow_neg hx₀.le, Real.rpow_natCast]
    have h := ((hA (Z x)).comp x hZ).sub (hZ.mul hW)
    have hval : f (Z x) * deriv Z x -
        (deriv Z x * W x + Z x * (-(k : ℝ) * x ^ (-(k : ℝ) - 1))) =
        (k : ℝ) * (Z x * x ^ (-(k : ℝ) - 1)) := by
      rw [hfZ]
      ring
    rwa [hval] at h
  have hGderiv_nonneg (x : ℝ) (hx : x ∈ Ioi (1 : ℝ)) :
      0 ≤ (k : ℝ) * (Z x * x ^ (-(k : ℝ) - 1)) :=
    mul_nonneg (Nat.cast_nonneg k) <| mul_nonneg
      (heightCoordinate_nonneg_wide hδ (show 1 < x from hx).le)
      (Real.rpow_nonneg (zero_le_one.trans (show 1 < x from hx).le) _)
  have hZasym := heightCoordinate_isEquivalent_wide δ hδ
  have hZtop : Tendsto Z atTop atTop :=
    hZasym.symm.tendsto_atTop (tendsto_rpow_atTop (by linarith))
  have hAlimit : Tendsto (fun x => A (Z x)) atTop (𝓝 (∫ y in Ioi (0 : ℝ), f y)) :=
    intervalIntegral_tendsto_integral_Ioi _
      (((integrable_inv_wideProfile_pow_iff δ hδ k).mpr hk).integrableOn) hZtop
  have hZW : (fun x => Z x * W x) ~[atTop] (fun x : ℝ => x ^ (δ - (k : ℝ))) := by
    refine (hZasym.mul (show W ~[atTop] W from IsEquivalent.refl)).congr_right ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    change (x ^ δ) * x ^ (-(k : ℝ)) = x ^ (δ - (k : ℝ))
    rw [sub_eq_add_neg, Real.rpow_add hx]
  have hZWlim : Tendsto (fun x => Z x * W x) atTop (𝓝 0) := by
    apply hZW.symm.tendsto_nhds
    simpa only [neg_sub] using (tendsto_rpow_neg_atTop (sub_pos.mpr hk))
  have hGlim : Tendsto G atTop (𝓝 (∫ y in Ioi (0 : ℝ), f y)) := by
    simpa only [sub_zero] using hAlimit.sub hZWlim
  simpa only [hG1, sub_zero, integral_const_mul] using
    (integral_Ioi_of_hasDerivAt_of_nonneg hGcont hGderiv hGderiv_nonneg hGlim).symm

theorem half_moment_eq_integral_heightCoordinate (δ : ℝ) (hδ : 2 < δ)
    (k : ℕ) (hk : δ < (k : ℝ)) :
    (∫ y in Ioi (0 : ℝ), (profile δ hδ y ^ k)⁻¹) =
      (k : ℝ) * ∫ x in Ioi (1 : ℝ), heightCoordinate δ x * x ^ (-(k : ℝ) - 1) :=
  half_moment_eq_integral_heightCoordinate_wide δ (one_lt_two.trans hδ) k hk

end Similarity
end DropFormation
