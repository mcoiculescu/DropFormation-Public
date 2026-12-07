import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic.Ring

/-!
# The cutoff remainder in the cylinder commutator

Taylor's formula along the unit interval gives the exact quadratic
remainder. Its value and its base-point derivative are bounded uniformly
in the translation.
-/

set_option autoImplicit false

namespace DropFormation.Manuscript.AppC.Lemma04TaylorRemainder

open Filter MeasureTheory Set
open scoped ContDiff Interval Topology

noncomputable section

/-- Quadratic remainder in the expansion of (chi(x)-chi(x-z)). -/
def cutoffTaylorRemainder (χ : ℝ → ℝ) (x z : ℝ) : ℝ :=
  -(∫ t in (0 : ℝ)..1, (1 - t) * deriv (deriv χ) (x - z * t))

theorem cutoff_difference_eq_linear_quadratic {χ : ℝ → ℝ} (hχ : ContDiff ℝ 2 χ)
    (x z : ℝ) :
    χ x - χ (x - z) = z * deriv χ x + z ^ 2 * cutoffTaylorRemainder χ x z := by
  let F := fun t : ℝ => χ (x - z * t)
  let G := fun t : ℝ => -z * deriv χ (x - z * t)
  let J := fun t : ℝ => z ^ 2 * deriv (deriv χ) (x - z * t)
  have hinner (t : ℝ) : HasDerivAt (fun u : ℝ => x - z * u) (-z) t := by
    simpa only [id_eq, mul_one] using ((hasDerivAt_id t).const_mul z).const_sub x
  have hdiff := hχ.differentiable (by norm_num)
  have hdiff' := hχ.differentiable_deriv_two
  have hF (t : ℝ) : HasDerivAt F (G t) t := by
    apply (((hdiff (x - z * t)).hasDerivAt).comp t (hinner t)).congr_deriv
    change deriv χ (x - z * t) * -z = -z * deriv χ (x - z * t)
    exact mul_comm _ _
  have hG (t : ℝ) : HasDerivAt G (J t) t := by
    apply (((hdiff' (x - z * t)).hasDerivAt.comp t (hinner t)).const_mul (-z)).congr_deriv
    change -z * (deriv (deriv χ) (x - z * t) * -z) = _
    dsimp [J]
    ring
  have hcG : Continuous G := continuous_iff_continuousAt.mpr fun t => (hG t).continuousAt
  have hcJ : Continuous J := continuous_const.mul
    ((hχ.deriv' : ContDiff ℝ 1 (deriv χ)).continuous_deriv_one.comp
      (continuous_const.sub (continuous_const.mul continuous_id)))
  have hw (t : ℝ) : HasDerivAt (fun u : ℝ => 1 - u) (-1) t := (hasDerivAt_id t).const_sub 1
  have hp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (a := (0 : ℝ)) (b := 1) (u := fun t => 1 - t) (u' := fun _ => -1) (v := G) (v' := J)
    (continuous_const.sub continuous_id).continuousOn hcG.continuousOn
    (fun t _ => hw t) (fun t _ => hG t) (continuous_const.intervalIntegrable _ _)
    (hcJ.intervalIntegrable _ _)
  have hGint : (∫ t in (0 : ℝ)..1, G t) = F 1 - F 0 :=
    intervalIntegral.integral_deriv_eq_sub' F (funext fun t => (hF t).deriv)
      (fun t _ => (hF t).differentiableAt) hcG.continuousOn
  have hleft : (∫ t in (0 : ℝ)..1, (1 - t) * J t) =
      z ^ 2 * (∫ t in (0 : ℝ)..1, (1 - t) * deriv (deriv χ) (x - z * t)) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t _
    dsimp only [J]
    ring
  simp only [sub_self, zero_mul, sub_zero, one_mul, zero_sub, neg_one_mul,
    intervalIntegral.integral_neg, sub_neg_eq_add, hGint, hleft] at hp
  dsimp only [F, G] at hp
  simp only [mul_zero, mul_one, sub_zero] at hp
  unfold cutoffTaylorRemainder
  linarith only [hp]

private theorem unitWeight_abs_le (t : ℝ) (ht : t ∈ uIoc (0 : ℝ) 1) : |1 - t| ≤ 1 := by
  rw [uIoc_of_le zero_le_one] at ht
  rw [abs_of_nonneg (sub_nonneg.mpr ht.2)]
  linarith [ht.1]

theorem cutoffTaylorRemainder_abs_le {χ : ℝ → ℝ} {M₂ : ℝ}
    (h₂ : ∀ y : ℝ, |deriv (deriv χ) y| ≤ M₂) (x z : ℝ) :
    |cutoffTaylorRemainder χ x z| ≤ M₂ := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (0 : ℝ)) (b := 1) (C := M₂)
    (f := fun t => (1 - t) * deriv (deriv χ) (x - z * t)) (fun t ht => by
      rw [Real.norm_eq_abs, abs_mul]
      simpa only [one_mul] using mul_le_mul (unitWeight_abs_le t ht) (h₂ _) (abs_nonneg _) zero_le_one)
  simpa only [cutoffTaylorRemainder, abs_neg, Real.norm_eq_abs, sub_zero, abs_one, mul_one] using h

theorem cutoffTaylorRemainder_hasDerivAt {χ : ℝ → ℝ} {M₃ : ℝ}
    (hχ : ContDiff ℝ 3 χ) (h₃ : ∀ y : ℝ, |deriv (deriv (deriv χ)) y| ≤ M₃) (x z : ℝ) :
    HasDerivAt (fun y => cutoffTaylorRemainder χ y z)
      (-(∫ t in (0 : ℝ)..1, (1 - t) * deriv (deriv (deriv χ)) (x - z * t))) x := by
  let G := deriv (deriv χ)
  let J := deriv G
  let F := fun y t : ℝ => (1 - t) * G (y - z * t)
  let F' := fun y t : ℝ => (1 - t) * J (y - z * t)
  have hG : ContDiff ℝ 1 G := ((hχ.deriv' : ContDiff ℝ 2 (deriv χ)).deriv')
  have hF (y : ℝ) : Continuous (F y) :=
    (continuous_const.sub continuous_id).mul (hG.continuous.comp
      (continuous_const.sub (continuous_const.mul continuous_id)))
  have hF' (y : ℝ) : Continuous (F' y) :=
    (continuous_const.sub continuous_id).mul (hG.continuous_deriv_one.comp
      (continuous_const.sub (continuous_const.mul continuous_id)))
  have hs : (Set.univ : Set ℝ) ∈ nhds x := univ_mem
  have h := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (a := (0 : ℝ)) (b := 1) (μ := volume) (s := Set.univ) (bound := fun _ => M₃)
    (F := F) (F' := F') hs
    (Eventually.of_forall fun y => (hF y).aestronglyMeasurable) ((hF x).intervalIntegrable _ _)
    (hF' x).aestronglyMeasurable
    (Eventually.of_forall fun t ht y _ => by
      dsimp only [F', J, G]
      rw [Real.norm_eq_abs, abs_mul]
      simpa only [one_mul] using mul_le_mul (unitWeight_abs_le t ht) (h₃ _) (abs_nonneg _) zero_le_one)
    (continuous_const.intervalIntegrable _ _)
    (Eventually.of_forall fun t _ y _ => by
      have hinner : HasDerivAt (fun r : ℝ => r - z * t) 1 y := by
        simpa only [id_eq] using (hasDerivAt_id y).sub_const (z * t)
      simpa only [F, F', J, mul_one, Function.comp_def] using
        (((hG.differentiable (by norm_num) (y - z * t)).hasDerivAt.comp y hinner).const_mul (1 - t)))).2
  exact h.neg

theorem cutoffTaylorRemainder_deriv_abs_le {χ : ℝ → ℝ} {M₃ : ℝ}
    (hχ : ContDiff ℝ 3 χ) (h₃ : ∀ y : ℝ, |deriv (deriv (deriv χ)) y| ≤ M₃) (x z : ℝ) :
    |deriv (fun y => cutoffTaylorRemainder χ y z) x| ≤ M₃ := by
  rw [(cutoffTaylorRemainder_hasDerivAt hχ h₃ x z).deriv]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (0 : ℝ)) (b := 1) (C := M₃)
    (f := fun t => (1 - t) * deriv (deriv (deriv χ)) (x - z * t)) (fun t ht => by
      rw [Real.norm_eq_abs, abs_mul]
      simpa only [one_mul] using mul_le_mul (unitWeight_abs_le t ht) (h₃ _) (abs_nonneg _) zero_le_one)
  simpa only [abs_neg, Real.norm_eq_abs, sub_zero, abs_one, mul_one] using h

theorem cutoffTaylorRemainder_base_lipschitz {χ : ℝ → ℝ} {M₃ : ℝ}
    (hχ : ContDiff ℝ 3 χ) (h₃ : ∀ y : ℝ, |deriv (deriv (deriv χ)) y| ≤ M₃)
    (x y z : ℝ) :
    |cutoffTaylorRemainder χ x z - cutoffTaylorRemainder χ y z| ≤ M₃ * |x - y| := by
  simpa only [Real.norm_eq_abs] using
    Convex.norm_image_sub_le_of_norm_deriv_le (s := Set.univ)
      (f := fun t => cutoffTaylorRemainder χ t z)
      (fun t _ => (cutoffTaylorRemainder_hasDerivAt hχ h₃ t z).differentiableAt)
      (fun t _ => by simpa only [Real.norm_eq_abs] using cutoffTaylorRemainder_deriv_abs_le hχ h₃ t z)
      convex_univ (Set.mem_univ y) (Set.mem_univ x)

theorem cutoffTaylorRemainder_shift_lipschitz {χ : ℝ → ℝ} {M₃ : ℝ}
    (hχ : ContDiff ℝ 3 χ) (h₃ : ∀ y : ℝ, |deriv (deriv (deriv χ)) y| ≤ M₃)
    (x z w : ℝ) :
    |cutoffTaylorRemainder χ x z - cutoffTaylorRemainder χ x w| ≤ M₃ * |z - w| := by
  let G := deriv (deriv χ)
  let F (a : ℝ) := fun t : ℝ => (1 - t) * G (x - a * t)
  have hG : ContDiff ℝ 1 G := ((hχ.deriv' : ContDiff ℝ 2 (deriv χ)).deriv')
  have hM₃ : 0 ≤ M₃ := (abs_nonneg _).trans (h₃ 0)
  have hF (a : ℝ) : IntervalIntegrable (F a) volume 0 1 :=
    ((continuous_const.sub continuous_id).mul (hG.continuous.comp
      (continuous_const.sub (continuous_const.mul continuous_id)))).intervalIntegrable _ _
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (0 : ℝ)) (b := 1) (C := M₃ * |z - w|)
    (f := fun t => F z t - F w t) (by
      intro t ht
      have ht' : t ∈ Ioc (0 : ℝ) 1 := by
        rwa [uIoc_of_le (show (0 : ℝ) ≤ 1 by norm_num)] at ht
      have hdiff : |(x - z * t) - (x - w * t)| ≤ |z - w| := by
        rw [show (x - z * t) - (x - w * t) = -((z - w) * t) by ring,
          abs_neg, abs_mul, abs_of_nonneg ht'.1.le]
        exact mul_le_of_le_one_right (abs_nonneg _) ht'.2
      have hmv : |G (x - z * t) - G (x - w * t)| ≤ M₃ * |(x - z * t) - (x - w * t)| := by
        simpa only [Real.norm_eq_abs] using
          Convex.norm_image_sub_le_of_norm_deriv_le (s := Set.univ) (f := G)
            (fun y _ => hG.differentiable (by norm_num) y)
            (fun y _ => by simpa only [Real.norm_eq_abs] using h₃ y)
            convex_univ (Set.mem_univ (x - w * t)) (Set.mem_univ (x - z * t))
      simp only [F, Real.norm_eq_abs, ← mul_sub, abs_mul]
      simpa only [one_mul] using mul_le_mul (unitWeight_abs_le t ht)
        (hmv.trans (mul_le_mul_of_nonneg_left hdiff hM₃)) (abs_nonneg _) zero_le_one)
  rw [intervalIntegral.integral_sub (hF z) (hF w)] at hnorm
  change |-(∫ t in (0 : ℝ)..1, F z t) - -(∫ t in (0 : ℝ)..1, F w t)| ≤ _
  rw [show -(∫ t in (0 : ℝ)..1, F z t) - -(∫ t in (0 : ℝ)..1, F w t) =
    -((∫ t in (0 : ℝ)..1, F z t) - ∫ t in (0 : ℝ)..1, F w t) by ring, abs_neg]
  simpa only [Real.norm_eq_abs, sub_zero, abs_one, mul_one] using hnorm

end

end DropFormation.Manuscript.AppC.Lemma04TaylorRemainder
