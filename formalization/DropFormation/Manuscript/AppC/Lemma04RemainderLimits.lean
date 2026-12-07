import Mathlib.Analysis.Complex.Norm
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Limits in the integrable commutator remainder

Uniformly bounded pointwise convergence passes through the quadratic
kernel integral and through spatial test pairings.
-/

set_option autoImplicit false

namespace DropFormation.Manuscript.AppC.Lemma04RemainderLimits

open Filter MeasureTheory
open scoped Topology

noncomputable section

/-- The integral operator for an integrable weight and a two-variable
Taylor remainder factor. -/
def quadraticRemainder (W : ℝ → ℂ) (r : ℝ → ℝ → ℂ)
    (f : ℝ → ℝ) (x : ℝ) : ℂ :=
  ∫ z : ℝ, W z * (r x z * (f (x - z) : ℂ))

private theorem quadraticRemainder_integrand_meas {W : ℝ → ℂ} {r : ℝ → ℝ → ℂ}
    {f : ℝ → ℝ} (hW : Integrable W) (hr : ∀ x, Continuous (r x)) (hf : Continuous f)
    (x : ℝ) :
    AEStronglyMeasurable (fun z => W z * (r x z * (f (x - z) : ℂ))) volume :=
  hW.aestronglyMeasurable.mul ((hr x).aestronglyMeasurable.mul
    ((Complex.continuous_ofReal.comp (hf.comp (continuous_const.sub continuous_id))).aestronglyMeasurable))

private theorem quadraticRemainder_integrand_norm_le {W : ℝ → ℂ} {r : ℝ → ℝ → ℂ}
    {f : ℝ → ℝ} {M B : ℝ} (hM : 0 ≤ M) (hr : ∀ x z, ‖r x z‖ ≤ M)
    (hf : ∀ x, |f x| ≤ B) (x z : ℝ) :
    ‖W z * (r x z * (f (x - z) : ℂ))‖ ≤ ‖W z‖ * (M * B) := by
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (mul_le_mul (hr x z) (hf (x - z)) (abs_nonneg _) hM)
    (norm_nonneg _)

theorem norm_quadraticRemainder_le {W : ℝ → ℂ} {r : ℝ → ℝ → ℂ} {f : ℝ → ℝ}
    {M B : ℝ} (hW : Integrable W) (hM : 0 ≤ M) (hr : ∀ x z, ‖r x z‖ ≤ M)
    (hf : ∀ x, |f x| ≤ B) (x : ℝ) :
    ‖quadraticRemainder W r f x‖ ≤ (∫ z : ℝ, ‖W z‖) * (M * B) := by
  unfold quadraticRemainder
  rw [← integral_mul_const]
  exact norm_integral_le_of_norm_le (hW.norm.mul_const (M * B))
    (Eventually.of_forall (quadraticRemainder_integrand_norm_le hM hr hf x))

theorem continuous_quadraticRemainder {W : ℝ → ℂ} {r : ℝ → ℝ → ℂ} {f : ℝ → ℝ}
    {M B : ℝ} (hW : Integrable W) (hM : 0 ≤ M) (hr : ∀ x z, ‖r x z‖ ≤ M)
    (hrx : ∀ z, Continuous (fun x => r x z)) (hrz : ∀ x, Continuous (r x))
    (hf : Continuous f) (hB : ∀ x, |f x| ≤ B) :
    Continuous (quadraticRemainder W r f) := by
  rw [continuous_iff_continuousAt]
  intro x
  apply tendsto_integral_filter_of_dominated_convergence (fun z : ℝ => ‖W z‖ * (M * B))
  · exact Eventually.of_forall (quadraticRemainder_integrand_meas hW hrz hf)
  · exact Eventually.of_forall fun y => Eventually.of_forall
      (quadraticRemainder_integrand_norm_le hM hr hB y)
  · exact hW.norm.mul_const (M * B)
  · exact Eventually.of_forall fun z => (continuous_const.mul ((hrx z).mul
      (Complex.continuous_ofReal.comp (hf.comp (continuous_id.sub continuous_const))))).continuousAt.tendsto

/-- Bounded pointwise convergence passes through the integrable remainder and
its spatial test pairing. -/
theorem tendsto_quadraticRemainder_pairing {W : ℝ → ℂ} {r : ℝ → ℝ → ℂ}
    {f : ℝ → ℝ} {g : ℕ → ℝ → ℝ} {M B : ℝ}
    (hW : Integrable W) (hM : 0 ≤ M) (hr : ∀ x z, ‖r x z‖ ≤ M)
    (hrx : ∀ z, Continuous (fun x => r x z)) (hrz : ∀ x, Continuous (r x))
    (hg : ∀ n, Continuous (g n)) (hBg : ∀ n x, |g n x| ≤ B)
    (hlim : ∀ x, Tendsto (fun n => g n x) atTop (nhds (f x)))
    {φ : ℝ → ℂ} (hφ : Integrable φ) :
    Tendsto (fun n => ∫ x : ℝ, φ x * quadraticRemainder W r (g n) x) atTop
      (nhds (∫ x : ℝ, φ x * quadraticRemainder W r f x)) := by
  have hPoint (x : ℝ) : Tendsto (fun n => quadraticRemainder W r (g n) x) atTop
      (nhds (quadraticRemainder W r f x)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun z : ℝ => ‖W z‖ * (M * B))
    · exact Eventually.of_forall fun n => quadraticRemainder_integrand_meas hW hrz (hg n) x
    · exact Eventually.of_forall fun n => Eventually.of_forall
        (quadraticRemainder_integrand_norm_le hM hr (hBg n) x)
    · exact hW.norm.mul_const (M * B)
    · exact Eventually.of_forall fun z => tendsto_const_nhds.mul (tendsto_const_nhds.mul
        ((Complex.continuous_ofReal.tendsto (f (x - z))).comp (hlim (x - z))))
  let C := (∫ z : ℝ, ‖W z‖) * (M * B)
  apply tendsto_integral_filter_of_dominated_convergence (fun x : ℝ => ‖φ x‖ * C)
  · exact Eventually.of_forall fun n => hφ.aestronglyMeasurable.mul
      (continuous_quadraticRemainder hW hM hr hrx hrz (hg n) (hBg n)).aestronglyMeasurable
  · exact Eventually.of_forall fun n => Eventually.of_forall fun x => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (norm_quadraticRemainder_le hW hM hr (hBg n) x) (norm_nonneg _)
  · exact hφ.norm.mul_const C
  · exact Eventually.of_forall fun x => tendsto_const_nhds.mul (hPoint x)

end

end DropFormation.Manuscript.AppC.Lemma04RemainderLimits
