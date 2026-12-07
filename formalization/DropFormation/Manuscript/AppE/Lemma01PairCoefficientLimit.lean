import DropFormation.Manuscript.AppE.Lemma01PairWeight
import Mathlib.Topology.MetricSpace.Pseudo.Basic

/-!
# Replacing the spatial coefficients by their first-label values

The relative height approaches one locally. The tension coefficient and
the fourth-jet reaction can therefore be replaced by their spatially
constant values before taking weak limits in time.
-/

namespace DropFormation.Manuscript.AppE.Lemma01PairCoefficientLimit

open Filter Set
open scoped Topology
open Lemma01PairWeight

/-- The pointwise closure error and the relative radius give a uniform
replacement error for both coefficients on a compact spacetime box. -/
theorem tendstoUniformlyOn_coefficientAdjustments {X : Type*} {S : Set X}
    {r θ e e₀ : ℕ → X → ℝ} {E : ℕ → ℝ}
    (hr : TendstoUniformlyOn r (fun _ => 1) atTop S) (hE : Tendsto E atTop (𝓝 0))
    (hData : ∀ᶠ n in atTop, ∀ x ∈ S,
      r n x ∈ Icc (0 : ℝ) 2 ∧ θ n x ∈ Icc (0 : ℝ) (3 / 2) ∧
      |e n x| ≤ E n ∧ |e₀ n x| ≤ E n) :
    TendstoUniformlyOn (fun n x => θ n x * r n x - θ n x) (fun _ => 0) atTop S ∧
    TendstoUniformlyOn (fun n x => r n x * (11 - 10 * (θ n x * r n x) + 11 * e n x) -
      (11 - 10 * θ n x + 11 * e₀ n x)) (fun _ => 0) atTop S := by
  constructor
  · rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [hData, (Metric.tendstoUniformlyOn_iff.mp hr) (ε / 2) (by positivity)]
      with n hData hn x hx
    have hθ₀ := (hData x hx).2.1.1
    have hθ₁ := (hData x hx).2.1.2
    have hRadius : |r n x - 1| < ε / 2 := by
      simpa only [Real.dist_eq, abs_sub_comm] using hn x hx
    rw [dist_comm, Real.dist_eq, sub_zero, show θ n x * r n x - θ n x = θ n x * (r n x - 1) by ring,
      abs_mul, abs_of_nonneg hθ₀]
    calc
      _ ≤ (3 / 2 : ℝ) * |r n x - 1| := mul_le_mul_of_nonneg_right hθ₁ (abs_nonneg _)
      _ < _ := by linarith only [hRadius, hε]
  · rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have hδ : 0 < ε / 100 := by positivity
    filter_upwards [hData, (Metric.tendstoUniformlyOn_iff.mp hr) (ε / 100) hδ,
      (Metric.tendsto_nhds.mp hE) (ε / 100) hδ] with n hData hn hEn x hx
    have hRadius : |r n x - 1| < ε / 100 := by
      simpa only [Real.dist_eq, abs_sub_comm] using hn x hx
    have hSmall : E n < ε / 100 := (le_abs_self _).trans_lt (by simpa only [Real.dist_eq, sub_zero] using hEn)
    obtain ⟨hR, hθ, hEr, hEc⟩ := hData x hx
    rw [dist_comm, Real.dist_eq, sub_zero]
    exact (reaction_coefficient_sub_center_le hR hθ hEr hEc).trans_lt (by linarith only [hRadius, hSmall, hε])

end DropFormation.Manuscript.AppE.Lemma01PairCoefficientLimit
