import DropFormation.Manuscript.AppC.Lemma05TimeConvolution
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Differentiating the time-dependent Fourier multiplier in Lemma C.5

The phase is integrated in time before exponentiation. The uniform
first frequency derivative permits differentiation under the integral
with measurable time dependence.
-/

namespace DropFormation.Manuscript.AppC.Lemma05TimeMultiplier

open Filter MeasureTheory Set
open scoped Topology
open Lemma05TimeConvolution

noncomputable section

/-- Time-integrated frequency symbol. The time measure is restricted to the
backward interval when constructing the window propagator. -/
def integratedSymbol (μ : Measure ℝ) (a : ℝ → ℝ → ℂ) (k : ℝ) : ℂ :=
  ∫ r, a r k ∂μ

/-- The scalar Fourier multiplier of the time-dependent propagator. -/
def timeMultiplier (μ : Measure ℝ) (a : ℝ → ℝ → ℂ) (k : ℝ) : ℂ :=
  Complex.exp (integratedSymbol μ a k)

/-- Integrating the frequency derivative is justified by its uniform envelope. -/
theorem integratedSymbol_hasDerivAt {μ : Measure ℝ} [IsFiniteMeasure μ]
    {a a' : ℝ → ℝ → ℂ} {D : ℝ}
    (hMeas : ∀ k, AEStronglyMeasurable (fun r => a r k) μ)
    (hIntBound : ∀ k, ∃ B, ∀ᵐ r ∂μ, ‖a r k‖ ≤ B)
    (hDerivMeas : ∀ k, AEStronglyMeasurable (fun r => a' r k) μ)
    (hDeriv : ∀ᵐ r ∂μ, ∀ k, HasDerivAt (a r) (a' r k) k)
    (hD : ∀ᵐ r ∂μ, ∀ k, ‖a' r k‖ ≤ D) (k : ℝ) :
    Integrable (fun r => a r k) μ ∧
    HasDerivAt (integratedSymbol μ a) (∫ r, a' r k ∂μ) k := by
  obtain ⟨B, hB⟩ := hIntBound k
  have hInt : Integrable (fun r => a r k) μ :=
    (integrable_const B).mono' (hMeas k) hB
  refine ⟨hInt, ?_⟩
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun k r => a r k) (F' := fun k r => a' r k)
    (s := univ) (bound := fun _ => D) univ_mem
    (Eventually.of_forall hMeas) hInt (hDerivMeas k)
    (hD.mono fun r hr k _ => hr k) (integrable_const D)
    (hDeriv.mono fun r hr k _ => hr k)).2

/-- The uniform order-one damping gives the exponential envelope on a time
measure of mass at most one. -/
theorem norm_timeMultiplier_le {μ : Measure ℝ} [IsFiniteMeasure μ] {a : ℝ → ℝ → ℂ}
    {A c k N : ℝ} (hA : 0 ≤ A) (hc : 0 ≤ c) (hNk : N ≤ |k|)
    (hμ : μ.real univ ≤ 1) (hInt : Integrable (fun r => a r k) μ)
    (hRe : ∀ᵐ r ∂μ, (a r k).re ≤ A - c * |k|) :
    ‖timeMultiplier μ a k‖ ≤ Real.exp A * Real.exp (-(c * N * μ.real univ)) := by
  have hIntegrated : (integratedSymbol μ a k).re ≤ (A - c * |k|) * μ.real univ := by
    change RCLike.re (∫ r, a r k ∂μ) ≤ _
    rw [← integral_re hInt]
    have h := integral_mono_ae hInt.re (integrable_const (A - c * |k|)) hRe
    simpa only [integral_const, smul_eq_mul, mul_comm] using h
  rw [timeMultiplier, Complex.norm_exp, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  calc
    _ ≤ (A - c * |k|) * μ.real univ := hIntegrated
    _ ≤ (A - c * N) * μ.real univ :=
      mul_le_mul_of_nonneg_right (sub_le_sub_left (mul_le_mul_of_nonneg_left hNk hc) _)
        measureReal_nonneg
    _ = A * μ.real univ - c * N * μ.real univ := by ring
    _ ≤ A + -(c * N * μ.real univ) := by
      rw [← sub_eq_add_neg]
      exact sub_le_sub_right (mul_le_of_le_one_right hA hμ) _

/-- Control the multiplier and its first frequency derivative on an annulus. -/
theorem norm_timeMultiplier_add_weighted_deriv_le {μ : Measure ℝ} [IsFiniteMeasure μ]
    {a : ℝ → ℝ → ℂ} {d : ℝ → ℂ} {A c k N D : ℝ} (hA : 0 ≤ A) (hc : 0 ≤ c)
    (hN : 0 ≤ N) (hNk : N ≤ |k|) (hμ : μ.real univ ≤ 1)
    (hInt : Integrable (fun r => a r k) μ)
    (hRe : ∀ᵐ r ∂μ, (a r k).re ≤ A - c * |k|)
    (hd : HasDerivAt (integratedSymbol μ a) (∫ r, d r ∂μ) k)
    (hD : ∀ᵐ r ∂μ, ‖d r‖ ≤ D) :
    ‖timeMultiplier μ a k‖ + N * ‖deriv (timeMultiplier μ a) k‖ ≤
      (Real.exp A * max 1 D) * annularTimeWeight c N (μ.real univ) := by
  let L := μ.real univ
  let M := timeMultiplier μ a k
  have hM : ‖M‖ ≤ Real.exp A * Real.exp (-(c * N * L)) :=
    norm_timeMultiplier_le hA hc hNk hμ hInt hRe
  have hDiff : deriv (timeMultiplier μ a) k = M * (∫ r, d r ∂μ) := hd.cexp.deriv
  have hBound : ‖∫ r, d r ∂μ‖ ≤ D * L := norm_integral_le_of_norm_le_const hD
  have hMax : 0 ≤ max 1 D := zero_le_one.trans (le_max_left _ _)
  have hNL₀ : 0 ≤ N * L := mul_nonneg hN measureReal_nonneg
  have hW : 1 + N * ‖∫ r, d r ∂μ‖ ≤ max 1 D * (1 + N * L) := by
    calc
      _ ≤ 1 + N * (D * L) := add_le_add_right (mul_le_mul_of_nonneg_left hBound hN) _
      _ = 1 + D * (N * L) := by ring
      _ ≤ max 1 D + max 1 D * (N * L) :=
        add_le_add (le_max_left _ _) (mul_le_mul_of_nonneg_right (le_max_right _ _) hNL₀)
      _ = _ := by ring
  have hNL : 0 ≤ 1 + N * L := by
    exact add_nonneg zero_le_one hNL₀
  change ‖M‖ + N * ‖deriv (timeMultiplier μ a) k‖ ≤ _
  rw [hDiff, norm_mul]
  calc
    _ = (1 + N * ‖∫ r, d r ∂μ‖) * ‖M‖ := by ring
    _ ≤ (max 1 D * (1 + N * L)) * ‖M‖ := mul_le_mul_of_nonneg_right hW (norm_nonneg _)
    _ ≤ (max 1 D * (1 + N * L)) * (Real.exp A * Real.exp (-(c * N * L))) :=
      mul_le_mul_of_nonneg_left hM (mul_nonneg hMax hNL)
    _ = _ := by unfold annularTimeWeight; dsimp only [L]; ring

end

end DropFormation.Manuscript.AppC.Lemma05TimeMultiplier
