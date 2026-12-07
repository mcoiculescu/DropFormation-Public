import DropFormation.Manuscript.AppC.Lemma04DyadicMultiplier
import DropFormation.Manuscript.AppD.Lemma01FrequencyTestInjective
import DropFormation.Manuscript.AppE.Lemma01PairFrozenRealization
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Algebra.Order.ToIntervalMod

/-!
# Pointwise agreement of the frozen closure and the symmetric kernel

The distributional symbol of the physical closure and the kernel symbol
give the same compact-frequency pairings. Continuity identifies their
representatives at the two actual Eulerian coordinates.
-/

namespace DropFormation.Manuscript.AppE.Lemma01PairFrozenAgreement

open Filter MeasureTheory Set
open scoped ENNReal FourierTransform SchwartzMap TemperedDistribution
open AppC.Lemma04DyadicMultiplier AppD.Lemma01Convolution AppD.Lemma01FrequencyTestInjective
open AppD.Lemma01FrequencyBounds
open Lemma01PairKernelWeakTest Lemma01PairFrozenRealization

noncomputable section

/-- A bounded continuous representative of the frozen closure with its
physical angular symbol is the symmetric kernel on that history slice. -/
theorem eq_frozenConvolution_of_distribution {θ B M : ℝ} {f f₁ f₂ F : ℝ → ℂ}
    {fClass FClass : LInf} (hθ : θ ∈ Icc (0 : ℝ) (3 / 2))
    (hB : 0 ≤ B) (hM : 0 ≤ M)
    (hf₁ : ∀ x, HasDerivAt f (f₁ x) x) (hf₂ : ∀ x, HasDerivAt f₁ (f₂ x) x)
    (hf₂c : Continuous f₂) (hfB : ∀ x, ‖f x‖ ≤ B) (hfM : ∀ x, ‖f₂ x‖ ≤ M)
    (hF : Continuous F) (hfClass : f =ᵐ[volume] (fClass : ℝ → ℂ))
    (hFClass : F =ᵐ[volume] (FClass : ℝ → ℂ))
    (hGrowth : (fun ξ : ℝ => -(extendedCylinderPsi θ (2 * Real.pi * ξ) : ℂ)).HasTemperateGrowth)
    (hSymbol : Lp.toTemperedDistribution FClass =
      lineMultiplier (fun ξ : ℝ => -(extendedCylinderPsi θ (2 * Real.pi * ξ) : ℂ))
        (Lp.toTemperedDistribution fClass)) : F = frozenConvolution θ 1 f := by
  let K := frozenConvolution θ 1 f
  let m (ξ : ℝ) := -(extendedCylinderPsi θ (2 * Real.pi * ξ) : ℂ)
  obtain ⟨C, _, hKc, hKb⟩ := exists_bound_continuous_frozenConvolution (r := (1 : ℝ)) hθ hB hM hf₁ hf₂ hfB hfM
  have hKM : MemLp K ∞ volume :=
    memLp_top_of_bound hKc.aestronglyMeasurable C (Eventually.of_forall hKb)
  let KClass := hKM.toLp K
  have hKClass : K =ᵐ[volume] (KClass : ℝ → ℂ) := hKM.coeFn_toLp.symm
  have hSame : FClass = KClass := by
    apply eq_of_compact_frequency_tests
    intro φ _
    let Φ := SchwartzMap.smulLeftCLM ℂ m φ
    have hPair : (∫ x, FClass x * (𝓕 (φ : ℝ → ℂ)) x) =
        ∫ x, fClass x * (𝓕 (Φ : ℝ → ℂ)) x := by
      have hEval := congrArg (fun U : 𝓢'(ℝ, ℂ) => U (𝓕 φ)) hSymbol
      simpa only [lineMultiplier, TemperedDistribution.fourierInv_apply,
        TemperedDistribution.smulLeftCLM_apply_apply, TemperedDistribution.fourier_apply,
        FourierTransform.fourierInv_fourier_eq, Lp.toTemperedDistribution_apply,
        SchwartzMap.fourier_coe, smul_eq_mul, mul_comm, m, Φ] using hEval
    have hΦ : (Φ : ℝ → ℂ) = -(fun ξ : ℝ => (extendedCylinderPsi θ (2 * Real.pi * ξ) : ℂ) * φ ξ) := by
      funext ξ
      change SchwartzMap.smulLeftCLM ℂ m φ ξ = _
      rw [SchwartzMap.smulLeftCLM_apply_apply hGrowth]
      simp only [Pi.neg_apply, smul_eq_mul, neg_mul]
    have hKernel (x : ℝ) : (𝓕 (Φ : ℝ → ℂ)) x = frozenConvolution θ 1 (𝓕 (φ : ℝ → ℂ)) x := by
      rw [hΦ]
      have hNeg : 𝓕 (-(fun ξ : ℝ => (extendedCylinderPsi θ (2 * Real.pi * ξ) : ℂ) * φ ξ)) x =
          -𝓕 (fun ξ : ℝ => (extendedCylinderPsi θ (2 * Real.pi * ξ) : ℂ) * φ ξ) x := by
        rw [Real.fourier_eq', Real.fourier_eq', ← integral_neg]
        exact integral_congr_ae (Eventually.of_forall fun ξ => by simp only [Pi.neg_apply, smul_neg])
      rw [hNeg]
      simpa only [mul_one] using (frozenConvolution_fourierTest hθ 1 x φ).2.symm
    have hTest := integral_frozenConvolution_comm_schwartz (r := (1 : ℝ))
      hθ hB hM hf₁ hf₂ hf₂c hfB hfM (𝓕 φ)
    calc
      _ = ∫ x, fClass x * (𝓕 (Φ : ℝ → ℂ)) x := hPair
      _ = ∫ x, f x * frozenConvolution θ 1 (𝓕 (φ : ℝ → ℂ)) x := by
        apply integral_congr_ae
        filter_upwards [hfClass] with x hx
        rw [hx, hKernel x]
      _ = ∫ x, K x * (𝓕 (φ : ℝ → ℂ)) x := by
        simpa only [K, SchwartzMap.fourier_coe] using hTest.symm
      _ = _ := integral_congr_ae (hKClass.mono fun x hx => congrArg (· * (𝓕 (φ : ℝ → ℂ)) x) hx)
  refine (Continuous.ae_eq_iff_eq volume hF hKc).mp (hFClass.trans ?_)
  rw [hSame]
  exact hKClass.symm

private theorem derivative_periodic {T : ℝ} {f f' : ℝ → ℂ}
    (hPer : Function.Periodic f T) (hD : ∀ x, HasDerivAt f (f' x) x) : Function.Periodic f' T := by
  intro x
  have hShift : HasDerivAt (fun y => f (y + T)) (f' (x + T)) x := by
    simpa only [Function.comp_def, one_smul] using (hD (x + T)).scomp x ((hasDerivAt_id' x).add_const T)
  rw [show (fun y => f (y + T)) = f from funext hPer] at hShift
  exact hShift.deriv.symm.trans (hD x).deriv

private theorem exists_bound_periodic_continuous {T : ℝ} {f : ℝ → ℂ}
    (hT : 0 < T) (hPer : Function.Periodic f T) (hf : Continuous f) :
    ∃ B ≥ 0, ∀ x, ‖f x‖ ≤ B := by
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn hf.continuousOn
  refine ⟨max B 0, le_max_right _ _, fun x => ?_⟩
  let y := toIcoMod hT 0 x
  let k := toIcoDiv hT 0 x
  have hRep : y + k • T = x := toIcoMod_add_toIcoDiv_zsmul hT _ _
  have hEq : f x = f y := hRep ▸ hPer.zsmul k y
  have hy : y ∈ Icc 0 T := Ico_subset_Icc_self (toIcoMod_mem_Ico' hT x)
  rw [hEq]
  exact (hB y hy).trans (le_max_left _ _)

/-- At a fixed smooth time the periodic jet and its spatial derivatives
are bounded on the lift. Thus the distributional identity in Lemma D.2
gives the actual pointwise symmetric kernel in Lemma E.1. -/
theorem eq_frozenConvolution_of_periodic_distribution {θ T : ℝ} {f f₁ f₂ F : ℝ → ℂ}
    {fClass FClass : LInf} (hθ : θ ∈ Icc (0 : ℝ) (3 / 2)) (hT : 0 < T)
    (hPer : Function.Periodic f T)
    (hf₁ : ∀ x, HasDerivAt f (f₁ x) x) (hf₂ : ∀ x, HasDerivAt f₁ (f₂ x) x) (hf₂c : Continuous f₂)
    (hF : Continuous F) (hfClass : f =ᵐ[volume] (fClass : ℝ → ℂ))
    (hFClass : F =ᵐ[volume] (FClass : ℝ → ℂ))
    (hGrowth : (fun ξ : ℝ => -(extendedCylinderPsi θ (2 * Real.pi * ξ) : ℂ)).HasTemperateGrowth)
    (hSymbol : Lp.toTemperedDistribution FClass =
      lineMultiplier (fun ξ : ℝ => -(extendedCylinderPsi θ (2 * Real.pi * ξ) : ℂ))
        (Lp.toTemperedDistribution fClass)) : F = frozenConvolution θ 1 f := by
  have hf : Continuous f := continuous_iff_continuousAt.mpr fun x => (hf₁ x).continuousAt
  obtain ⟨B, hB, hfB⟩ := exists_bound_periodic_continuous hT hPer hf
  obtain ⟨M, hM, hfM⟩ := exists_bound_periodic_continuous hT
    (derivative_periodic (derivative_periodic hPer hf₁) hf₂) hf₂c
  exact eq_frozenConvolution_of_distribution hθ hB hM hf₁ hf₂ hf₂c hfB hfM hF hfClass hFClass hGrowth hSymbol

end

end DropFormation.Manuscript.AppE.Lemma01PairFrozenAgreement
