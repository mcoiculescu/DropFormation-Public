import DropFormation.Manuscript.AppD.Lemma02TopVariation
import DropFormation.Manuscript.AppD.Lemma01SymbolDerivativeBounds

/-!
# The signed angular symbol of the frozen closure
-/

namespace DropFormation.Manuscript.AppD.Lemma02FrozenSymbol

open MeasureTheory Set
open scoped ENNReal FourierTransform SchwartzMap
open AppC.Lemma04AngularKernelBounds AppC.Lemma04DyadicMultiplier
open AppC.Lemma04OffZeroKernel (cylinderWeighted)
open AppC.Lemma04Strip
open Lemma01FrequencyBounds Lemma02CylinderHolderOperator Lemma02LineProducts Lemma02TopVariation

noncomputable section

/-- The operator `6 A − θ I` has the signed symbol used in D.1, with
the physical angular frequency. -/
theorem frozenClosure_angularSymbol (θ ξ : ℝ) :
    (6 : ℂ) * cylinderAngularSymbol 1 ((θ - 1) / 3) ξ - (θ : ℂ) =
      -(extendedCylinderPsi θ (2 * Real.pi * ξ) : ℂ) := by
  change (6 : ℂ) * cylinderWeighted 1 ((θ - 1) / 3) 0 (2 * Real.pi * ξ) - (θ : ℂ) = _
  generalize 2 * Real.pi * ξ = x
  by_cases hx : x = 0
  · rw [hx, extendedCylinderPsi_zero]
    simp only [cylinderWeighted, pow_zero, one_mul, Complex.ofReal_zero, cylinderMultiplier_zero,
      Complex.ofReal_one, inv_one]
    push_cast
    ring
  simp only [cylinderWeighted, pow_zero, one_mul]
  unfold cylinderMultiplier extendedCylinderPsi
  simp only [Complex.ofReal_one, inv_one, one_mul, extendedOmega_ofReal hx, extendedBe_ofReal hx,
    Complex.ofReal_re]
  push_cast
  ring

theorem frozenClosure_angularSymbol_temperate {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) (3 / 2)) :
    (fun ξ : ℝ => -(extendedCylinderPsi θ (2 * Real.pi * ξ) : ℂ)).HasTemperateGrowth := by
  let m := cylinderAngularSymbol 1 ((θ - 1) / 3)
  have hParam : |(θ - 1) / 3| ≤ 1 := abs_le.mpr ⟨by linarith only [hθ.1], by linarith only [hθ.2]⟩
  have hm : m.HasTemperateGrowth := cylinderAngularSymbol_temperate (by norm_num)
    (show (1 : ℝ) ∈ Icc (1 / 2 : ℝ) 2 by constructor <;> norm_num) hParam
  have hSix := (Function.HasTemperateGrowth.const (6 : ℂ)).smul hm
  have hG : (((6 : ℂ) • m) - (fun _ : ℝ => (θ : ℂ))).HasTemperateGrowth :=
    hSix.sub (Function.HasTemperateGrowth.const _)
  convert hG using 1
  funext ξ
  exact (frozenClosure_angularSymbol θ ξ).symm

private theorem profileLp_sub {k : ℕ} {α : ℝ} (f g : LineHolderProfile k α) :
    profileLp (f - g) = profileLp f - profileLp g := by
  apply Lp.ext
  filter_upwards [profileLp_ae (f - g), profileLp_ae f, profileLp_ae g,
    Lp.coeFn_sub (profileLp f) (profileLp g)] with x hfg hf hg hsub
  have hEval : (f - g).onReal x = f.onReal x - g.onReal x :=
    (LineHolderProfile.eval x).map_sub f g
  simp only [hfg, hEval, hsub, Pi.sub_apply, hf, hg, Complex.ofReal_sub]

private theorem profileLp_toVelocity {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (f : LineHolderProfile 2 α) : profileLp (toVelocityCLM hα₀ hα₁ f) = profileLp f := by
  apply Lp.ext
  filter_upwards [profileLp_ae (toVelocityCLM hα₀ hα₁ f), profileLp_ae f] with x hx hf
  simp only [hx, hf, toVelocityCLM_onReal]

/-- The real norm-bounded realization has precisely the distribution
of the frozen generator used in the scalar evolution. -/
theorem frozenClosure_distribution {α θ : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (hθ : θ ∈ Icc (0 : ℝ) (3 / 2))
    (A : LineHolderProfile 2 α →L[ℝ] LineHolderProfile 1 α)
    (hA : ∀ f, Lp.toTemperedDistribution (profileLp (A f)) =
      lineMultiplier (cylinderAngularSymbol 1 ((θ - 1) / 3)) (Lp.toTemperedDistribution (profileLp f)))
    (f : LineHolderProfile 2 α) :
    Lp.toTemperedDistribution (profileLp (frozenClosure hα₀ hα₁ θ A f)) =
      lineMultiplier (fun ξ : ℝ => -(extendedCylinderPsi θ (2 * Real.pi * ξ) : ℂ))
        (Lp.toTemperedDistribution (profileLp f)) := by
  let m := cylinderAngularSymbol 1 ((θ - 1) / 3)
  let T := Lp.toTemperedDistributionCLM ℂ (volume : Measure ℝ) ∞
  have hParam : |(θ - 1) / 3| ≤ 1 := abs_le.mpr ⟨by linarith only [hθ.1], by linarith only [hθ.2]⟩
  have hm : m.HasTemperateGrowth := cylinderAngularSymbol_temperate (by norm_num)
    (show (1 : ℝ) ∈ Icc (1 / 2 : ℝ) 2 by constructor <;> norm_num) hParam
  have hc : (fun _ : ℝ => (θ : ℂ)).HasTemperateGrowth := Function.HasTemperateGrowth.const _
  have hSix : (((6 : ℂ) • m) : ℝ → ℂ).HasTemperateGrowth :=
    (Function.HasTemperateGrowth.const (6 : ℂ)).smul hm
  have hSym : ((6 : ℂ) • m) - (fun _ : ℝ => (θ : ℂ)) =
      fun ξ => -(extendedCylinderPsi θ (2 * Real.pi * ξ) : ℂ) := by
    funext ξ
    exact frozenClosure_angularSymbol θ ξ
  have hA' : T (profileLp (A f)) = lineMultiplier m (T (profileLp f)) := hA f
  have hInvSub (a b : 𝓢'(ℝ, ℂ)) : 𝓕⁻ (a - b) = 𝓕⁻ a - 𝓕⁻ b := by
    simp only [sub_eq_add_neg, FourierTransform.fourierInv_add, FourierTransform.fourierInv_neg]
  change T (profileLp ((6 : ℝ) • A f - θ • toVelocityCLM hα₀ hα₁ f)) = _
  rw [profileLp_sub, map_sub, profileLp_smul, profileLp_smul, map_smul, map_smul,
    hA', profileLp_toVelocity hα₀ hα₁, ← hSym]
  simp only [Complex.ofReal_ofNat, lineMultiplier, TemperedDistribution.smulLeftCLM_sub hSix hc,
    sub_apply, TemperedDistribution.smulLeftCLM_smul hm,
    smul_apply, TemperedDistribution.smulLeftCLM_const,
    hInvSub, FourierTransform.fourierInv_smul,
    FourierTransform.fourierInv_fourier_eq]
  rfl

end

end DropFormation.Manuscript.AppD.Lemma02FrozenSymbol
