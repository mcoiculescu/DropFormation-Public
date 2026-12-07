import DropFormation.Manuscript.S04.Prop02ForcingCoordinates

/-!
# Continuity of the centre scalars in Lemma F.5

The exact first derivative of the divided difference gives the time
continuity of both Taylor coefficients of the forcing times inverse slope.
-/

namespace DropFormation.Manuscript.AppF.Lemma05ModulationTime

open scoped ContDiff
open DropFormation.Manuscript.S04.Prop02ForcingCoordinates

theorem continuous_centerError_tensionQuotient {T : Type*} [TopologicalSpace T]
    {E : T → ℝ → ℝ} {center tension mass : T → ℝ} {qInfinity : ℝ}
    (hE : Continuous (fun p : T × ℝ => E p.1 p.2)) (hCenter : Continuous center)
    (hTension : Continuous tension) (hMass : Continuous mass) (hPositive : ∀ t, 0 < mass t) :
    Continuous (fun t => E t (center t)) ∧
      Continuous (fun t => (tension t - E t (center t)) / mass t - qInfinity) := by
  have hEc := hE.comp (continuous_id.prodMk hCenter)
  exact ⟨hEc, ((hTension.sub hEc).div hMass (fun t => (hPositive t).ne')).sub continuous_const⟩

/-- Time continuity of the physical forcing and inverse-chart jets implies
time continuity of the exact scalars `M₀` and `M₁`. -/
theorem continuous_modulationJets {T : Type*} [TopologicalSpace T] {δ : ℝ} (hδ : 2 < δ)
    {U S : T → ℝ → ℝ} (hU : ∀ t, ContDiffAt ℝ 2 (U t) 0) (hS : ∀ t, ContDiffAt ℝ 2 (S t) 0)
    (hU₁ : Continuous (fun t => deriv (U t) 0)) (hU₂ : Continuous (fun t => deriv (deriv (U t)) 0))
    (hS₁ : Continuous (fun t => deriv (S t) 0)) (hS₂ : Continuous (fun t => deriv (deriv (S t)) 0)) :
    Continuous (fun t => signedForcing δ hδ (U t) 0 * deriv (S t) 0) ∧
      Continuous (fun t => deriv (fun y => signedForcing δ hδ (U t) y * deriv (S t) y) 0) := by
  let φ := forcingFactor δ hδ
  have hPhi : HasDerivAt φ (deriv φ 0) 0 := (forcingFactor_differentiableAt δ hδ 0).hasDerivAt
  have hFirst : (fun t => signedForcing δ hδ (U t) 0 * deriv (S t) 0) =
      fun t => (φ 0 * deriv (U t) 0) * deriv (S t) 0 := by
    funext t
    simp only [signedForcing, dslope_same, φ]
  have hSecond : (fun t => deriv (fun y => signedForcing δ hδ (U t) y * deriv (S t) y) 0) =
      fun t => (deriv φ 0 * deriv (U t) 0 + φ 0 * (deriv (deriv (U t)) 0 / 2)) * deriv (S t) 0 +
        (φ 0 * deriv (U t) 0) * deriv (deriv (S t)) 0 := by
    funext t
    have hD : ContDiffAt ℝ 1 (deriv (S t)) 0 := (hS t).derivWithin (by norm_num)
    have h := (hPhi.mul (hasDerivAt_dslope_zero (hU t))).mul
      (hD.differentiableAt (by norm_num)).hasDerivAt
    change deriv ((φ * dslope (U t) 0) * deriv (S t)) 0 = _
    simpa only [Pi.mul_apply, dslope_same] using h.deriv
  rw [hFirst, hSecond]
  exact ⟨(hU₁.const_mul (φ 0)).mul hS₁,
    (((hU₁.const_mul (deriv φ 0)).add ((hU₂.div_const 2).const_mul (φ 0))).mul hS₁).add
      ((hU₁.const_mul (φ 0)).mul hS₂)⟩

end DropFormation.Manuscript.AppF.Lemma05ModulationTime
