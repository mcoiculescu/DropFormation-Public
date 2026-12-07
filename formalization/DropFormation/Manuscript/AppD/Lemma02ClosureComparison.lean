import DropFormation.Manuscript.AppD.Lemma02FrameLocalization
import DropFormation.Manuscript.AppD.Lemma02TranslationEquivariance

/-!
# Applying the velocity comparison to the fixed-force closure

The localized velocity field determines the shape closure. The wall
remainder and the axial section-mean difference determine the error.
-/

namespace DropFormation.Manuscript.AppD.Lemma02ClosureComparison

open MeasureTheory Set
open AppB.Lemma01MeanSubtraction (axialUnit)
open AppC.Lemma06Cutoff AppC.Lemma06Kinematics AppC.Lemma06MovingFrame
open AppC.Prop01GraphBoundary (stretchGradient)
open AppC.Prop01Perturbation (perturbationRadius)
open AppC.Prop01RemoteGraphVelocity
open S06.Prop01ClosureJets (JetBounds)
open Lemma02FrameLocalization Lemma02FixedForceClosure Lemma02TranslationEquivariance

noncomputable section

/-- The bounded sixth jet gives the `C^{5+α}` geometry required by C.6
on the enlarged localization interval. -/
theorem geometry_jetBounds_of_six_jets {K : Set ℝ} {α A : ℝ} {h : ℝ → ℝ}
    (hK : Convex ℝ K) (hA : 0 ≤ A) (hα : α ∈ Icc (0 : ℝ) 1)
    (hs : ∀ x ∈ K, ContDiffAt ℝ 6 h x)
    (hJet : ∀ j ≤ 6, ∀ x ∈ K, |iteratedDeriv j h x| ≤ A) :
    JetBounds K 5 α (2 * (2 * A)) h := by
  have hDouble : A ≤ 2 * A := by linarith only [hA]
  refine jetBounds_of_top_increment hK (by positivity) hα
    (fun x hx => (hs x hx).of_le (by norm_num))
    (fun j hj x hx => (hJet j (by omega) x hx).trans hDouble) ?_
  intro x hx y hy
  by_cases hNear : |y - x| ≤ 1
  · have hd (z : ℝ) (hz : z ∈ K) : HasDerivWithinAt (iteratedDeriv 5 h) (iteratedDeriv 6 h z) K z :=
      (S06.Prop01ClosureJets.hasDerivAt_jet (j := 5) (hs z hz) (by decide)).hasDerivWithinAt
    have hLip := hK.norm_image_sub_le_of_norm_hasDerivWithin_le hd
      (fun z hz => by simpa only [Real.norm_eq_abs] using hJet 6 le_rfl z hz) hx hy
    simp only [Real.norm_eq_abs] at hLip
    refine hLip.trans ((mul_le_mul_of_nonneg_left
      (Real.self_le_rpow_of_le_one (abs_nonneg _) hNear hα.2) hA).trans ?_)
    exact mul_le_mul_of_nonneg_right hDouble (Real.rpow_nonneg (abs_nonneg _) _)
  · have hPower := Real.one_le_rpow (le_of_lt (lt_of_not_ge hNear)) hα.1
    calc
      _ ≤ |iteratedDeriv 5 h y| + |iteratedDeriv 5 h x| := abs_sub _ _
      _ ≤ 2 * A := by linarith only [hJet 5 (by decide) x hx, hJet 5 (by decide) y hy]
      _ ≤ _ := le_mul_of_one_le_right (by positivity) hPower

/-- The two C.6 error fields yield the residual of the actual shape closure
and its fourth-order Hölder bound on the common graph. -/
theorem closure_localization_residual {α M θ u A L : ℝ} {K : Set ℝ} {e h : ℝ → ℝ}
    {v vSharp : Cartesian → Cartesian} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (V : WindowPerturbation α M → LineHolderProfile 1 α) {w : WindowPerturbation α M}
    (hM : 0 < M) (hK : ∀ x ∈ K, |x| < M / 2) (hw : ‖w‖ < 1 / 48)
    (hRadius : windowGraph 1 w = localizedRadius M h)
    (hVelocity : ∀ x ∈ K,
      (V w).onReal x = reducedGraphVelocity (localizedRadius M h) vSharp x)
    (he : ∀ x ∈ K, e x = θ / h x - 1 + 6 * reducedGraphVelocity h v x)
    (hv : ∀ x ∈ K,
      IntervalIntegrable (fun r => r * v (meridianPoint r x) 2) volume 0 (h x))
    (hvSharp : ∀ x ∈ K,
      IntervalIntegrable (fun r => r * vSharp (meridianPoint r x) 2) volume 0 (h x))
    (hJet : JetBounds K 5 α L h)
    (hWall : JetBounds K 4 α A (kinematicRemainder h v vSharp))
    (hMean : JetBounds K 4 α A (sectionAxialMean h (fun p => v p - vSharp p)))
    (hError : 6 * (A + 32 * L * A) ≤ u ^ (7 : ℕ)) :
    let residual := fun x => 6 * (kinematicRemainder h v vSharp x +
      deriv h x * sectionAxialMean h (fun p => v p - vSharp p) x)
    EqOn (fun x => e x - (closureShape hα₀ hα₁ θ V w).onReal x) residual K ∧
      JetBounds K 4 α (u ^ (7 : ℕ)) residual := by
  intro residual
  refine ⟨?_, (localization_error_jetBounds hJet hWall hMean).mono hError⟩
  intro x hx
  have hG : (closureShape hα₀ hα₁ θ V w).onReal x = localizedClosure M θ h vSharp x := by
    simp only [closureShape_onReal hα₀ hα₁ θ V hw, hRadius, hVelocity x hx, localizedClosure]
  have hE : e x = localizedClosure M θ h vSharp x + residual x :=
    closure_eq_localized_add hM (hK x hx) (hv x hx) (hvSharp x hx) (he x hx)
  change e x - (closureShape hα₀ hα₁ θ V w).onReal x = residual x
  rw [hE, hG, add_sub_cancel_left]

/-- On the analytic ball, the graph-velocity family represents the reduced
trace of its Stokes disturbance and the prescribed stretching field. -/
theorem graphVelocityFamily_eq_comparisonVelocity {α c₀ M θ : ℝ}
    (family : GraphVelocityFamily α c₀) {w : WindowPerturbation α M} {h : ℝ → ℝ}
    (hw : ‖w‖ < perturbationRadius c₀ M)
    (hRadius : windowGraph 1 w = localizedRadius M h) :
    let vSharp := fun p => stretchGradient ((θ - 1) / 3) p + family.disturbance M 1 θ w p
    (family.velocity M 1 θ w).onReal = reducedGraphVelocity (localizedRadius M h) vSharp := by
  simpa only [graphVelocityAtFixedForce, hRadius, one_pow, mul_one] using
    family.velocity_onReal M 1 θ w hw

/-- The same family represents the localized solution in the common axial
gauge used for the two C.6 error fields. -/
theorem graphVelocityFamily_eq_normalizedComparisonVelocity {α c₀ M θ c x : ℝ}
    (family : GraphVelocityFamily α c₀) {w : WindowPerturbation α M} {h : ℝ → ℝ}
    (hw : ‖w‖ < perturbationRadius c₀ M)
    (hRadius : windowGraph 1 w = localizedRadius M h) (hR : localizedRadius M h x ≠ 0) :
    let vSharp := fun p => stretchGradient ((θ - 1) / 3) p + family.disturbance M 1 θ w p
    IntervalIntegrable (fun r => r * vSharp (meridianPoint r x) 2) volume 0 (localizedRadius M h x) →
    (family.velocity M 1 θ w).onReal x =
      reducedGraphVelocity (localizedRadius M h) (fun p => vSharp p + c • axialUnit) x := by
  intro vSharp hInt
  exact (congrFun (graphVelocityFamily_eq_comparisonVelocity family hw hRadius) x).trans
    (reducedGraphVelocity_addAxialConstant hR hInt).symm

end

end DropFormation.Manuscript.AppD.Lemma02ClosureComparison
