import DropFormation.Manuscript.AppC.Prop01GraphStress
import DropFormation.Manuscript.AppC.Prop01GraphWeakPullback

/-!
# Weak stress under the radial graph map

The transformed pairing depends on the weak gradients of the velocity and
of the test. In the cylinder coordinates both gradients are represented by
the ordinary pullback from `Prop01GraphWeakPullback`.
-/

namespace DropFormation.Manuscript.AppC.Prop01GraphWeakStress

open ContinuousLinearMap MeasureTheory Set
open Prop01GraphChange Prop01GraphStress Prop01GraphWeakPullback
open AppA.Lemma01Piola
open scoped ContDiff

noncomputable section

/-- The transformed reference stress evaluated on a reference weak gradient. -/
def stressOfWeakGradient (R : ℝ) (h : ℝ → ℝ) (D : Cartesian → Cartesian →L[ℝ] Cartesian)
    (Q : Cartesian → ℝ) (x : Cartesian) : Cartesian →L[ℝ] Cartesian :=
  (h (x 2) / R) ^ 2 • (stress 1 (Q x)
    ((D x).comp (inverseDifferential R h x))).comp (inverseDifferential R h x).adjoint

theorem pulledWeakStress_eq_stressOfWeakGradient (R : ℝ) (h : ℝ → ℝ)
    (V : Cartesian → Cartesian) (Q : Cartesian → ℝ) (x : Cartesian) :
    pulledWeakStress R h V Q x = stressOfWeakGradient R h (fderiv ℝ V) Q x := rfl

private theorem pulledWeakDerivative_comp_inverse {R : ℝ} (hR : 0 < R) {h : ℝ → ℝ}
    (hc : Continuous h) (hh : ∀ z, 0 < h z) (D : Cartesian → Cartesian →L[ℝ] Cartesian)
    (x : Cartesian) :
    (pulledWeakDerivative hR hc hh D x).comp (inverseDifferential R h x) =
      D (graphChart hR hc hh x) := by
  rw [pulledWeakDerivative, comp_assoc, differential_comp_inverse hR.ne' (hh (x 2)).ne', comp_id]

/-- Once the two physical weak derivatives are given, their weak stress pairing is exactly the
fixed-cylinder pairing. This change of variables also applies to arbitrary measurable cuts. -/
theorem integral_weakStress_pullback {R : ℝ} (hR : 0 < R) {h : ℝ → ℝ} (hc : ContDiff ℝ 1 h)
    (hh : ∀ z, 0 < h z) {U : Set Cartesian} (hU : MeasurableSet U)
    (D E : Cartesian → Cartesian →L[ℝ] Cartesian) (p : Cartesian → ℝ) :
    let Θ := graphChart hR hc.continuous hh
    (∫ y in Θ '' U, AppC.Lemma02Stress.frobeniusPairing (stress 1 (p y) (D y)) (E y)) =
      ∫ x in U, AppC.Lemma02Stress.frobeniusPairing
        (stressOfWeakGradient R h (pulledWeakDerivative hR hc.continuous hh D) (p ∘ Θ) x)
        (pulledWeakDerivative hR hc.continuous hh E x) := by
  dsimp only
  rw [integral_graphChart hR hc hh hU]
  apply setIntegral_congr_fun hU
  intro x _
  dsimp only
  simp only [stressOfWeakGradient, frobenius_smul, frobenius_comp_adjoint,
    pulledWeakDerivative_comp_inverse, Function.comp_apply]

end

end DropFormation.Manuscript.AppC.Prop01GraphWeakStress
