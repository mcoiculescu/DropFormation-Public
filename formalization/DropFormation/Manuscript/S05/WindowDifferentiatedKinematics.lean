import DropFormation.Manuscript.AppF.Lemma05MixedTime
import DropFormation.Manuscript.S05.WindowCentralForcing

/-!
# Time differentiation of the ninth graph jet

The mixed derivative identity applies to the actual framed graph
velocity and replacement remainder. Its spatial derivative is the
order-nine equation used in the dilation step.
-/

namespace DropFormation.Manuscript.S05.WindowDifferentiatedKinematics

open Set
open scoped ContDiff
open AppC.Lemma06Kinematics AppF AppF.Lemma05MixedTime
open WindowCentralForcing

/-- Differentiating the spatial jets of the kinematic equation gives the
time derivative of the actual ninth graph jet on the same time interval. -/
theorem hasDerivWithinAt_ninth_of_kinematic {J : Set ℝ} (hJ : OrdConnected J)
    {h rem : ℝ → ℝ → ℝ} {u : ℝ → Cartesian → Cartesian} {e : ℝ → ℝ}
    (hGraph : JointSpatialJets 9 (fun r : J => h r))
    (hRhs : JointSpatialJets 9 (fun (r : J) x => framedGraphVelocity (h r) (u r) (e r) x + rem r x))
    (hEquation : ∀ r ∈ J, ∀ x, HasDerivWithinAt (fun q => h q x)
      (framedGraphVelocity (h r) (u r) (e r) x + rem r x) J r)
    {r : ℝ} (hr : r ∈ J) {z : ℝ} {linearized frozen shapeRem : ℝ → ℝ}
    (hh : ContDiffAt ℝ 10 (h r) z) (hV : ContDiffAt ℝ 9 (reducedGraphVelocity (h r) (u r)) z)
    (hβ : ContDiffAt ℝ 9 (framePrimitive (h r) (u r) (e r)) z)
    (hRem : ContDiffAt ℝ 9 (rem r) z)
    (hShape : iteratedDeriv 9 (reducedGraphVelocity (h r) (u r)) z = linearized z + shapeRem z) :
    HasDerivWithinAt (fun q => iteratedDeriv 9 (h q) z)
      (frozen z - e r * z * deriv (iteratedDeriv 9 (h r)) z - 9 * e r * iteratedDeriv 9 (h r) z +
        orderNineForcing (h r) (u r) (e r) linearized frozen shapeRem (rem r) z) J r := by
  have hMixed := hasDerivWithinAt_iteratedDeriv_of_timeDerivative hJ hGraph hRhs hEquation ⟨r, hr⟩ z
  exact hMixed.congr_deriv (iteratedDeriv_nine_graph_eq hh hV hβ hRem hShape)

end DropFormation.Manuscript.S05.WindowDifferentiatedKinematics
