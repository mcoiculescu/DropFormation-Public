import DropFormation.Manuscript.AppF.Lemma05TaylorTime
import DropFormation.Manuscript.AppF.Lemma05ChartQuotient
import DropFormation.Manuscript.AppF.Lemma05SpatialJets

/-!
# Time continuity of the signed chart in Lemma F.5

The manuscript's Taylor factor for the squared height coordinate has
continuous spatial jets. Its positivity on the neck permits the square
root in the signed chart formula, including at the moving minimum.
-/

namespace DropFormation.Manuscript.AppF.Lemma05ChartTime

open Set Similarity
open scoped ContDiff
open DropFormation.Manuscript.AppF.Lemma05SpatialJets
open DropFormation.Manuscript.AppF.Lemma05TaylorTime
open DropFormation.Manuscript.AppF.Lemma05ChartQuotient
open DropFormation.Manuscript.AppF.Lemma06ChartLimit (signedChart)

/-- The signed chart has continuous spatial derivatives through order
four on the whole neck, including the moving critical label. -/
theorem signedChart_continuousSpatialJetsOn {T : Type*}
    [TopologicalSpace T]
    {δ : ℝ} (hδ : 2 < δ) {X : T → ℝ → ℝ} {center : T → ℝ} {D : Set (T × ℝ)}
    (hCenter : Continuous center) (hX : JointSpatialJets 6 X) (hHeight : ∀ t s, 1 ≤ X t s)
    (hMin : ∀ t, X t (center t) = 1) (hCritical : ∀ t, deriv (X t) (center t) = 0)
    (hCurvature : ∀ t, 0 < deriv (deriv (X t)) (center t))
    (hAbove : ∀ p ∈ D, p.2 ≠ center p.1 → 1 < X p.1 p.2) :
    ContinuousSpatialJetsOn 4 (fun t s => signedChart δ (center t) (X t s) s) D := by
  let c := 2 * δ - 1
  let P (t : T) := chartSquare δ (X t)
  let Q (t : T) := chartSquareTaylorFactor δ (X t) (center t)
  have hXC : JointSpatialJets 6 (fun t s => X t s + c) :=
    hX.add (.constant_in_space continuous_const)
  have hBase (t : T) (s : ℝ) : 0 < X t s + c := by
    have h := hHeight t s
    dsimp [c]
    linarith
  have hXSubtract : JointSpatialJets 6 (fun t s => X t s - 1) := by
    simpa only [sub_eq_add_neg] using
      hX.add (.constant_in_space (continuous_const (y := (-1 : ℝ))))
  have hP : JointSpatialJets 6 P := hXSubtract.mul (hXC.rpow_const hBase c)
  have hP₂ : JointSpatialJets 4 (fun t => deriv (deriv (P t))) := hP.deriv.deriv
  have hQ : ContinuousSpatialJetsOn 4 Q D :=
    .of_joint (jointSpatialJets_weightedQuadraticFactor hCenter hP₂)
  have hX₂ (t : T) : ContDiff ℝ 2 (X t) := (hX.of_le (k := 2) (by omega)).slices t
  have hQpos : MapsTo (fun p : T × ℝ => Q p.1 p.2) D (Ioi 0) := by
    intro p hp
    exact chartSquareTaylorFactor_pos_on hδ (hX₂ p.1) (hHeight p.1) (hMin p.1)
      (hCritical p.1) (hCurvature p.1) (K := {s | (p.1, s) ∈ D})
      (fun s hs => hAbove (p.1, s) hs) p.2 hp
  have hSqrt : ContDiffOn ℝ 4 Real.sqrt (Ioi 0) :=
    fun y hy => (Real.contDiffAt_sqrt (show 0 < y from hy).ne').contDiffWithinAt
  have hS := hQ.comp isOpen_Ioi hSqrt hQpos
  have hCenterNeg : Continuous (fun t => -center t) := continuous_neg.comp' hCenter
  have hDisplacement : JointSpatialJets 4 (fun t s => s - center t) := by
    simpa only [sub_eq_add_neg] using
      (JointSpatialJets.spatial_id (A := T) (n := 4)).add (.constant_in_space hCenterNeg)
  have hEq : (fun t s => signedChart δ (center t) (X t s) s) =
      fun t s => (s - center t) * Real.sqrt (Q t s) := by
    funext t s
    exact signedChart_eq_displacement_mul_sqrt_chartSquareTaylorFactor hδ (hX₂ t)
      (hHeight t) (hMin t) (hCritical t) s
  rw [hEq]
  exact (ContinuousSpatialJetsOn.of_joint hDisplacement).mul hS

end DropFormation.Manuscript.AppF.Lemma05ChartTime
