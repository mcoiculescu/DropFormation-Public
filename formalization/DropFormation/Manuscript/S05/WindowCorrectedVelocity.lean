import DropFormation.Manuscript.S05.WindowScreeningAdapter
import DropFormation.Manuscript.S05.WindowShapePartitions
import DropFormation.Manuscript.AppC.Prop01GraphBoundary
import Mathlib.Analysis.Calculus.MeanValue

/-!
# The corrected velocity in the central window

The stretching cylinder has zero corrected velocity. The first shape
derivative controls the zeroth-order correction, while the positive
orders use the screened partition expansion and the linear height term.
-/

namespace DropFormation.Manuscript.S05.WindowCorrectedVelocity

open Set
open scoped ContDiff Topology
open AppC.Lemma06Cutoff AppC.Lemma06Kinematics
open AppC.Prop01GraphBoundary (stretchGradient axialProjection_apply axialVector)
open S06.Prop01HolderCalculus WindowShapePartitions WindowScreeningAdapter

theorem correctedGraphVelocity_stretchingCylinder (R e z : ℝ) :
    correctedGraphVelocity (fun _ => R) (stretchGradient e) e z = 0 := by
  unfold correctedGraphVelocity reducedGraphVelocity
  rw [deriv_const, zero_mul, sub_zero]
  simp [stretchGradient, axialProjection_apply, axialVector, meridianPoint,
    add_apply, smul_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- Apply the first shape derivative estimate along the segment from the
cylinder to the cutoff perturbation, then add the linear correction. -/
theorem holder_correctedVelocity_of_firstDerivative {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] {σ a b R e P B : ℝ}
    {C : Set X} {F : X → LineHolderProfile 1 σ} {w : X} {h : ℝ → ℝ}
    {u : Cartesian → Cartesian} (hab : a ≤ b) (hσ : 0 ≤ σ) (hσ₁ : σ ≤ 1)
    (hC : Convex ℝ C) (hZero : (0 : X) ∈ C) (hw : w ∈ C)
    (hDiff : ∀ f ∈ C, DifferentiableAt ℝ F f) (hOp : ∀ f ∈ C, ‖fderiv ℝ F f‖ ≤ P)
    (hAtCylinder : EqOn (F 0).onReal
      (reducedGraphVelocity (fun _ => R) (stretchGradient e)) (Icc a b))
    (hAtGraph : EqOn (F w).onReal (reducedGraphVelocity h u) (Icc a b))
    (hHeight : HolderBound (Icc a b) σ B B (fun z => h z - R)) :
    let G := 3 * (P * ‖w‖) + |e / 2| * B
    HolderBound (Icc a b) σ G G (correctedGraphVelocity h u e) := by
  have hDiffBound : ‖F w - F 0‖ ≤ P * ‖w‖ := by
    simpa only [sub_zero] using hC.norm_image_sub_le_of_norm_fderiv_le hDiff hOp hZero hw
  have hF := holderBound_onReal_one hab hσ hσ₁ (F w - F 0)
  have hThree := mul_le_mul_of_nonneg_left hDiffBound (by norm_num : (0 : ℝ) ≤ 3)
  apply ((hF.weaken hThree hThree).add_same (hHeight.scale (e / 2))).congr
  intro z hz
  have hEval : (F w - F 0).onReal z = (F w).onReal z - (F 0).onReal z :=
    (LineHolderProfile.eval z).map_sub (F w) (F 0)
  have hCylinder := correctedGraphVelocity_stretchingCylinder R e z
  have hCylinder' : reducedGraphVelocity (fun _ => R) (stretchGradient e) z = -(e * R / 2) := by
    unfold correctedGraphVelocity at hCylinder
    linarith only [hCylinder]
  change (F w - F 0).onReal z + (e / 2) * (h z - R) = _
  rw [hEval, hAtGraph hz, hAtCylinder hz, hCylinder']
  unfold correctedGraphVelocity
  ring

/-- Add the differentiated linear height correction to the screened
partition sum for a positive derivative of the corrected velocity. -/
theorem holder_correctedVelocity_of_partitionSum {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {j : ℕ} {M e σ A B : ℝ} {I : Set ℝ} {b : ℝ → ℝ} {uSharp : Cartesian → Cartesian}
    {shape : X → Y} {orbit : ℝ → X} (ev : ℝ → Y →L[ℝ] ℝ)
    (hShape : ContDiffAt ℝ (j : ℕ∞ω) shape (orbit 0)) (hOrbit : ContDiffAt ℝ (j : ℕ∞ω) orbit 0)
    (hTranslate : ∀ z : ℝ, (fun a : ℝ => ev z (shape (orbit a))) =ᶠ[𝓝 (0 : ℝ)]
      (fun a => reducedGraphVelocity (localizedRadius M b) uSharp (z + a)))
    (hRadius : ∀ z ∈ I, ContDiffAt ℝ (j : ℕ∞ω) (localizedRadius M b) z)
    (hPartition : HolderBound I σ A A (fun z => ∑ p : OrderedFinpartition j, ev z
      (iteratedFDeriv ℝ p.length shape (orbit 0) (fun i => iteratedDeriv (p.partSize i) orbit 0))))
    (hJet : HolderBound I σ B B (iteratedDeriv j (localizedRadius M b))) :
    HolderBound I σ (A + |e / 2| * B) (A + |e / 2| * B)
      (iteratedDeriv j (correctedGraphVelocity (localizedRadius M b) uSharp e)) := by
  apply (hPartition.add_same (hJet.scale (e / 2))).congr
  intro z hz
  exact (localized_corrected_shape_partition_sum ev rfl hShape hOrbit hTranslate (hRadius z hz)).symm

end DropFormation.Manuscript.S05.WindowCorrectedVelocity
