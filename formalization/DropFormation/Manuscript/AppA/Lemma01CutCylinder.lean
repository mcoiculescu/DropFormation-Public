import DropFormation.Manuscript.AppA.Lemma01PeriodicGraph
import DropFormation.Manuscript.AppC.Prop01GraphChange
import Mathlib.Analysis.Normed.Module.Convex

/-!
# The straight reference cylinder for the periodic Piola inverse

The cut straight cylinder is open, bounded and convex. The radial graph
chart sends it onto the actual open cut of the periodic tube.
-/

namespace DropFormation.Manuscript.AppA.Lemma01CutCylinder

open Bornology MeasureTheory Metric Set
open DropFormation.Manuscript.AppA.Lemma01PeriodicGraph
open DropFormation.Manuscript.AppC.Prop01GraphChange
open scoped ContDiff

noncomputable section

private def transverseProjection : Cartesian →L[ℝ] Transverse :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi ![(EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 0),
      EuclideanSpace.proj 1])

private theorem transverseProjection_apply (x : Cartesian) :
    transverseProjection x = WithLp.toLp 2 ![x 0, x 1] := by
  ext i
  fin_cases i <;> rfl

/-- The open straight cylinder of radius `R` over the cut interval. -/
def cutCylinder (L R : ℝ) : Set Cartesian :=
  transverseProjection ⁻¹' ball 0 R ∩ (EuclideanSpace.proj 2) ⁻¹' Ioo 0 L

theorem isOpen_cutCylinder (L R : ℝ) : IsOpen (cutCylinder L R) :=
  (isOpen_ball.preimage transverseProjection.continuous).inter
    (isOpen_Ioo.preimage (EuclideanSpace.proj 2).continuous)

theorem convex_cutCylinder (L R : ℝ) : Convex ℝ (cutCylinder L R) :=
  ((convex_ball (0 : Transverse) R).linear_preimage transverseProjection.toLinearMap).inter
    ((convex_Ioo 0 L).linear_preimage (EuclideanSpace.proj 2).toLinearMap)

theorem nonempty_cutCylinder {L R : ℝ} (hL : 0 < L) (hR : 0 < R) :
    (cutCylinder L R).Nonempty := by
  let x : Cartesian := EuclideanSpace.single 2 (L / 2)
  have hT : transverseProjection x = 0 := by
    rw [transverseProjection_apply]
    ext i
    fin_cases i
    · change x 0 = 0
      exact PiLp.single_eq_of_ne 2 (by decide : (0 : Fin 3) ≠ 2) (L / 2)
    · change x 1 = 0
      exact PiLp.single_eq_of_ne 2 (by decide : (1 : Fin 3) ≠ 2) (L / 2)
  refine ⟨x, ?_, ?_⟩
  · change transverseProjection x ∈ ball 0 R
    rw [hT]
    exact mem_ball_self hR
  · change x 2 ∈ Ioo 0 L
    simpa [x] using
      (show L / 2 ∈ Ioo 0 L from ⟨half_pos hL, half_lt_self hL⟩)

theorem isBounded_cutCylinder {L R : ℝ} (hL : 0 < L) (hR : 0 < R) :
    IsBounded (cutCylinder L R) := by
  refine (isBounded_closedBall (x := (0 : Cartesian)) (r := Real.sqrt (R ^ 2 + L ^ 2))).subset ?_
  intro x hx
  have hT : ‖transverseProjection x‖ ≤ R :=
    (mem_ball_zero_iff.mp hx.1).le
  have hZ : 0 < x 2 ∧ x 2 < L := hx.2
  have hNorm : ‖x‖ ^ 2 = ‖transverseProjection x‖ ^ 2 + (x 2) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    simp [transverseProjection_apply, Fin.sum_univ_two, Fin.sum_univ_three]
  have hNormSq : ‖x‖ ^ 2 ≤ R ^ 2 + L ^ 2 := by
    rw [hNorm]
    exact add_le_add ((sq_le_sq₀ (norm_nonneg _) hR.le).2 hT)
      ((sq_le_sq₀ hZ.1.le hL.le).2 hZ.2.le)
  apply mem_closedBall.mpr
  rw [dist_zero_right]
  apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).1
  rw [Real.sq_sqrt (add_nonneg (sq_nonneg R) (sq_nonneg L))]
  exact hNormSq

theorem cutCylinder_eq_cutTube_const (L R : ℝ) :
    cutCylinder L R = cutTube (fun _ : AddCircle L ↦ R) := by
  ext x
  change (transverseProjection x ∈ ball 0 R ∧ x 2 ∈ Ioo 0 L) ↔
    (‖(periodicProjection L x).1‖ < R ∧ x 2 ∈ Ioo 0 L)
  simp only [mem_ball_zero_iff, transverseProjection_apply, periodicProjection]

/-- The C² graph chart on the Euclidean covering space from straight
reference radius `R` to the physical periodic tube. -/
def cutTubeChart {L R : ℝ} (hR : 0 < R) {h : AddCircle L → ℝ}
    (hc : Continuous h) (hp : ∀ z, 0 < h z) : Cartesian ≃ₜ Cartesian :=
  graphChart hR (hc.comp (AddCircle.continuous_mk' L)) (fun z ↦ hp (z : AddCircle L))

theorem cutTubeChart_contDiff {L R : ℝ} (hR : 0 < R) {h : AddCircle L → ℝ}
    (hc : Continuous h) (hp : ∀ z, 0 < h z) (h₂ : ContDiff ℝ 2 (liftCircle L h)) :
    ContDiff ℝ 2 (cutTubeChart hR hc hp) :=
  contDiff_radialMap (h₂.div_const R)

theorem cutTubeChart_symm_contDiff {L R : ℝ} (hR : 0 < R) {h : AddCircle L → ℝ}
    (hc : Continuous h) (hp : ∀ z, 0 < h z) {n : ℕ∞ω}
    (hn : ContDiff ℝ n (liftCircle L h)) : ContDiff ℝ n (cutTubeChart hR hc hp).symm :=
  contDiff_radialMap ((hn.div_const R).inv fun z ↦ (div_pos (hp (z : AddCircle L)) hR).ne')

theorem cutTubeChart_image_cutCylinder {L R : ℝ} (hR : 0 < R) {h : AddCircle L → ℝ}
    (hc : Continuous h) (hp : ∀ z, 0 < h z) :
    cutTubeChart hR hc hp '' cutCylinder L R = cutTube h := by
  let F := cutTubeChart hR hc hp
  have hRadial : F ⁻¹' liftedTube h = liftedTube (fun _ : AddCircle L ↦ R) :=
    graphChart_preimage_tube hR (hc.comp (AddCircle.continuous_mk' L))
      (fun z ↦ hp (z : AddCircle L))
  have hAxial : F ⁻¹' {x : Cartesian | x 2 ∈ Ioo 0 L} =
      {x : Cartesian | x 2 ∈ Ioo 0 L} := rfl
  have hPre : F ⁻¹' cutTube h = cutCylinder L R := by
    simp only [cutCylinder_eq_cutTube_const, cutTube, preimage_inter, hRadial, hAxial]
  change F '' cutCylinder L R = cutTube h
  simpa only [hPre] using (image_preimage_eq (cutTube h) F.surjective)

end

end DropFormation.Manuscript.AppA.Lemma01CutCylinder
