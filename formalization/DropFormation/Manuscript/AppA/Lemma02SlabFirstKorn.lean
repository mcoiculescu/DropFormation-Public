import DropFormation.Manuscript.AppA.Lemma02SlabDivergence
import DropFormation.Manuscript.AppA.Lemma02UniformChartKorn
import DropFormation.Manuscript.AppA.Lemma02RigidOrthogonality

/-!
# Uniform first Korn estimate for the normalized graph slabs

The common zero-trace divergence lift bound and the transported fixed test
give the first Korn estimate on the physical weak velocity jets.
-/

open MeasureTheory Set

namespace DropFormation.Manuscript.AppA.Lemma02SlabFirstKorn

open Lemma02RigidOrthogonality Lemma02SlabDivergence Lemma02UniformChartKorn Lemma02WeakH1Closed
open AppB.ScreenedPressureSlab

noncomputable abbrev referenceSlab : Set Cartesian := unitSlab (fun _ => 1) 1

theorem isOpen_referenceSlab : IsOpen referenceSlab :=
  isOpen_unitSlab fun _ _ => continuousAt_const

theorem isBounded_referenceSlab : Bornology.IsBounded referenceSlab :=
  isBounded_unitSlab (by norm_num) (fun _ _ => by norm_num)

theorem referenceSlab_nonempty : referenceSlab.Nonempty :=
  ⟨0, closedBall_subset_unitSlab (by norm_num) (fun _ _ => by norm_num)
    (Metric.mem_closedBall_self (by norm_num))⟩

set_option maxHeartbeats 900000 in
theorem exists_uniform_unitSlab_weak_korn {R : ℝ} (hR : 0 ≤ R) :
    ∃ C > 0, ∀ (h : ℝ → ℝ), Differentiable ℝ h →
      (∀ z ∈ Ioo (-1 : ℝ) 1, (9 / 10 : ℝ) ≤ h z) →
      (∀ z ∈ Ioo (-1 : ℝ) 1, h z ≤ (11 / 10 : ℝ)) →
      (∀ z ∈ Ioo (-1 : ℝ) 1, |deriv h z| ≤ 1 / 40) →
      ∀ (F : Cartesian ≃ₜ Cartesian), F '' referenceSlab = unitSlab h 1 →
        ContDiff ℝ 2 F → ContDiff ℝ 2 F.symm →
        (∀ x ∈ referenceSlab, ‖fderiv ℝ F x‖ ≤ R ∧ ‖fderiv ℝ (fderiv ℝ F) x‖ ≤ R) →
        (∀ y ∈ F '' referenceSlab, ‖fderiv ℝ F.symm y‖ ≤ R ∧ ‖fderiv ℝ (fderiv ℝ F.symm) y‖ ≤ R) →
        ∀ j : VelocityJets (unitSlab h 1), ‖j.val.1‖ + ‖j.val.2‖ ≤
          C * (‖strainProjection (unitSlab h 1) j‖ + ‖j.val.1‖) := by
  let _ : IsFiniteMeasure (volume.restrict referenceSlab) :=
    isFiniteMeasure_restrict.mpr isBounded_referenceSlab.measure_lt_top.ne
  obtain ⟨B, hB, hLift⟩ := exists_uniform_KornDivergenceLift_unitSlab
  obtain ⟨C, hC, hKorn⟩ := exists_uniform_weak_korn_chart isOpen_referenceSlab
    isBounded_referenceSlab referenceSlab_nonempty hB hR
  refine ⟨C, hC, ?_⟩
  intro h hDiff hLower hUpper hSlope F hImage hF hI hBound hIBound
  have hBdd : Bornology.IsBounded (F '' referenceSlab) := by
    rw [hImage]
    exact isBounded_unitSlab (by norm_num) hUpper
  let _ : IsFiniteMeasure (volume.restrict (F '' referenceSlab)) :=
    isFiniteMeasure_restrict.mpr hBdd.measure_lt_top.ne
  have hLiftN : Lemma02WeakKorn.HasZeroTraceDivergenceLift (F '' referenceSlab) B := by
    unfold Lemma02WeakKorn.HasZeroTraceDivergenceLift
    rw [hImage]
    let _ : IsFiniteMeasure (volume.restrict (unitSlab h 1)) :=
      isFiniteMeasure_restrict.mpr (isBounded_unitSlab (by norm_num) hUpper).measure_lt_top.ne
    exact hLift h hDiff hLower hUpper hSlope
  have hJ (j : VelocityJets (F '' referenceSlab)) : ‖j.val.1‖ + ‖j.val.2‖ ≤
      C * (‖strainProjection (F '' referenceSlab) j‖ + ‖j.val.1‖) := by
    have hv := Lp.memLp j.val.1
    have hA := Lp.memLp j.val.2
    have hj := hKorn F hF hI hBound hIBound hLiftN j.property hv hA
    simp only [Lp.toLp_coeFn] at hj
    exact hj
  rw [hImage] at hJ
  exact hJ

end DropFormation.Manuscript.AppA.Lemma02SlabFirstKorn
