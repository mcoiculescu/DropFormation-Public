import DropFormation.Manuscript.AppA.Lemma01Piola
import DropFormation.Manuscript.AppA.Lemma03WeakClosure
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# The constant-divergence correction on the periodic tube

The affine field occupies only the two transverse components and so is
well-defined on the axial quotient. Its weak derivative is the constant
matrix of its exact lift to the Euclidean covering space.
-/

namespace DropFormation.Manuscript.AppA.Lemma01PeriodicMeanField

open MeasureTheory Set
open DropFormation.Manuscript.AppA.Lemma01Piola
open DropFormation.Manuscript.AppA.Lemma03LocalMollify
open DropFormation.Manuscript.AppA.Lemma03WeakClosure

noncomputable section

/-- The mean-divergence correction defined on the axial quotient. -/
def periodicMeanField (L : ℝ) (c : ℝ) (x : PeriodicSpace L) : Cartesian :=
  (c / 2) • WithLp.toLp 2 ![x.1 0, x.1 1, 0]

theorem continuous_periodicMeanField (L : ℝ) (c : ℝ) : Continuous (periodicMeanField L c) := by
  unfold periodicMeanField
  apply Continuous.const_smul _ (c / 2)
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).comp
  apply continuous_pi
  intro i
  fin_cases i
  · exact (EuclideanSpace.proj 0).continuous.comp continuous_fst
  · exact (EuclideanSpace.proj 1).continuous.comp continuous_fst
  · exact continuous_const

theorem liftField_periodicMeanField_eq (L : ℝ) (c : ℝ) :
    liftField L (periodicMeanField L c) = (c • transverseMeanField : Cartesian →L[ℝ] Cartesian) := by
  funext x
  ext i
  fin_cases i <;>
    simp [periodicMeanField, liftField, periodicProjection, transverseMeanField,
      ContinuousLinearMap.smulRight_apply, PiLp.sub_apply, PiLp.smul_apply, EuclideanSpace.proj,
      div_eq_mul_inv, mul_assoc]

theorem periodicMeanField_axial (L : ℝ) (c : ℝ) (x : PeriodicSpace L) :
    periodicMeanField L c x 2 = 0 := by
  simp [periodicMeanField, PiLp.smul_apply]

theorem periodicMeanField_norm (L : ℝ) (c : ℝ) (x : PeriodicSpace L) :
    ‖periodicMeanField L c x‖ = |c / 2| * ‖x.1‖ := by
  rw [periodicMeanField, norm_smul, Real.norm_eq_abs]
  congr 1
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1
  simp [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_two]

theorem memLp_periodicMeanField {L : ℝ} [Fact (0 < L)] {h : AddCircle L → ℝ}
    [IsFiniteMeasure ((volume : Measure (PeriodicSpace L)).restrict (tube h))]
    {M : ℝ} (hM : 0 ≤ M) (hh : ∀ z, h z ≤ M) (hMeas : MeasurableSet (tube h)) (c : ℝ) :
    MemLp (periodicMeanField L c) 2 (volume.restrict (tube h)) := by
  refine (memLp_const (|c / 2| * M)).of_le
    (continuous_periodicMeanField L c).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem hMeas] with x hx
  rw [periodicMeanField_norm, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) hM)]
  exact mul_le_mul_of_nonneg_left ((show ‖x.1‖ < h x.2 from hx).le.trans (hh x.2)) (abs_nonneg _)

/-- The constant gradient of the affine correction is square-integrable on the tube. -/
theorem memLp_periodicMeanField_derivative {L : ℝ} [Fact (0 < L)] {h : AddCircle L → ℝ}
    [IsFiniteMeasure ((volume : Measure (PeriodicSpace L)).restrict (tube h))] (c : ℝ) :
    MemLp (fun _ : PeriodicSpace L ↦ (c • transverseMeanField : Cartesian →L[ℝ] Cartesian))
      2 (volume.restrict (tube h)) :=
  memLp_const _

theorem weakDerivative_periodicMeanField {L : ℝ} (h : AddCircle L → ℝ) (c : ℝ) :
    WeakDerivative volume (liftedTube h) (liftField L (periodicMeanField L c))
      (fun _ ↦ c • transverseMeanField) := by
  rw [liftField_periodicMeanField_eq]
  let A : Cartesian →L[ℝ] Cartesian := c • transverseMeanField
  have hDerivative : fderiv ℝ (A : Cartesian → Cartesian) = fun _ : Cartesian ↦ A :=
    funext fun _ ↦ A.fderiv
  have hWeak := weakDerivative_fderiv (μ := volume) (Ω := liftedTube h)
    (u := (A : Cartesian → Cartesian)) A.contDiff
  rw [hDerivative] at hWeak
  exact hWeak

theorem divergenceOf_periodicMeanField (c : ℝ) :
    divergenceOf (c • transverseMeanField) = c := by
  have hScale (A : Cartesian →L[ℝ] Cartesian) :
      divergenceOf (c • A) = c * divergenceOf A := by
    simp [divergenceOf, PiLp.smul_apply, Finset.mul_sum, smul_eq_mul]
  rw [hScale, divergenceOf_transverseMeanField, mul_one]

private theorem exists_nonneg_radius_bound {L : ℝ} [Fact (0 < L)]
    {h : AddCircle L → ℝ} (hh : Continuous h) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z, h z ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_range hh).bddAbove
  exact ⟨max 0 M, le_max_left _ _, fun z ↦ (hM (mem_range_self z)).trans (le_max_right _ _)⟩

/-- The continuous radius on the compact axial circle gives a tube of finite volume. -/
theorem isFiniteMeasure_restrict_periodicTube {L : ℝ} [Fact (0 < L)]
    {h : AddCircle L → ℝ} (hh : Continuous h) :
    IsFiniteMeasure ((volume : Measure (PeriodicSpace L)).restrict (tube h)) := by
  obtain ⟨M, _, hRadius⟩ := exists_nonneg_radius_bound hh
  let K : Set (PeriodicSpace L) := Metric.closedBall (0 : Transverse) M ×ˢ univ
  have hK : IsCompact K := (isCompact_closedBall (0 : Transverse) M).prod isCompact_univ
  have hSub : tube h ⊆ K := by
    intro x hx
    refine ⟨?_, mem_univ _⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (show ‖x.1‖ < h x.2 from hx).le.trans (hRadius x.2)
  exact isFiniteMeasure_restrict.mpr ((measure_mono hSub).trans_lt hK.measure_lt_top).ne

/-- The quotient field and its constant derivative are square-integrable on a continuous tube. -/
theorem periodicMeanField_h1 {L : ℝ} [Fact (0 < L)] {h : AddCircle L → ℝ}
    (hh : Continuous h) (c : ℝ) :
    MemLp (periodicMeanField L c) 2 (volume.restrict (tube h)) ∧
      MemLp (fun _ : PeriodicSpace L ↦ (c • transverseMeanField : Cartesian →L[ℝ] Cartesian))
        2 (volume.restrict (tube h)) ∧
      WeakDerivative volume (liftedTube h) (liftField L (periodicMeanField L c))
        (fun _ ↦ c • transverseMeanField) := by
  let : IsFiniteMeasure ((volume : Measure (PeriodicSpace L)).restrict (tube h)) :=
    isFiniteMeasure_restrict_periodicTube hh
  obtain ⟨M, hM, hRadius⟩ := exists_nonneg_radius_bound hh
  exact ⟨memLp_periodicMeanField hM hRadius (isOpen_tube hh).measurableSet c,
    memLp_periodicMeanField_derivative c, weakDerivative_periodicMeanField h c⟩

end

end DropFormation.Manuscript.AppA.Lemma01PeriodicMeanField
