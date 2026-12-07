import DropFormation.Definitions.Geometry
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Source bounds for the Bogovskiĭ kernel

After the normalization in Lemma A.1, the source is supported in a ball of
radius $D$. Finite-volume Cauchy–Schwarz and multiplication by a coordinate
give the squared $D^5$ factor for the late-time derivative estimate.
-/

namespace DropFormation.Manuscript.AppA.Lemma01SourceBounds

open MeasureTheory Set Function
open scoped ENNReal

/-- Finite-volume Cauchy–Schwarz for a source extended by zero. -/
theorem integrable_and_integral_abs_sq_le {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {U : Set X} (hU : MeasurableSet U) (hUfin : μ U < ∞)
    {q : X → ℝ} (hq : MemLp q 2 μ) (hSupport : support q ⊆ U) :
    Integrable q μ ∧ (∫ x, |q x| ∂μ) ^ 2 ≤ μ.real U * ∫ x, q x ^ 2 ∂μ := by
  let : IsFiniteMeasure (μ.restrict U) := ⟨by rwa [Measure.restrict_apply_univ]⟩
  have hqU : MemLp q 2 (μ.restrict U) := hq.mono_measure Measure.restrict_le_self
  have hq1 : IntegrableOn q U μ := hqU.integrable (by norm_num)
  have hqZero (x : X) (hx : x ∉ U) : q x = 0 :=
    not_ne_iff.mp (fun hn ↦ hx (hSupport hn))
  have hIndicator : U.indicator q = q := indicator_eq_self.2 hSupport
  refine ⟨by simpa only [hIndicator] using hq1.integrable_indicator hU, ?_⟩
  have hAbs : MemLp (fun x ↦ |q x|) (ENNReal.ofReal 2) (μ.restrict U) := by
    simpa only [ENNReal.ofReal_ofNat, Real.norm_eq_abs] using hqU.norm
  have hOne : MemLp (fun _ : X ↦ (1 : ℝ)) (ENNReal.ofReal 2) (μ.restrict U) :=
    memLp_const 1
  have hHolder := integral_mul_le_Lp_mul_Lq_of_nonneg
    (μ := μ.restrict U) Real.HolderConjugate.two_two
    (Filter.Eventually.of_forall (fun x ↦ abs_nonneg (q x)))
    (Filter.Eventually.of_forall (fun _ ↦ zero_le_one)) hAbs hOne
  have hAbsInt : (∫ x in U, |q x| ∂μ) = ∫ x, |q x| ∂μ := by
    rw [← integral_indicator hU]
    congr 1
    funext x
    by_cases hx : x ∈ U
    · rw [indicator_of_mem hx]
    · simp [indicator_of_notMem hx, hqZero x hx]
  have hSqInt : (∫ x in U, q x ^ 2 ∂μ) = ∫ x, q x ^ 2 ∂μ := by
    rw [← integral_indicator hU]
    congr 1
    funext x
    by_cases hx : x ∈ U
    · rw [indicator_of_mem hx]
    · simp [indicator_of_notMem hx, hqZero x hx]
  simp only [mul_one, Real.rpow_two, sq_abs, one_pow, ← Real.sqrt_eq_rpow,
    integral_const, measureReal_restrict_apply_univ, smul_eq_mul] at hHolder
  rw [hAbsInt, hSqInt] at hHolder
  have hSquared := (sq_le_sq₀ (integral_nonneg fun x ↦ abs_nonneg (q x))
    (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).2 hHolder
  rw [mul_pow, Real.sq_sqrt (integral_nonneg fun x ↦ sq_nonneg (q x)),
    Real.sq_sqrt measureReal_nonneg, mul_comm] at hSquared
  exact hSquared

/-- A bounded set containing the normalized centre lies in the ball whose
radius is its diameter. -/
theorem subset_closedBall_of_diameter_le {U : Set Cartesian} (hU : Bornology.IsBounded U)
    (hCenter : (0 : Cartesian) ∈ U) {D : ℝ} (hDiam : Metric.diam U ≤ D) :
    U ⊆ Metric.closedBall 0 D := fun _ hx ↦
  (Metric.dist_le_diam_of_mem hU hx hCenter).trans hDiam

/-- The enclosing ball supplies the three-dimensional volume factor. -/
theorem volume_real_le_radius_cube {U : Set Cartesian} {D : ℝ} (hD : 0 ≤ D)
    (hU : U ⊆ Metric.closedBall 0 D) :
    (volume : Measure Cartesian).real U ≤ (Real.pi * 4 / 3) * D ^ 3 := by
  calc
    _ ≤ (volume : Measure Cartesian).real (Metric.closedBall 0 D) :=
      measureReal_mono hU (isCompact_closedBall (0 : Cartesian) D).measure_lt_top.ne
    _ = _ := by
      rw [measureReal_def, EuclideanSpace.volume_closedBall_fin_three, ENNReal.toReal_mul,
        ENNReal.toReal_pow, ENNReal.toReal_ofReal hD, ENNReal.toReal_ofReal (by positivity),
        mul_comm]

/-- Multiplying a supported source by its $j$th coordinate costs at most
the support radius in both norms. -/
theorem coordinate_source_bounds {q : Cartesian → ℝ} (hq1 : Integrable q volume)
    (hq2 : MemLp q 2 volume) {D : ℝ}
    (hSupport : support q ⊆ Metric.closedBall 0 D) (j : Fin 3) :
    Integrable (fun x ↦ x j * q x) volume ∧
      MemLp (fun x ↦ x j * q x) 2 volume ∧
      (∫ x, |x j * q x|) ≤ D * (∫ x, |q x|) ∧
      (∫ x, (x j * q x) ^ 2) ≤ D ^ 2 * ∫ x, q x ^ 2 := by
  let r := fun x : Cartesian ↦ x j * q x
  have hAbs (x : Cartesian) : |r x| ≤ D * |q x| := by
    by_cases hx : q x = 0
    · simp [r, hx]
    have hxD : ‖x‖ ≤ D := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using hSupport hx
    have hxj : |x j| ≤ ‖x‖ := by
      simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x j
    exact (abs_mul _ _).trans_le
      (mul_le_mul_of_nonneg_right (hxj.trans hxD) (abs_nonneg _))
  have hSq (x : Cartesian) : r x ^ 2 ≤ D ^ 2 * q x ^ 2 := by
    simpa only [mul_pow, sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hAbs x) 2
  have hrMeas : AEStronglyMeasurable r volume :=
    (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) j).aestronglyMeasurable.mul
      hq2.aestronglyMeasurable
  have hr1 : Integrable r volume := (hq1.norm.const_mul D).mono' hrMeas
    (Filter.Eventually.of_forall fun x ↦ by simpa only [Real.norm_eq_abs] using hAbs x)
  have hDom2 := hq2.integrable_sq.const_mul (D ^ 2)
  have hrSq : Integrable (fun x ↦ r x ^ 2) volume :=
    hDom2.mono' (hrMeas.pow 2)
      (Filter.Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact hSq x)
  have hr2 := (memLp_two_iff_integrable_sq hrMeas).2 hrSq
  refine ⟨hr1, hr2, ?_, ?_⟩
  · rw [← integral_const_mul]
    exact integral_mono hr1.abs
      (by simpa only [Real.norm_eq_abs] using hq1.norm.const_mul D) hAbs
  · rw [← integral_const_mul]
    exact integral_mono hrSq hDom2 hSq

/-- The coordinate factor and the volume estimate yield the squared
radius power in the late-time term. -/
theorem integral_coordinate_abs_sq_le_radius_pow {q : Cartesian → ℝ}
    (hq1 : Integrable q volume) (hq2 : MemLp q 2 volume)
    {D : ℝ} (hD : 0 ≤ D) {U : Set Cartesian} (hU : MeasurableSet U)
    (hSupport : support q ⊆ U) (hBall : U ⊆ Metric.closedBall 0 D) (j : Fin 3) :
    (∫ x, |x j * q x|) ^ 2 ≤ ((Real.pi * 4 / 3) * D ^ 5) * ∫ x, q x ^ 2 := by
  let r := fun x : Cartesian ↦ x j * q x
  have hrSupport : support r ⊆ U := (support_mul_subset_right _ _).trans hSupport
  obtain ⟨_, hr2, _, hrSq⟩ :=
    coordinate_source_bounds hq1 hq2 (hSupport.trans hBall) j
  have hUfin : (volume : Measure Cartesian) U < ∞ :=
    (measure_mono hBall).trans_lt (isCompact_closedBall (0 : Cartesian) D).measure_lt_top
  calc
    _ ≤ (volume : Measure Cartesian).real U * ∫ x, r x ^ 2 :=
      (integrable_and_integral_abs_sq_le hU hUfin hr2 hrSupport).2
    _ ≤ ((Real.pi * 4 / 3) * D ^ 3) * (D ^ 2 * ∫ x, q x ^ 2) :=
      mul_le_mul (volume_real_le_radius_cube hD hBall) hrSq
        (integral_nonneg fun x ↦ sq_nonneg (r x)) (by positivity)
    _ = _ := by ring

end DropFormation.Manuscript.AppA.Lemma01SourceBounds
