import DropFormation.Manuscript.AppB.ScreenedSummation
import DropFormation.Manuscript.AppC.Lemma02RadiusSlab
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Int.Interval
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Longitudinal control after subtracting one translation

The overlap of consecutive slabs bounds the difference of their translations.
Telescoping and Cauchy–Schwarz give the squared cost of passing from local
translations to the translation on the central slab.
-/

namespace DropFormation.Manuscript.AppC.Lemma03SlabMean

open MeasureTheory Set
open Lemma02RadiusSlab Lemma02EnergyGeometry
open scoped ENNReal

noncomputable section

private theorem dist_sq_le_two_add {E : Type*} [PseudoMetricSpace E] (x y z : E) :
    dist x z ^ 2 ≤ 2 * (dist x y ^ 2 + dist y z ^ 2) := by
  have h := (sq_le_sq₀ dist_nonneg (add_nonneg dist_nonneg dist_nonneg)).2 (dist_triangle x y z)
  nlinarith only [h, sq_nonneg (dist x y - dist y z)]

/-- A finite-volume common subset measures the difference of two translations. -/
theorem overlap_controls_translation {X E : Type*} [MeasurableSpace X] [PseudoMetricSpace E]
    {μ : Measure X} {S T U : Set X} (hUS : U ⊆ S) (hUT : U ⊆ T) (hU : μ U < ∞)
    {w : X → E} {a b : E} (ha : IntegrableOn (fun x => dist (w x) a ^ 2) S μ)
    (hb : IntegrableOn (fun x => dist (w x) b ^ 2) T μ) :
    μ.real U * dist a b ^ 2 ≤
      2 * ((∫ x in S, dist (w x) a ^ 2 ∂μ) + ∫ x in T, dist (w x) b ^ 2 ∂μ) := by
  let : IsFiniteMeasure (μ.restrict U) := isFiniteMeasure_restrict.mpr hU.ne
  have haU := ha.mono_set hUS
  have hbU := hb.mono_set hUT
  calc
    _ = ∫ _ in U, dist a b ^ 2 ∂μ := by rw [setIntegral_const, smul_eq_mul]
    _ ≤ ∫ x in U, 2 * (dist (w x) a ^ 2 + dist (w x) b ^ 2) ∂μ := by
      apply integral_mono (integrable_const _) ((haU.add hbU).const_mul 2)
      intro x
      change dist a b ^ 2 ≤ 2 * (dist (w x) a ^ 2 + dist (w x) b ^ 2)
      simpa only [dist_comm a (w x)] using dist_sq_le_two_add a (w x) b
    _ = 2 * ((∫ x in U, dist (w x) a ^ 2 ∂μ) + ∫ x in U, dist (w x) b ^ 2 ∂μ) := by
      rw [integral_const_mul, integral_add haU hbU]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact add_le_add
        (setIntegral_mono_set ha (Filter.Eventually.of_forall fun _ => sq_nonneg _)
          (LE.le.eventuallyLE hUS))
        (setIntegral_mono_set hb (Filter.Eventually.of_forall fun _ => sq_nonneg _)
          (LE.le.eventuallyLE hUT))

private theorem axialShift_add (c : ℝ) (x : Cartesian) : (axialShift c + x) 2 = c + x 2 := by
  simp [axialShift, PiLp.add_apply, PiLp.smul_apply]

private theorem transversePart_axialShift_add (c : ℝ) (x : Cartesian) :
    AppB.ScreenedPressureSlab.transversePart (axialShift c + x) =
      AppB.ScreenedPressureSlab.transversePart x := by
  ext i
  fin_cases i <;> simp [AppB.ScreenedPressureSlab.transversePart, axialShift, PiLp.add_apply, PiLp.smul_apply]

/-- The common quarter-ball in two radius-sized slabs whose centres differ by one half. -/
theorem quarterBall_subset_adjacent_slabs {h : ℝ → ℝ}
    (hh : ∀ z, (9 / 10 : ℝ) ≤ h z) (c : ℝ) :
    Metric.ball (axialShift (c + 1 / 4)) (1 / 4) ⊆ radiusSlab h c ∩ radiusSlab h (c + 1 / 2) := by
  let m := c + 1 / 4
  intro x hx
  have hNorm : ‖x - axialShift m‖ < (1 / 4 : ℝ) := by
    simpa only [Metric.mem_ball, dist_eq_norm] using hx
  have hShift : axialShift (-m) + x = x - axialShift m := by
    simp only [axialShift, neg_smul, sub_eq_add_neg, add_comm]
  have hBall : axialShift (-m) + x ∈ Metric.closedBall (0 : Cartesian) (1 / 4) := by
    simpa only [hShift, Metric.mem_closedBall, dist_zero_right] using hNorm.le
  have hSmall := AppB.ScreenedPressureSlab.closedBall_subset_unitSlab
    (h := fun z => h (m + z)) (a := 1 / 2) le_rfl (fun z _ => hh (m + z)) hBall
  have hSmallAx : |(axialShift (-m) + x) 2| < (1 / 2 : ℝ) := hSmall.1
  rw [axialShift_add, abs_lt] at hSmallAx
  have hSmallRad : ‖AppB.ScreenedPressureSlab.transversePart x‖ < h (x 2) := by
    have hRad : ‖AppB.ScreenedPressureSlab.transversePart (axialShift (-m) + x)‖ <
        h (m + (axialShift (-m) + x) 2) := hSmall.2
    rw [transversePart_axialShift_add, axialShift_add,
      show m + (-m + x 2) = x 2 by ring] at hRad
    exact hRad
  have hLeft := hh c
  have hRight := hh (c + 1 / 2)
  dsimp [m] at hSmallAx
  exact ⟨⟨⟨by linarith only [hSmallAx.1, hLeft], by linarith only [hSmallAx.2, hLeft]⟩,
    hSmallRad⟩, ⟨⟨by linarith only [hSmallAx.1, hRight], by linarith only [hSmallAx.2, hRight]⟩,
    hSmallRad⟩⟩

theorem quarterBall_volume_real (x : Cartesian) :
    (volume : Measure Cartesian).real (Metric.ball x (1 / 4)) = Real.pi / 48 := by
  rw [measureReal_def, EuclideanSpace.volume_ball_fin_three, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 4),
    ENNReal.toReal_ofReal (by positivity : 0 ≤ Real.pi * 4 / 3)]
  ring

/-- The translations on adjacent slabs differ by a universal multiple of their local errors. -/
theorem adjacent_translation_sq_le {h : ℝ → ℝ} (hh : ∀ z, (9 / 10 : ℝ) ≤ h z) (c : ℝ)
    {w : Cartesian → Cartesian} {a b : Cartesian}
    (ha : IntegrableOn (fun x => dist (w x) a ^ 2) (radiusSlab h c))
    (hb : IntegrableOn (fun x => dist (w x) b ^ 2) (radiusSlab h (c + 1 / 2))) :
    dist a b ^ 2 ≤ (96 / Real.pi) *
      ((∫ x in radiusSlab h c, dist (w x) a ^ 2) +
        ∫ x in radiusSlab h (c + 1 / 2), dist (w x) b ^ 2) := by
  have hOverlap := quarterBall_subset_adjacent_slabs hh c
  have h := overlap_controls_translation (hOverlap.trans inter_subset_left)
    (hOverlap.trans inter_subset_right) Metric.isBounded_ball.measure_lt_top ha hb
  rw [quarterBall_volume_real] at h
  rw [mul_comm (Real.pi / 48) (dist a b ^ 2)] at h
  have hπ : 0 < Real.pi / 48 := div_pos Real.pi_pos (by norm_num)
  refine ((le_div_iff₀ hπ).2 h).trans_eq ?_
  field_simp [Real.pi_ne_zero]
  ring

/-- Each normalized radius slab lies in the ball of radius two about its centre. -/
theorem radiusSlab_subset_axialBall {h : ℝ → ℝ} (hh : ∀ z, h z ≤ (11 / 10 : ℝ))
    (c : ℝ) : radiusSlab h c ⊆ Metric.closedBall (axialShift c) 2 := by
  intro x hx
  let y := axialShift (-c) + x
  have hy : y = x - axialShift c := by
    simp only [y, axialShift, neg_smul, sub_eq_add_neg, add_comm]
  have hAxial : |y 2| ≤ (11 / 10 : ℝ) := by
    have hx' : x 2 ∈ Ioo (c - h c) (c + h c) := hx.1
    change |(axialShift (-c) + x) 2| ≤ (11 / 10 : ℝ)
    rw [axialShift_add, abs_le]
    exact ⟨by linarith only [hx'.1, hh c], by linarith only [hx'.2, hh c]⟩
  have hRadial : ‖AppB.ScreenedPressureSlab.transversePart y‖ ≤ (11 / 10 : ℝ) := by
    change ‖AppB.ScreenedPressureSlab.transversePart (axialShift (-c) + x)‖ ≤ (11 / 10 : ℝ)
    rw [transversePart_axialShift_add]
    exact hx.2.le.trans (hh (x 2))
  have hSplit : ‖y‖ ^ 2 = ‖AppB.ScreenedPressureSlab.transversePart y‖ ^ 2 + (y 2) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    simp [Fin.sum_univ_three, Fin.sum_univ_two, AppB.ScreenedPressureSlab.transversePart]
  have hAxialSq := (sq_le_sq₀ (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 11 / 10)).2 hAxial
  have hRadialSq := (sq_le_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 11 / 10)).2 hRadial
  rw [sq_abs] at hAxialSq
  rw [Metric.mem_closedBall, dist_eq_norm, ← hy]
  apply (sq_le_sq₀ (norm_nonneg y) (by norm_num)).1
  linarith only [hSplit, hAxialSq, hRadialSq]

theorem radiusSlab_volume_bound {h : ℝ → ℝ} (hh : ∀ z, h z ≤ (11 / 10 : ℝ)) (c : ℝ) :
    volume (radiusSlab h c) < ∞ ∧ (volume : Measure Cartesian).real (radiusSlab h c) ≤
      32 * Real.pi / 3 := by
  have hBall : volume (Metric.closedBall (axialShift c) 2) < ∞ :=
    Metric.isBounded_closedBall.measure_lt_top
  have hSub := radiusSlab_subset_axialBall hh c
  refine ⟨(measure_mono hSub).trans_lt hBall, (measureReal_mono hSub hBall.ne).trans_eq ?_⟩
  rw [measureReal_def, EuclideanSpace.volume_closedBall_fin_three, ENNReal.toReal_mul,
    ENNReal.toReal_pow, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 2),
    ENNReal.toReal_ofReal (by positivity : 0 ≤ Real.pi * 4 / 3)]
  ring

/-- At most five slabs in the half-step lattice can contain a point. -/
theorem halfStep_slabs_overlap {h : ℝ → ℝ} (hh : ∀ z, h z ≤ (11 / 10 : ℝ))
    (c : ℝ) (x : Cartesian) (s : Finset ℤ)
    (hs : ∀ j ∈ s, x ∈ radiusSlab h (c + (j : ℝ) / 2)) : s.card ≤ 5 := by
  have hBound {i j : ℤ} (hi : i ∈ s) (hj : j ∈ s) : i < j + 5 := by
    let zi : ℝ := c + (i : ℝ) / 2
    let zj : ℝ := c + (j : ℝ) / 2
    have hXi : zi - h zi < x 2 := (hs i hi).1.1
    have hXj : x 2 < zj + h zj := (hs j hj).1.2
    have hRi := hh zi
    have hRj := hh zj
    have hReal : (i : ℝ) < (j : ℝ) + 5 := by
      dsimp only [zi, zj] at hXi hXj hRi hRj
      linarith only [hXi, hXj, hRi, hRj]
    exact_mod_cast hReal
  have hCard := Finset.card_le_card_of_injOn (s := s) (t := Finset.Ico (0 : ℤ) 5)
    (fun j : ℤ => j % 5) (by
      intro j _
      exact Finset.mem_Ico.mpr ⟨Int.emod_nonneg _ (by decide), Int.emod_lt_of_pos _ (by decide)⟩)
    (by
      intro i hi j hj hEq
      have hIJ := hBound (Finset.mem_coe.mp hi) (Finset.mem_coe.mp hj)
      have hJI := hBound (Finset.mem_coe.mp hj) (Finset.mem_coe.mp hi)
      change i % 5 = j % 5 at hEq
      omega)
  exact hCard.trans_eq (by decide)

/-- The half-step slabs cover the graph tube. -/
theorem iUnion_halfStep_slabs {h : ℝ → ℝ} (hh : ∀ z, (9 / 10 : ℝ) ≤ h z) (c : ℝ) :
    (⋃ j : ℤ, radiusSlab h (c + (j : ℝ) / 2)) = Lemma02RampCancellation.rampSlab h univ := by
  ext x
  constructor
  · intro hx
    obtain ⟨j, hj⟩ := mem_iUnion.mp hx
    exact ⟨mem_univ _, hj.2⟩
  · intro hx
    let k : ℤ := ⌊2 * (x 2 - c)⌋
    have hLo : (k : ℝ) ≤ 2 * (x 2 - c) := Int.floor_le _
    have hHi : 2 * (x 2 - c) < (k : ℝ) + 1 := Int.lt_floor_add_one _
    exact mem_iUnion.mpr ⟨k, ⟨⟨by linarith only [hLo, hh (c + (k : ℝ) / 2)],
      by linarith only [hHi, hh (c + (k : ℝ) / 2)]⟩, hx.2⟩⟩

/-- Two half-step chains starting at the central slab cover a finite window. -/
theorem central_window_subset_slab_chains {h : ℝ → ℝ} (hh : ∀ z, (9 / 10 : ℝ) ≤ h z)
    (c M : ℝ) (N : ℕ) (hN : 2 * M < (N : ℝ)) :
    Lemma02RampCancellation.rampSlab h (Icc (c - M) (c + M)) ⊆
      (⋃ k ∈ Finset.range N, radiusSlab h (c + (k : ℝ) / 2)) ∪
        (⋃ k ∈ Finset.range N, radiusSlab h (c - (k : ℝ) / 2)) := by
  intro x hx
  have hx' : x 2 ∈ Icc (c - M) (c + M) := hx.1
  by_cases hxc : c ≤ x 2
  · let k := ⌊2 * (x 2 - c)⌋₊
    have hLo : (k : ℝ) ≤ 2 * (x 2 - c) := Nat.floor_le (by linarith only [hxc])
    have hHi : 2 * (x 2 - c) < (k : ℝ) + 1 := Nat.lt_floor_add_one _
    have hk : k < N := by
      exact_mod_cast (show (k : ℝ) < (N : ℝ) by linarith only [hLo, hx'.2, hN])
    exact Or.inl (mem_iUnion.mpr ⟨k, mem_iUnion.mpr ⟨Finset.mem_range.mpr hk,
      ⟨⟨by linarith only [hLo, hh (c + (k : ℝ) / 2)],
        by linarith only [hHi, hh (c + (k : ℝ) / 2)]⟩, hx.2⟩⟩⟩)
  · let k := ⌊2 * (c - x 2)⌋₊
    have hLo : (k : ℝ) ≤ 2 * (c - x 2) := Nat.floor_le (by linarith only [le_of_not_ge hxc])
    have hHi : 2 * (c - x 2) < (k : ℝ) + 1 := Nat.lt_floor_add_one _
    have hk : k < N := by
      exact_mod_cast (show (k : ℝ) < (N : ℝ) by linarith only [hLo, hx'.1, hN])
    exact Or.inr (mem_iUnion.mpr ⟨k, mem_iUnion.mpr ⟨Finset.mem_range.mpr hk,
      ⟨⟨by linarith only [hHi, hh (c - (k : ℝ) / 2)],
        by linarith only [hLo, hh (c - (k : ℝ) / 2)]⟩, hx.2⟩⟩⟩)

theorem exists_window_slab_count {M : ℝ} (hM : 0 ≤ M) :
    ∃ N : ℕ, 2 * M < (N : ℝ) ∧ (N : ℝ) ≤ 2 * M + 1 := by
  refine ⟨⌊2 * M⌋₊ + 1, ?_, ?_⟩
  · push_cast
    exact Nat.lt_floor_add_one _
  · push_cast
    exact add_le_add (Nat.floor_le (by positivity)) le_rfl

/-- Nonnegative local strain energies sum to at most five times the total strain energy. -/
theorem sum_halfStep_slab_energy_le {h : ℝ → ℝ} (hh : Measurable h)
    (hUp : ∀ z, h z ≤ (11 / 10 : ℝ)) (c : ℝ) {f : Cartesian → ℝ}
    (hf : Integrable f volume) (hf₀ : ∀ x, 0 ≤ f x) :
    (Summable fun j : ℤ => ∫ x in radiusSlab h (c + (j : ℝ) / 2), f x) ∧
      (∑' j : ℤ, ∫ x in radiusSlab h (c + (j : ℝ) / 2), f x) ≤ 5 * ∫ x, f x := by
  let U (j : ℤ) := radiusSlab h (c + (j : ℝ) / 2)
  have h := AppB.ScreenedSummation.summable_and_tsum_le_of_weight_comparison_and_overlap
    (ν := volume) (U := U) (w := fun _ => 1) (ψ := fun _ => 1) (F := f) (R := 1) (N := 5)
    (by norm_num) (fun _ => by norm_num) hf₀ (fun _ => by norm_num)
    (fun _ => Lemma02RampCancellation.measurableSet_rampSlab hh measurableSet_Ioo)
    (by simpa only [one_mul] using hf) (fun _ => hf.integrableOn)
    (fun _ _ _ => by norm_num) (fun x s => halfStep_slabs_overlap hUp c x s)
  simpa only [one_mul, mul_one, Nat.cast_ofNat, U] using h

/-- Summing local gradient bounds gives a global gradient estimate with no window-length loss. -/
theorem global_gradient_sq_le_from_slabs {h : ℝ → ℝ} (hh : Measurable h)
    (hLo : ∀ z, (9 / 10 : ℝ) ≤ h z) (hUp : ∀ z, h z ≤ (11 / 10 : ℝ)) (c : ℝ)
    {f g : Cartesian → ℝ} (hf : Integrable f volume) (hf₀ : ∀ x, 0 ≤ f x) (hg₀ : ∀ x, 0 ≤ g x)
    {B : ℝ} (hB : 0 ≤ B)
    (hg : ∀ j : ℤ, IntegrableOn g (radiusSlab h (c + (j : ℝ) / 2)))
    (hLocal : ∀ j : ℤ, (∫ x in radiusSlab h (c + (j : ℝ) / 2), g x) ≤
      B * (∫ x in radiusSlab h (c + (j : ℝ) / 2), f x)) :
    IntegrableOn g (Lemma02RampCancellation.rampSlab h univ) ∧
      (∫ x in Lemma02RampCancellation.rampSlab h univ, g x) ≤ 5 * B * ∫ x, f x := by
  let ν (j : ℤ) := (volume : Measure Cartesian).restrict (radiusSlab h (c + (j : ℝ) / 2))
  obtain ⟨hSummable, hBound⟩ := sum_halfStep_slab_energy_le hh hUp c hf hf₀
  have hSummableG : Summable fun j : ℤ => ∫ x, g x ∂ν j :=
    Summable.of_nonneg_of_le (fun _ => integral_nonneg hg₀) hLocal (hSummable.mul_left B)
  have hNorm (x : Cartesian) : ‖g x‖ = g x := by rw [Real.norm_eq_abs, abs_of_nonneg (hg₀ x)]
  have hSumG : Integrable g (Measure.sum ν) :=
    integrable_sum_measure hg (by simpa only [hNorm] using hSummableG)
  have hCover : (volume : Measure Cartesian).restrict (Lemma02RampCancellation.rampSlab h univ) ≤
      Measure.sum ν := by
    rw [← iUnion_halfStep_slabs hLo c]
    exact Measure.restrict_iUnion_le
  refine ⟨hSumG.mono_measure hCover, ?_⟩
  calc
    _ ≤ ∫ x, g x ∂Measure.sum ν := integral_mono_measure hCover (Filter.Eventually.of_forall hg₀) hSumG
    _ = ∑' j : ℤ, ∫ x, g x ∂ν j := integral_sum_measure hSumG
    _ ≤ B * (∑' j : ℤ, ∫ x, f x ∂ν j) := by
      rw [← tsum_mul_left]
      exact hSummableG.tsum_le_tsum hLocal (hSummable.mul_left B)
    _ ≤ B * (5 * ∫ x, f x) := mul_le_mul_of_nonneg_left hBound hB
    _ = _ := by ring

private theorem dist_le_sum_steps {E : Type*} [PseudoMetricSpace E] (a : ℕ → E) (k : ℕ) :
    dist (a k) (a 0) ≤ ∑ i ∈ Finset.range k, dist (a (i + 1)) (a i) := by
  induction k with
  | zero => simp
  | succ k ih =>
      calc
        _ ≤ dist (a (k + 1)) (a k) + dist (a k) (a 0) := dist_triangle _ _ _
        _ ≤ _ := by
          rw [Finset.sum_range_succ, add_comm (dist (a (k + 1)) (a k)) (dist (a k) (a 0))]
          exact add_le_add ih le_rfl

/-- Cauchy–Schwarz along the chain gives a linear bound on the squared distance at each slab. -/
theorem translation_sq_le_of_steps {E : Type*} [PseudoMetricSpace E] (a : ℕ → E)
    {e : ℕ → ℝ} (he : ∀ k, 0 ≤ e k) {A : ℝ} (hA : 0 ≤ A)
    (hStep : ∀ k, dist (a (k + 1)) (a k) ^ 2 ≤ A * (e k + e (k + 1)))
    {k N : ℕ} (hk : k < N) :
    dist (a k) (a 0) ^ 2 ≤ 2 * A * (N : ℝ) * ∑ i ∈ Finset.range N, e i := by
  have hBudget {j : ℕ} (hj : j ≤ N) :
      (∑ i ∈ Finset.range j, e i) ≤ ∑ i ∈ Finset.range N, e i :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hj) (by intro i _ _; exact he i)
  have hShifted : (∑ i ∈ Finset.range k, e (i + 1)) ≤ ∑ i ∈ Finset.range N, e i := by
    have hs := hBudget (Nat.succ_le_of_lt hk)
    rw [Finset.sum_range_succ'] at hs
    linarith only [he 0, hs]
  have hSteps : (∑ i ∈ Finset.range k, dist (a (i + 1)) (a i) ^ 2) ≤
      2 * A * ∑ i ∈ Finset.range N, e i := by
    calc
      _ ≤ ∑ i ∈ Finset.range k, A * (e i + e (i + 1)) := Finset.sum_le_sum fun i _ => hStep i
      _ = A * ((∑ i ∈ Finset.range k, e i) + ∑ i ∈ Finset.range k, e (i + 1)) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib]
      _ ≤ A * ((∑ i ∈ Finset.range N, e i) + ∑ i ∈ Finset.range N, e i) :=
        mul_le_mul_of_nonneg_left (add_le_add (hBudget hk.le) hShifted) hA
      _ = _ := by ring
  have hCauchy := sq_sum_le_card_mul_sum_sq (s := Finset.range k) (f := fun i => dist (a (i + 1)) (a i))
  rw [Finset.card_range] at hCauchy
  calc
    _ ≤ (∑ i ∈ Finset.range k, dist (a (i + 1)) (a i)) ^ 2 :=
      (sq_le_sq₀ dist_nonneg (Finset.sum_nonneg fun _ _ => dist_nonneg)).2 (dist_le_sum_steps a k)
    _ ≤ (k : ℝ) * ∑ i ∈ Finset.range k, dist (a (i + 1)) (a i) ^ 2 := hCauchy
    _ ≤ (N : ℝ) * (2 * A * ∑ i ∈ Finset.range N, e i) :=
      mul_le_mul (by exact_mod_cast hk.le) hSteps (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
    _ = _ := by ring

private theorem translated_slab_integral_le {X E : Type*} [MeasurableSpace X] [PseudoMetricSpace E]
    {μ : Measure X} {S : Set X} (hS : μ S < ∞) {w : X → E} {a b : E}
    (ha : IntegrableOn (fun x => dist (w x) a ^ 2) S μ)
    (hb : IntegrableOn (fun x => dist (w x) b ^ 2) S μ) :
    (∫ x in S, dist (w x) b ^ 2 ∂μ) ≤
      2 * ((∫ x in S, dist (w x) a ^ 2 ∂μ) + μ.real S * dist a b ^ 2) := by
  let : IsFiniteMeasure (μ.restrict S) := isFiniteMeasure_restrict.mpr hS.ne
  calc
    _ ≤ ∫ x in S, 2 * (dist (w x) a ^ 2 + dist a b ^ 2) ∂μ :=
      integral_mono hb ((ha.add (integrable_const _)).const_mul 2) fun x => dist_sq_le_two_add (w x) a b
    _ = _ := by rw [integral_const_mul, integral_add ha (integrable_const _), setIntegral_const, smul_eq_mul]

/-- A common translation costs at most quadratic growth in the number of slabs for squared norms.
The same bound applies to bulk volume and to wall measure. -/
theorem sum_slab_integrals_after_central_translation {X E : Type*}
    [MeasurableSpace X] [PseudoMetricSpace E] {μ : Measure X} (S : ℕ → Set X)
    (w : X → E) (a : ℕ → E) (N : ℕ) {e : ℕ → ℝ} (he : ∀ k, 0 ≤ e k)
    {A B V : ℝ} (hA : 0 ≤ A) (hV : 0 ≤ V)
    (hStep : ∀ k, dist (a (k + 1)) (a k) ^ 2 ≤ A * (e k + e (k + 1)))
    (hFinite : ∀ k < N, μ (S k) < ∞) (hMass : ∀ k < N, μ.real (S k) ≤ V)
    (hInt : ∀ k < N, IntegrableOn (fun x => dist (w x) (a k) ^ 2) (S k) μ)
    (hInt₀ : ∀ k < N, IntegrableOn (fun x => dist (w x) (a 0) ^ 2) (S k) μ)
    (hLocal : ∀ k < N, (∫ x in S k, dist (w x) (a k) ^ 2 ∂μ) ≤ B * e k) :
    (∑ k ∈ Finset.range N, ∫ x in S k, dist (w x) (a 0) ^ 2 ∂μ) ≤
      (2 * B + 4 * V * A * (N : ℝ) ^ 2) * ∑ k ∈ Finset.range N, e k := by
  let D := 2 * A * (N : ℝ) * ∑ k ∈ Finset.range N, e k
  have hLocal' (k : ℕ) (hk : k < N) :
      (∫ x in S k, dist (w x) (a 0) ^ 2 ∂μ) ≤ 2 * (B * e k + V * D) := by
    have hDist : dist (a k) (a 0) ^ 2 ≤ D := translation_sq_le_of_steps a he hA hStep hk
    exact (translated_slab_integral_le (hFinite k hk) (hInt k hk) (hInt₀ k hk)).trans
      (mul_le_mul_of_nonneg_left (add_le_add (hLocal k hk)
        (mul_le_mul (hMass k hk) hDist (sq_nonneg _) hV)) (by norm_num))
  calc
    _ ≤ ∑ k ∈ Finset.range N, 2 * (B * e k + V * D) :=
      Finset.sum_le_sum fun k hk => hLocal' k (Finset.mem_range.mp hk)
    _ = _ := by
      simp only [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      dsimp [D]
      ring

end

end DropFormation.Manuscript.AppC.Lemma03SlabMean
