import DropFormation.Manuscript.AppA.Lemma01DivergenceInverse
import DropFormation.Manuscript.AppA.Lemma02DivergenceAdapter
import DropFormation.Manuscript.AppA.Lemma02UniformChartKorn
import DropFormation.Manuscript.AppB.Lemma01UniformPiola
import DropFormation.Manuscript.AppB.Lemma01UniformPiolaGraph
import DropFormation.Manuscript.AppB.Lemma01UniformSlabChart

/-!
# The uniform mean-zero divergence lift on the unit graph slab

The lift starts on the fixed cylinder. Pullback of its scalar datum and
Piola transport of the resulting velocity have operator bounds depending
only on the profile's first and second derivative bounds on the interval.
-/

namespace DropFormation.Manuscript.AppB.Lemma01GraphSlabInverse

open Bornology MeasureTheory Set
open AppA.Lemma01DivergenceInverse AppA.Lemma01MeanZeroInverse AppA.Lemma01Piola
open AppA.Lemma01PiolaCommute AppA.Lemma01ZeroTraceGraph AppA.Lemma03LocalMollify
open AppA.Lemma02DivergenceAdapter AppA.Lemma02UniformChartKorn AppA.Lemma02WeakKorn AppA.Lemma02ZeroTrace
open Lemma01UniformPiola Lemma01UniformPiolaGraph Lemma01UniformSlabChart ScreenedPressureSlab

private abbrev referenceSlab : Set Cartesian := unitSlab (fun _ => (1 : ℝ)) 1

private theorem referenceSlab_open : IsOpen referenceSlab :=
  isOpen_unitSlab fun _ _ => continuousAt_const

private theorem referenceSlab_bounded : IsBounded referenceSlab :=
  isBounded_unitSlab (by norm_num) (fun _ _ => by norm_num)

private theorem referenceSlab_nonempty : referenceSlab.Nonempty :=
  ⟨0, closedBall_subset_unitSlab (by norm_num) (fun _ _ => by norm_num)
    (Metric.mem_closedBall_self (by norm_num))⟩

set_option maxHeartbeats 1500000 in
/-- The mean-zero right inverse from the fixed cylinder has a common norm on the physical slabs. -/
theorem exists_uniform_meanZeroGraphSlabLift (K : ℝ) (hK : 0 ≤ K) :
    ∃ B₀ ≥ 0, ∀ {h : ℝ → ℝ}, ContDiff ℝ 2 h → (∀ z, 0 < h z) →
      (∀ z ∈ Ioo (-1 : ℝ) 1, (9 / 10 : ℝ) ≤ h z ∧ h z ≤ 11 / 10) →
      (∀ z ∈ Ioo (-1 : ℝ) 1, |deriv h z| ≤ K) →
      (∀ z ∈ Ioo (-1 : ℝ) 1, |deriv (deriv h) z| ≤ K) →
      ∃ hB : IsBounded (unitSlab h 1),
        ∃ B : meanZeroL2 (unitSlab h 1) hB →L[ℝ] zeroTraceGraph (unitSlab h 1),
          (∀ q, restrictedDivergence (unitSlab h 1) (B q) = (q : Lp ℝ 2 (volume.restrict (unitSlab h 1)))) ∧
          ‖B‖ ≤ B₀ := by
  let U := referenceSlab
  have hOpen : IsOpen U := referenceSlab_open
  have hBound : IsBounded U := referenceSlab_bounded
  have hNonempty : U.Nonempty := referenceSlab_nonempty
  have hStar (x : Cartesian) (hx : x ∈ Metric.ball 0 (1 / 4)) : StarConvex ℝ x U :=
    starConvex_unitSlab_of_deriv (by norm_num) (by norm_num) (fun _ _ => by norm_num)
      (fun _ _ => by fun_prop) (fun _ _ => by simp) (Metric.ball_subset_closedBall hx)
  obtain ⟨_, _, hInverse⟩ := exists_meanZeroDivergenceLift
  obtain ⟨B, _, hB, _⟩ := hInverse hOpen hBound hNonempty 0 (ρ := 1 / 4) (by norm_num) hStar
  obtain ⟨R, hR, hChart⟩ := exists_uniform_slab_graphChart_derivatives K hK
  obtain ⟨_, _, M, hM, hCoefficients⟩ := exists_uniform_piola_coefficients R hR
  obtain ⟨C, hC, hSmooth⟩ := exists_uniform_pushVelocity_squaredH1 R hR
  let B₀ := Real.sqrt (3 * C) * (‖B‖ * Real.sqrt M)
  refine ⟨B₀, by dsimp only [B₀]; positivity, ?_⟩
  intro h hReg hPos hHeight hSlope hCurvature
  obtain ⟨F, hF, hI, hImage, hForward, hBackward⟩ := hChart h hReg hPos hHeight hSlope hCurvature
  have hI₁ : ContDiff ℝ 1 F.symm := hI.of_le (by norm_num)
  have hImageBound : IsBounded (F '' U) := by
    rw [hImage]
    exact isBounded_unitSlab (by norm_num) (fun z hz => (hHeight z hz).2)
  have hUpper (x : Cartesian) (hx : x ∈ U) : jacobian F x ≤ M :=
    (hCoefficients F U hF hI hForward hBackward x hx).2.1
  have hPush := norm_pushVelocityGraph_le_of_smooth_bound F hF hI₁ hOpen.measurableSet
    hBound.isCompact_closure hNonempty hC (hSmooth F hOpen.measurableSet hF hI hForward hBackward)
  obtain ⟨B', hSolution, hB'⟩ := exists_cutDomain_meanZeroDivergenceLift_bound F hF hI₁
    hOpen hBound hBound.isCompact_closure hNonempty hImageBound hM hUpper hPush B hB
  have hFinal : ∃ hB : IsBounded (F '' U), ∃ B' : meanZeroL2 (F '' U) hB →L[ℝ] zeroTraceGraph (F '' U),
      (∀ q, restrictedDivergence (F '' U) (B' q) = (q : Lp ℝ 2 (volume.restrict (F '' U)))) ∧ ‖B'‖ ≤ B₀ :=
    ⟨hImageBound, B', hSolution, hB'⟩
  rwa [hImage] at hFinal

set_option maxHeartbeats 1400000 in
/-- The transported divergence inverse supplies the uniform first Korn inequality on these slabs. -/
theorem exists_uniform_firstKorn_graphSlab (K : ℝ) (hK : 0 ≤ K) :
    ∃ C > 0, ∀ {h : ℝ → ℝ}, ContDiff ℝ 2 h → (∀ z, 0 < h z) →
      (∀ z ∈ Ioo (-1 : ℝ) 1, (9 / 10 : ℝ) ≤ h z ∧ h z ≤ 11 / 10) →
      (∀ z ∈ Ioo (-1 : ℝ) 1, |deriv h z| ≤ K) →
      (∀ z ∈ Ioo (-1 : ℝ) 1, |deriv (deriv h) z| ≤ K) →
      ∀ {W : Cartesian → Cartesian} {D : Cartesian → Cartesian →L[ℝ] Cartesian},
        WeakDerivative volume (unitSlab h 1) W D →
      ∀ (hW : MemLp W 2 (volume.restrict (unitSlab h 1))) (hD : MemLp D 2 (volume.restrict (unitSlab h 1))),
        ‖hW.toLp W‖ + ‖hD.toLp D‖ ≤ C * (‖strainLp (unitSlab h 1) (hD.toLp D)‖ + ‖hW.toLp W‖) := by
  let U := referenceSlab
  have hU := referenceSlab_open
  have hUb := referenceSlab_bounded
  let _ : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.mpr hUb.measure_lt_top.ne
  obtain ⟨R, hR, hChart⟩ := exists_uniform_slab_graphChart_derivatives K hK
  obtain ⟨B₀, hB₀, hInverse⟩ := exists_uniform_meanZeroGraphSlabLift K hK
  obtain ⟨C, hC, hKorn⟩ := exists_uniform_weak_korn_chart hU hUb referenceSlab_nonempty hB₀ hR
  refine ⟨C, hC, ?_⟩
  intro h hReg hPos hHeight hSlope hCurvature
  obtain ⟨F, hF, hI, hImage, hForward, hBackward⟩ := hChart h hReg hPos hHeight hSlope hCurvature
  have hImageBound : IsBounded (F '' U) := by
    rw [hImage]
    exact isBounded_unitSlab (by norm_num) (fun z hz => (hHeight z hz).2)
  let _ : IsFiniteMeasure (volume.restrict (F '' U)) :=
    isFiniteMeasure_restrict.mpr hImageBound.measure_lt_top.ne
  obtain ⟨hB, B, hBRight, hBNorm⟩ := hInverse hReg hPos hHeight hSlope hCurvature
  have hOpen : IsOpen (unitSlab h 1) := isOpen_unitSlab (fun _ _ => hReg.continuous.continuousAt)
  let _ : IsFiniteMeasure (volume.restrict (unitSlab h 1)) := isFiniteMeasure_restrict.mpr hB.measure_lt_top.ne
  have hLift : HasZeroTraceDivergenceLift (unitSlab h 1) B₀ :=
    hasZeroTraceDivergenceLift_of_restricted_inverse hOpen hB B hBRight fun q =>
      ((norm_jetGradient_le (B q)).trans (B.le_opNorm q)).trans
        (mul_le_mul_of_nonneg_right hBNorm (norm_nonneg _))
  have hLiftImage : HasZeroTraceDivergenceLift (F '' U) B₀ := by
    unfold HasZeroTraceDivergenceLift
    rw [hImage]
    exact hLift
  have hResult := @hKorn F inferInstance hF hI hForward hBackward hLiftImage
  rwa [hImage] at hResult

end DropFormation.Manuscript.AppB.Lemma01GraphSlabInverse
