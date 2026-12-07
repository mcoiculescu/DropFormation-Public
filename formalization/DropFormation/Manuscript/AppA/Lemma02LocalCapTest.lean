import DropFormation.Manuscript.AppA.Lemma02ChartKorn
import DropFormation.Manuscript.AppA.Lemma02LocalChartJacobian
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
Transport of the normalized Korn test on a local cap chart. The test is
supported inside the source cap, so its inverse-Jacobian density on the
target cap extends by zero to a global C¹ test.
-/

open ContinuousLinearMap Filter MeasureTheory Metric Set
open scoped ENNReal Topology

namespace DropFormation.Manuscript.AppA.Lemma02LocalCapTest

open Lemma01Piola Lemma02ChartKorn Lemma02LocalChartJacobian
open Lemma02WeakKorn Lemma02ZeroTrace Lemma03LocalMollify

/-- Push the reference test forward as a scalar density and extend by zero
off the chart target. -/
noncomputable def pushLocalTestDensity (F : OpenPartialHomeomorph Cartesian Cartesian)
    (ψ : Cartesian → ℝ) : Cartesian → ℝ :=
  F.target.indicator (fun y => localJacobian F.symm y * ψ (F.symm y))

private theorem eventuallyEq_pushLocalTestDensity (F : OpenPartialHomeomorph Cartesian Cartesian)
    (ψ : Cartesian → ℝ) {y : Cartesian} (hy : y ∈ F.target) :
    pushLocalTestDensity F ψ =ᶠ[𝓝 y] fun z => localJacobian F.symm z * ψ (F.symm z) :=
  (F.open_target.eventually_mem hy).mono fun _ hz => indicator_of_mem hz _

private theorem isCompact_image_test_support (F : OpenPartialHomeomorph Cartesian Cartesian)
    {ψ : Cartesian → ℝ} (hψc : HasCompactSupport ψ) (hψS : tsupport ψ ⊆ F.source) :
    IsCompact (F '' tsupport ψ) :=
  hψc.image_of_continuousOn (F.continuousOn.mono hψS)

theorem tsupport_pushLocalTestDensity_subset (F : OpenPartialHomeomorph Cartesian Cartesian)
    {ψ : Cartesian → ℝ} (hψc : HasCompactSupport ψ) (hψS : tsupport ψ ⊆ F.source) :
    tsupport (pushLocalTestDensity F ψ) ⊆ F '' tsupport ψ := by
  refine closure_minimal ?_ (isCompact_image_test_support F hψc hψS).isClosed
  intro y hy
  have hy' : y ∈ F.target := by
    by_contra hOutside
    exact hy (indicator_of_notMem hOutside _)
  refine ⟨F.symm y, subset_tsupport ψ ?_, F.right_inv hy'⟩
  intro hZero
  exact hy (by simp [pushLocalTestDensity, hy', hZero])

theorem hasCompactSupport_pushLocalTestDensity (F : OpenPartialHomeomorph Cartesian Cartesian)
    {ψ : Cartesian → ℝ} (hψc : HasCompactSupport ψ) (hψS : tsupport ψ ⊆ F.source) :
    HasCompactSupport (pushLocalTestDensity F ψ) :=
  (isCompact_image_test_support F hψc hψS).of_isClosed_subset isClosed_closure
    (tsupport_pushLocalTestDensity_subset F hψc hψS)

theorem tsupport_pushLocalTestDensity_target (F : OpenPartialHomeomorph Cartesian Cartesian)
    {ψ : Cartesian → ℝ} (hψc : HasCompactSupport ψ) (hψS : tsupport ψ ⊆ F.source) :
    tsupport (pushLocalTestDensity F ψ) ⊆ F.target := by
  refine (tsupport_pushLocalTestDensity_subset F hψc hψS).trans ?_
  rintro _ ⟨x, hx, rfl⟩
  exact F.map_source (hψS hx)

theorem contDiff_pushLocalTestDensity (F : OpenPartialHomeomorph Cartesian Cartesian)
    (hI : ContDiffOn ℝ 1 F.symm F.target)
    (hJ : ContDiffOn ℝ 1 (localJacobian F.symm) F.target)
    {ψ : Cartesian → ℝ} (hψ : ContDiff ℝ 1 ψ) (hψc : HasCompactSupport ψ)
    (hψS : tsupport ψ ⊆ F.source) : ContDiff ℝ 1 (pushLocalTestDensity F ψ) := by
  have hRaw : ContDiffOn ℝ 1 (fun y => localJacobian F.symm y * ψ (F.symm y)) F.target :=
    hJ.mul (hψ.fun_comp_contDiffOn hI)
  refine contDiff_iff_contDiffAt.2 fun y => ?_
  by_cases hy : y ∈ F.target
  · exact ((hRaw y hy).contDiffAt (F.open_target.mem_nhds hy)).congr_of_eventuallyEq
      (eventuallyEq_pushLocalTestDensity F ψ hy)
  · have hySupp : y ∉ tsupport (pushLocalTestDensity F ψ) :=
      fun h => hy (tsupport_pushLocalTestDensity_target F hψc hψS h)
    have hZero : pushLocalTestDensity F ψ =ᶠ[𝓝 y] 0 :=
      notMem_tsupport_iff_eventuallyEq.mp hySupp
    exact contDiffAt_const.congr_of_eventuallyEq hZero

theorem integral_pushLocalTestDensity (F : OpenPartialHomeomorph Cartesian Cartesian)
    (hI : ContDiffOn ℝ 1 F.symm F.target) (ψ : Cartesian → ℝ) :
    (∫ y in F.target, pushLocalTestDensity F ψ y) = ∫ x in F.source, ψ x := by
  have hDeriv (y : Cartesian) (hy : y ∈ F.target) :
      HasFDerivAt F.symm (fderiv ℝ F.symm y) y :=
    (((hI y hy).contDiffAt (F.open_target.mem_nhds hy)).differentiableAt one_ne_zero).hasFDerivAt
  calc
    _ = ∫ y in F.target, |(fderiv ℝ F.symm y).det| • ψ (F.symm y) :=
      setIntegral_congr_fun F.open_target.measurableSet fun _ hy => by
        simp only [pushLocalTestDensity, indicator_of_mem hy, localJacobian, smul_eq_mul]
    _ = _ := (integral_target_eq_integral_abs_det_fderiv_smul (f := F.symm) volume hDeriv ψ).symm

private theorem norm_fderiv_pushLocalTestDensity_le
    (F : OpenPartialHomeomorph Cartesian Cartesian) {ψ : Cartesian → ℝ}
    {y : Cartesian} (hy : y ∈ F.target) (hI : DifferentiableAt ℝ F.symm y)
    (hJ : DifferentiableAt ℝ (localJacobian F.symm) y)
    (hψ : DifferentiableAt ℝ ψ (F.symm y)) :
    ‖fderiv ℝ (pushLocalTestDensity F ψ) y‖ ≤
      ‖localJacobian F.symm y‖ * (‖fderiv ℝ ψ (F.symm y)‖ * ‖fderiv ℝ F.symm y‖) +
        ‖ψ (F.symm y)‖ * ‖fderiv ℝ (localJacobian F.symm) y‖ := by
  have hD : HasFDerivAt (pushLocalTestDensity F ψ)
      (localJacobian F.symm y • (fderiv ℝ ψ (F.symm y)).comp (fderiv ℝ F.symm y) +
        ψ (F.symm y) • fderiv ℝ (localJacobian F.symm) y) y :=
    (hJ.hasFDerivAt.mul (hψ.hasFDerivAt.comp y hI.hasFDerivAt)).congr_of_eventuallyEq
      (eventuallyEq_pushLocalTestDensity F ψ hy)
  rw [hD.fderiv]
  refine (norm_add_le _ _).trans ?_
  simp only [norm_smul]
  exact add_le_add (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _)
    (norm_nonneg _)) le_rfl

theorem pushLocalTestDensity_bounds (F : OpenPartialHomeomorph Cartesian Cartesian)
    (hI : ContDiffOn ℝ 1 F.symm F.target)
    (hJ : ContDiffOn ℝ 1 (localJacobian F.symm) F.target)
    {ψ : Cartesian → ℝ} (hψ : ContDiff ℝ 1 ψ)
    {J K I M N : ℝ} (hJ₀ : 0 ≤ J) (hM₀ : 0 ≤ M) (hN₀ : 0 ≤ N)
    (hValue : ∀ x ∈ F.source, ‖ψ x‖ ≤ M)
    (hDerivative : ∀ x ∈ F.source, ‖fderiv ℝ ψ x‖ ≤ N)
    (hJbound : ∀ y ∈ F.target, ‖localJacobian F.symm y‖ ≤ J)
    (hDJbound : ∀ y ∈ F.target, ‖fderiv ℝ (localJacobian F.symm) y‖ ≤ K)
    (hDIbound : ∀ y ∈ F.target, ‖fderiv ℝ F.symm y‖ ≤ I) :
    ∀ y ∈ F.target, ‖pushLocalTestDensity F ψ y‖ ≤ J * M ∧
      ‖fderiv ℝ (pushLocalTestDensity F ψ) y‖ ≤ J * (N * I) + M * K := by
  intro y hy
  have hx := F.map_target hy
  have hY := F.open_target.mem_nhds hy
  constructor
  · rw [(eventuallyEq_pushLocalTestDensity F ψ hy).eq_of_nhds, norm_mul]
    exact mul_le_mul (hJbound y hy) (hValue _ hx) (norm_nonneg _) hJ₀
  · refine (norm_fderiv_pushLocalTestDensity_le F hy
      (((hI y hy).contDiffAt hY).differentiableAt one_ne_zero)
      (((hJ y hy).contDiffAt hY).differentiableAt one_ne_zero)
      (hψ.differentiable one_ne_zero _)).trans ?_
    exact add_le_add
      (mul_le_mul (hJbound y hy)
        (mul_le_mul (hDerivative _ hx) (hDIbound y hy) (norm_nonneg _) hN₀)
        (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hJ₀)
      (mul_le_mul (hValue _ hx) (hDJbound y hy) (norm_nonneg _) hM₀)

/-- The first and second derivative bounds on the chart source control
the Jacobian and its first derivative there. -/
theorem exists_uniform_localJacobian_bounds (R : ℝ) (hR : 0 ≤ R) :
    ∃ J > 0, ∀ (F : OpenPartialHomeomorph Cartesian Cartesian),
      ContDiffOn ℝ 2 F F.source → ContDiffOn ℝ 1 F.symm F.target →
      ∀ x ∈ F.source, ‖fderiv ℝ F x‖ ≤ R → ‖fderiv ℝ (fderiv ℝ F) x‖ ≤ R →
        ‖localJacobian F x‖ ≤ J ∧ ‖fderiv ℝ (localJacobian F) x‖ ≤ J * R := by
  have : FiniteDimensional ℝ (Cartesian →L[ℝ] Cartesian) :=
    FiniteDimensional.of_injective (ContinuousLinearMap.coeLM ℝ) ContinuousLinearMap.coe_injective
  let d := fun A : Cartesian →L[ℝ] Cartesian => A.det
  have hd : ContDiff ℝ 1 d := contDiff_det_cartesian
  let size := fun A : Cartesian →L[ℝ] Cartesian => ‖d A‖ + ‖fderiv ℝ d A‖
  have hSize : Continuous size := hd.continuous.norm.add (hd.continuous_fderiv one_ne_zero).norm
  let S := closedBall (0 : Cartesian →L[ℝ] Cartesian) R
  obtain ⟨a, _, ha⟩ := (isCompact_closedBall (0 : Cartesian →L[ℝ] Cartesian) R).exists_isMaxOn
    (show S.Nonempty from ⟨0, mem_closedBall_self hR⟩) hSize.continuousOn
  let J := 1 + size a
  have hJ : 0 < J := add_pos_of_pos_of_nonneg zero_lt_one
    (add_nonneg (norm_nonneg (d a)) (norm_nonneg (fderiv ℝ d a)))
  refine ⟨J, hJ, ?_⟩
  intro F hF hI x hx hDF hDDF
  let A := fderiv ℝ F x
  have hA : A ∈ S := by
    change dist A 0 ≤ R
    simpa only [dist_zero_right] using hDF
  have hMax : ‖d A‖ + ‖fderiv ℝ d A‖ ≤ size a := ha hA
  have hDet : ‖d A‖ ≤ J := by
    dsimp only [J]
    linarith only [hMax, norm_nonneg (fderiv ℝ d A)]
  have hDetDeriv : ‖fderiv ℝ d A‖ ≤ J := by
    dsimp only [J]
    linarith only [hMax, norm_nonneg (d A)]
  have hF₁ : ContDiffOn ℝ 1 F F.source := hF.of_le (by norm_num)
  have hF' : ContDiffOn ℝ 1 (fderiv ℝ F) F.source :=
    hF.fderiv_of_isOpen F.open_source (by norm_num)
  have hFA : DifferentiableAt ℝ (fderiv ℝ F) x :=
    ((hF' x hx).contDiffAt (F.open_source.mem_nhds hx)).differentiableAt one_ne_zero
  have hD : HasFDerivAt (fun y => d (fderiv ℝ F y))
      ((fderiv ℝ d A).comp (fderiv ℝ (fderiv ℝ F) x)) x :=
    ((hd.differentiable one_ne_zero A).hasFDerivAt).comp x hFA.hasFDerivAt
  have hNZ : d A ≠ 0 := abs_pos.mp (localJacobian_pos F hF₁ hI hx)
  constructor
  · change ‖|d A|‖ ≤ J
    simpa only [Real.norm_eq_abs, abs_abs] using hDet
  · have h := (ContinuousLinearMap.opNorm_comp_le (fderiv ℝ d A)
      (fderiv ℝ (fderiv ℝ F) x)).trans
      (mul_le_mul hDetDeriv hDDF (norm_nonneg _) hJ.le)
    change ‖fderiv ℝ (fun y => |d (fderiv ℝ F y)|) x‖ ≤ J * R
    rcases lt_or_gt_of_ne hNZ with hNeg | hPos
    · rw [(hD.abs_of_neg hNeg).fderiv, norm_neg]
      exact h
    · rw [(hD.abs_of_pos hPos).fderiv]
      exact h

/-- Change of variables controls target volume by the source volume and
the upper Jacobian bound, including finiteness of the target. -/
theorem localChart_target_volume_le (F : OpenPartialHomeomorph Cartesian Cartesian)
    (hF : ContDiffOn ℝ 1 F F.source) {J : ℝ}
    (hJ : ∀ x ∈ F.source, localJacobian F x ≤ J) :
    (volume : Measure Cartesian) F.target ≤ ENNReal.ofReal J * volume F.source := by
  have hDeriv (x : Cartesian) (hx : x ∈ F.source) :
      HasFDerivWithinAt F (fderiv ℝ F x) F.source x := by
    have hAt := (hF x hx).contDiffAt (F.open_source.mem_nhds hx)
    exact (hAt.differentiableAt one_ne_zero).hasFDerivAt.hasFDerivWithinAt
  have hVolume :
      (∫⁻ x in F.source, ENNReal.ofReal (localJacobian F x)) = volume F.target := by
    rw [← F.image_source_eq_target]
    exact lintegral_abs_det_fderiv_eq_addHaar_image volume F.open_source.measurableSet hDeriv F.injOn
  calc
    _ = ∫⁻ x in F.source, ENNReal.ofReal (localJacobian F x) := hVolume.symm
    _ ≤ ∫⁻ _ in F.source, ENNReal.ofReal J :=
      setLIntegral_mono' F.open_source.measurableSet fun x hx => ENNReal.ofReal_le_ofReal (hJ x hx)
    _ = _ := setLIntegral_const _ _

/-- A fixed reference cap admits normalized target tests with a common
bound on the test and its gradient for all local charts satisfying the
inverse derivative bounds. -/
theorem exists_uniform_normalized_local_test {U : Set Cartesian} (hU : IsOpen U)
    (hUb : Bornology.IsBounded U) (hUne : U.Nonempty) {R : ℝ} (hR : 0 ≤ R) :
    ∃ M ≥ 0, ∃ N ≥ 0,
      ∀ (F : OpenPartialHomeomorph Cartesian Cartesian), F.source = U →
        ContDiffOn ℝ 1 F F.source → ContDiffOn ℝ 2 F.symm F.target →
        (∀ y ∈ F.target, ‖fderiv ℝ F.symm y‖ ≤ R ∧
          ‖fderiv ℝ (fderiv ℝ F.symm) y‖ ≤ R) →
        ∃ ψ : Cartesian → ℝ, ContDiff ℝ 1 ψ ∧ HasCompactSupport ψ ∧ tsupport ψ ⊆ F.target ∧
          (∫ y in F.target, ψ y) = 1 ∧
          (∀ y ∈ F.target, ‖ψ y‖ ≤ M) ∧ (∀ y ∈ F.target, ‖fderiv ℝ ψ y‖ ≤ N) := by
  obtain ⟨ψ, hψ, hψc, hψU, hNorm⟩ := exists_normalized_smooth_test hU hUne
  have hψ₁ : ContDiff ℝ 1 ψ := hψ.of_le (by simp)
  let size := fun x : Cartesian => ‖ψ x‖ + ‖fderiv ℝ ψ x‖
  have hSize : Continuous size :=
    hψ₁.continuous.norm.add (hψ₁.continuous_fderiv one_ne_zero).norm
  obtain ⟨x₀, _, hMax⟩ := hUb.isCompact_closure.exists_isMaxOn
    (hUne.mono subset_closure) hSize.continuousOn
  let M₀ := 1 + size x₀
  have hM₀ : 0 ≤ M₀ :=
    add_nonneg zero_le_one (add_nonneg (norm_nonneg _) (norm_nonneg _))
  have hValue (x : Cartesian) (hx : x ∈ U) : ‖ψ x‖ ≤ M₀ := by
    have h := hMax (subset_closure hx)
    change ‖ψ x‖ + ‖fderiv ℝ ψ x‖ ≤ size x₀ at h
    dsimp only [M₀]
    linarith only [h, norm_nonneg (fderiv ℝ ψ x)]
  have hDerivative (x : Cartesian) (hx : x ∈ U) : ‖fderiv ℝ ψ x‖ ≤ M₀ := by
    have h := hMax (subset_closure hx)
    change ‖ψ x‖ + ‖fderiv ℝ ψ x‖ ≤ size x₀ at h
    dsimp only [M₀]
    linarith only [h, norm_nonneg (ψ x)]
  obtain ⟨J, hJ, hJBounds⟩ := exists_uniform_localJacobian_bounds R hR
  refine ⟨J * M₀, mul_nonneg hJ.le hM₀, J * (M₀ * R) + M₀ * (J * R),
    add_nonneg (mul_nonneg hJ.le (mul_nonneg hM₀ hR))
      (mul_nonneg hM₀ (mul_nonneg hJ.le hR)), ?_⟩
  intro F hSource hF hI hBounds
  have hψS : tsupport ψ ⊆ F.source := hSource.symm ▸ hψU
  have hI₁ : ContDiffOn ℝ 1 F.symm F.target := hI.of_le (by norm_num)
  have hJac := contDiffOn_localJacobian F.symm hI hF
  have hInvJ (y : Cartesian) (hy : y ∈ F.target) :
      ‖localJacobian F.symm y‖ ≤ J ∧ ‖fderiv ℝ (localJacobian F.symm) y‖ ≤ J * R :=
    hJBounds F.symm hI hF y hy (hBounds y hy).1 (hBounds y hy).2
  have hTest := pushLocalTestDensity_bounds F hI₁ hJac hψ₁ hJ.le hM₀ hM₀
    (fun x hx => hValue x (hSource ▸ hx)) (fun x hx => hDerivative x (hSource ▸ hx))
    (fun y hy => (hInvJ y hy).1) (fun y hy => (hInvJ y hy).2) (fun y hy => (hBounds y hy).1)
  refine ⟨pushLocalTestDensity F ψ, contDiff_pushLocalTestDensity F hI₁ hJac hψ₁ hψc hψS,
    hasCompactSupport_pushLocalTestDensity F hψc hψS, tsupport_pushLocalTestDensity_target F hψc hψS,
    ?_, fun y hy => (hTest y hy).1, fun y hy => (hTest y hy).2⟩
  rw [integral_pushLocalTestDensity F hI₁, hSource]
  exact hNorm

/-- The local-chart first Korn estimate from common derivatives and a
common zero-trace divergence-lift bound. The same derivative hypotheses
control the volume of every target. -/
theorem exists_uniform_weak_korn_local_chart {U : Set Cartesian} (hU : IsOpen U)
    (hUb : Bornology.IsBounded U) (hUne : U.Nonempty) {B R : ℝ}
    (hB : 0 ≤ B) (hR : 0 ≤ R) :
    ∃ C > 0, ∀ (F : OpenPartialHomeomorph Cartesian Cartesian)
      [IsFiniteMeasure (volume.restrict F.target)],
        F.source = U → ContDiffOn ℝ 2 F F.source → ContDiffOn ℝ 2 F.symm F.target →
        (∀ x ∈ F.source, ‖fderiv ℝ F x‖ ≤ R ∧
          ‖fderiv ℝ (fderiv ℝ F) x‖ ≤ R) →
        (∀ y ∈ F.target, ‖fderiv ℝ F.symm y‖ ≤ R ∧
          ‖fderiv ℝ (fderiv ℝ F.symm) y‖ ≤ R) →
        HasZeroTraceDivergenceLift F.target B →
        ∀ {v : Cartesian → Cartesian} {A : Cartesian → Cartesian →L[ℝ] Cartesian},
          WeakDerivative volume F.target v A →
          ∀ (hv : MemLp v 2 (volume.restrict F.target)) (hA : MemLp A 2 (volume.restrict F.target)),
            ‖hv.toLp v‖ + ‖hA.toLp A‖ ≤
              C * (‖strainLp F.target (hA.toLp A)‖ + ‖hv.toLp v‖) := by
  obtain ⟨M, hM, N, hN, hTest⟩ := exists_uniform_normalized_local_test hU hUb hUne hR
  obtain ⟨J, hJ, hJacBounds⟩ := exists_uniform_localJacobian_bounds R hR
  let V := J * (volume : Measure Cartesian).real U
  have hV : 0 ≤ V := mul_nonneg hJ.le measureReal_nonneg
  have hFiniteSource : (volume : Measure Cartesian) U < ⊤ := hUb.measure_lt_top
  let C := 1 + 81 * B * (1 + M * V) + 9 * (N * V)
  have hFirst : 0 ≤ 81 * B * (1 + M * V) :=
    mul_nonneg (mul_nonneg (by norm_num) hB) (add_nonneg zero_le_one (mul_nonneg hM hV))
  have hLast : 0 ≤ 9 * (N * V) := mul_nonneg (by norm_num) (mul_nonneg hN hV)
  have hC : 0 < C := by dsimp only [C]; linarith only [hFirst, hLast]
  refine ⟨C, hC, ?_⟩
  intro F hFinite hSource hF hI hForward hBounds hLift v A hWeak hv hA
  have hF₁ : ContDiffOn ℝ 1 F F.source := hF.of_le (by norm_num)
  have hI₁ : ContDiffOn ℝ 1 F.symm F.target := hI.of_le (by norm_num)
  have hUpper (x : Cartesian) (hx : x ∈ F.source) : localJacobian F x ≤ J :=
    (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using
      (hJacBounds F hF hI₁ x hx (hForward x hx).1 (hForward x hx).2).1)
  have hMeasure := localChart_target_volume_le F hF₁ hUpper
  rw [hSource] at hMeasure
  have hVolume : (volume : Measure Cartesian).real F.target ≤ V := by
    simpa only [measureReal_def, V, ENNReal.toReal_mul, ENNReal.toReal_ofReal hJ.le] using
      ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hFiniteSource.ne) hMeasure
  obtain ⟨ψ, hψ, hψc, hψTarget, hNorm, hValue, hDerivative⟩ := hTest F hSource hF₁ hI hBounds
  exact weak_korn_of_bounded_c1_test F.open_target hB hM hN hV hLift hψ hψc hψTarget hNorm
    ((norm_oneLp_sq_eq_volume F.target).trans_le hVolume) hValue hDerivative hWeak hv hA

end DropFormation.Manuscript.AppA.Lemma02LocalCapTest
