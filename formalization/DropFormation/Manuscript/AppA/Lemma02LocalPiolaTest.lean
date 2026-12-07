import DropFormation.Manuscript.AppA.Lemma01ZeroTraceGraph
import DropFormation.Manuscript.AppA.Lemma02LocalChartJacobian

/-!
Piola transport of compactly supported (C^1) tests under a local
coordinate chart. The transported test is extended by zero across the
target boundary, away from its compact support.
-/

open Filter Function MeasureTheory Set
open scoped InnerProductSpace Topology

namespace DropFormation.Manuscript.AppA.Lemma02LocalPiolaTest

open Lemma01Piola Lemma01ZeroTraceGraph Lemma02LocalChartJacobian

/-- The Piola coefficient on the source of a local chart. -/
noncomputable def localPiolaCoefficient (F : OpenPartialHomeomorph Cartesian Cartesian)
    (x : Cartesian) : Cartesian →L[ℝ] Cartesian :=
  (localJacobian F x)⁻¹ • fderiv ℝ F x

/-- Push a field to the target and extend it by zero. -/
noncomputable def localPiolaPush (F : OpenPartialHomeomorph Cartesian Cartesian)
    (w : Cartesian → Cartesian) : Cartesian → Cartesian :=
  F.target.indicator (fun y => localPiolaCoefficient F (F.symm y) (w (F.symm y)))

theorem localPiolaPush_apply_image (F : OpenPartialHomeomorph Cartesian Cartesian)
    (w : Cartesian → Cartesian) {x : Cartesian} (hx : x ∈ F.source) :
    localPiolaPush F w (F x) = localPiolaCoefficient F x (w x) := by
  rw [localPiolaPush, indicator_of_mem (F.map_source hx), F.left_inv hx]

private theorem support_localPiolaPush_subset (F : OpenPartialHomeomorph Cartesian Cartesian)
    (w : Cartesian → Cartesian) : support (localPiolaPush F w) ⊆ F '' tsupport w := by
  intro y hy
  have hTarget : y ∈ F.target := by
    by_contra h
    exact hy (indicator_of_notMem h _)
  have hSupp : F.symm y ∈ tsupport w := by
    apply subset_tsupport
    intro hz
    exact hy (by simp only [localPiolaPush, indicator_of_mem hTarget, hz, map_zero])
  exact ⟨F.symm y, hSupp, F.right_inv hTarget⟩

private theorem compact_localPiolaPush (F : OpenPartialHomeomorph Cartesian Cartesian)
    {w : Cartesian → Cartesian} (hwK : HasCompactSupport w) (hwU : tsupport w ⊆ F.source) :
    HasCompactSupport (localPiolaPush F w) ∧ tsupport (localPiolaPush F w) ⊆ F.target := by
  have hImage : IsCompact (F '' tsupport w) := hwK.image_of_continuousOn (F.continuousOn.mono hwU)
  have hSupp : tsupport (localPiolaPush F w) ⊆ F '' tsupport w :=
    closure_minimal (support_localPiolaPush_subset F w) hImage.isClosed
  exact ⟨hImage.of_isClosed_subset (isClosed_tsupport _) hSupp, hSupp.trans
    (fun y ⟨x, hx, hEq⟩ => hEq ▸ F.map_source (hwU hx))⟩

theorem contDiffOn_localPiolaCoefficient (F : OpenPartialHomeomorph Cartesian Cartesian)
    (hF : ContDiffOn ℝ 2 F F.source) (hI : ContDiffOn ℝ 1 F.symm F.target) :
    ContDiffOn ℝ 1 (localPiolaCoefficient F) F.source := by
  intro x hx
  have hJ : ContDiffAt ℝ 1 (localJacobian F) x :=
    ((contDiffOn_localJacobian F hF hI) x hx).contDiffAt (F.open_source.mem_nhds hx)
  have hInv : ContDiffAt ℝ 1 (fun y => (localJacobian F y)⁻¹) x :=
    hJ.inv (localJacobian_pos F (hF.of_le (by norm_num)) hI hx).ne'
  have hFD : ContDiffAt ℝ 1 (fderiv ℝ F) x :=
    ((hF x hx).contDiffAt (F.open_source.mem_nhds hx)).fderiv_right (by norm_num)
  exact (hInv.smul hFD).contDiffWithinAt

/-- A compactly supported test in the source remains a compactly
supported (C^1) test after transport to the target. -/
theorem localPiolaPush_testField (F : OpenPartialHomeomorph Cartesian Cartesian)
    (hF : ContDiffOn ℝ 2 F F.source) (hI : ContDiffOn ℝ 1 F.symm F.target)
    {w : Cartesian → Cartesian} (hw : ContDiff ℝ 1 w)
    (hwK : HasCompactSupport w) (hwU : tsupport w ⊆ F.source) :
    ContDiff ℝ 1 (localPiolaPush F w) ∧ HasCompactSupport (localPiolaPush F w) ∧
      tsupport (localPiolaPush F w) ⊆ F.target := by
  obtain ⟨hCompact, hSupport⟩ := compact_localPiolaPush F hwK hwU
  refine ⟨contDiff_iff_contDiffAt.2 fun y => ?_, hCompact, hSupport⟩
  by_cases hy : y ∈ F.target
  · have hC : ContDiffAt ℝ 1 (localPiolaCoefficient F) (F.symm y) :=
      ((contDiffOn_localPiolaCoefficient F hF hI) _ (F.map_target hy)).contDiffAt
        (F.open_source.mem_nhds (F.map_target hy))
    have hwAt : ContDiffAt ℝ 1 w (F.symm y) := hw.contDiffAt
    have hIAt : ContDiffAt ℝ 1 F.symm y := (hI y hy).contDiffAt (F.open_target.mem_nhds hy)
    have hRaw : ContDiffAt ℝ 1 (fun z => localPiolaCoefficient F (F.symm z) (w (F.symm z))) y :=
      (hC.clm_apply hwAt).comp y hIAt
    exact hRaw.congr_of_eventuallyEq (Filter.eventually_of_mem (F.open_target.mem_nhds hy)
      fun z hz => indicator_of_mem hz _)
  · have hZero : localPiolaPush F w =ᶠ[𝓝 y] 0 :=
      notMem_tsupport_iff_eventuallyEq.mp (fun h => hy (hSupport h))
    exact contDiffAt_const.congr_of_eventuallyEq hZero

/-- Linear transport of the dense compactly supported zero-trace fields. -/
noncomputable def localPiolaPushTests (F : OpenPartialHomeomorph Cartesian Cartesian)
    (hF : ContDiffOn ℝ 2 F F.source) (hI : ContDiffOn ℝ 1 F.symm F.target) :
    zeroTraceTestFields F.source →ₗ[ℝ] zeroTraceTestFields F.target where
  toFun w := ⟨localPiolaPush F w, localPiolaPush_testField F hF hI w.2.1 w.2.2.1 w.2.2.2⟩
  map_add' v w := by
    apply Subtype.ext
    funext y
    by_cases hy : y ∈ F.target <;> simp [localPiolaPush, hy]
  map_smul' c w := by
    apply Subtype.ext
    funext y
    by_cases hy : y ∈ F.target <;> simp [localPiolaPush, hy]

private noncomputable def pullLocalTest (F : OpenPartialHomeomorph Cartesian Cartesian)
    (φ : Cartesian → ℝ) : Cartesian → ℝ := F.source.indicator (φ ∘ F)

private theorem pullLocalTest_regular (F : OpenPartialHomeomorph Cartesian Cartesian)
    (hF : ContDiffOn ℝ 1 F F.source) {φ : Cartesian → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hφK : HasCompactSupport φ) (hφV : tsupport φ ⊆ F.target) :
    ContDiff ℝ 1 (pullLocalTest F φ) ∧ HasCompactSupport (pullLocalTest F φ) ∧
      tsupport (pullLocalTest F φ) ⊆ F.source := by
  have hImage : IsCompact (F.symm '' tsupport φ) :=
    hφK.image_of_continuousOn (F.symm.continuousOn.mono hφV)
  have hSupp : tsupport (pullLocalTest F φ) ⊆ F.symm '' tsupport φ := by
    refine closure_minimal (fun x hx => ?_) hImage.isClosed
    have hSrc : x ∈ F.source := by
      by_contra h
      exact hx (indicator_of_notMem h _)
    have hIn : F x ∈ tsupport φ := subset_tsupport φ (fun he => hx (by
      simp only [pullLocalTest, indicator_of_mem hSrc, Function.comp_apply, he]))
    exact ⟨F x, hIn, F.left_inv hSrc⟩
  have hSupport : tsupport (pullLocalTest F φ) ⊆ F.source := hSupp.trans
    (fun y ⟨x, hx, hEq⟩ => hEq ▸ F.map_target (hφV hx))
  refine ⟨contDiff_iff_contDiffAt.2 fun x => ?_, hImage.of_isClosed_subset (isClosed_tsupport _) hSupp,
    hSupport⟩
  by_cases hx : x ∈ F.source
  · have hAt : ContDiffAt ℝ 1 (φ ∘ F) x :=
      hφ.contDiffAt.comp x ((hF x hx).contDiffAt (F.open_source.mem_nhds hx))
    exact hAt.congr_of_eventuallyEq (Filter.eventually_of_mem (F.open_source.mem_nhds hx)
      fun y hy => indicator_of_mem hy _)
  · exact contDiffAt_const.congr_of_eventuallyEq
      (notMem_tsupport_iff_eventuallyEq.mp (fun h => hx (hSupport h)))

set_option maxHeartbeats 1000000 in
/-- The weak divergence identity on the source and target of the local
chart. The scalar test is pulled back with compact support in the source. -/
theorem weakDivergence_localPiolaPush (F : OpenPartialHomeomorph Cartesian Cartesian)
    (hF : ContDiffOn ℝ 1 F F.source) (hI : ContDiffOn ℝ 1 F.symm F.target)
    (w : Cartesian → Cartesian) (q : Cartesian → ℝ)
    (hWeak : WeakDivergence F.source w (fun x => localJacobian F x * q (F x))) :
    WeakDivergence F.target (localPiolaPush F w) q := by
  intro φ hφ hφK hφV
  let ψ := pullLocalTest F φ
  obtain ⟨hψ, hψK, hψU⟩ := pullLocalTest_regular F hF hφ hφK hφV
  have hFD (x : Cartesian) (hx : x ∈ F.source) : HasFDerivAt F (fderiv ℝ F x) x :=
    (((hF x hx).contDiffAt (F.open_source.mem_nhds hx)).differentiableAt one_ne_zero).hasFDerivAt
  have hGradient (x : Cartesian) (hx : x ∈ F.source) :
      ⟪fderiv ℝ F x (w x), gradient φ (F x)⟫_ℝ = ⟪w x, gradient ψ x⟫_ℝ := by
    rw [real_inner_comm (gradient φ (F x)) _, real_inner_comm (gradient ψ x) _,
      inner_gradient_left, inner_gradient_left]
    have hComp := ((hφ.differentiable one_ne_zero (F x)).hasFDerivAt).comp x (hFD x hx)
    have hEq : ψ =ᶠ[𝓝 x] φ ∘ F :=
      Filter.eventually_of_mem (F.open_source.mem_nhds hx) fun _ hy => indicator_of_mem hy _
    exact congrArg (fun A : Cartesian →L[ℝ] ℝ => A (w x))
      (hComp.congr_of_eventuallyEq hEq).fderiv.symm
  have hCov (g : Cartesian → ℝ) : (∫ y in F.target, g y) =
      ∫ x in F.source, localJacobian F x * g (F x) := by
    simpa only [localJacobian, smul_eq_mul] using
      integral_target_eq_integral_abs_det_fderiv_smul (volume : Measure Cartesian) hFD g
  calc
    (∫ y in F.target, ⟪localPiolaPush F w y, gradient φ y⟫_ℝ) =
        ∫ x in F.source, localJacobian F x * ⟪localPiolaPush F w (F x), gradient φ (F x)⟫_ℝ :=
      hCov _
    _ = ∫ x in F.source, ⟪w x, gradient ψ x⟫_ℝ := by
      apply setIntegral_congr_fun F.open_source.measurableSet
      intro x hx
      dsimp only
      rw [localPiolaPush_apply_image F w hx, localPiolaCoefficient, smul_apply,
        real_inner_smul_left, ← mul_assoc, mul_inv_cancel₀ (localJacobian_pos F hF hI hx).ne',
        one_mul, hGradient x hx]
    _ = -(∫ x in F.source, (localJacobian F x * q (F x)) * ψ x) := hWeak ψ hψ hψK hψU
    _ = -(∫ y in F.target, q y * φ y) := by
      rw [hCov (fun y => q y * φ y)]
      congr 1
      apply setIntegral_congr_fun F.open_source.measurableSet
      intro x hx
      dsimp only
      rw [show ψ x = φ (F x) from indicator_of_mem hx _]
      exact mul_assoc _ _ _

end DropFormation.Manuscript.AppA.Lemma02LocalPiolaTest
