import DropFormation.Manuscript.AppA.Lemma02LocalPiolaTest

/-!
The squared Sobolev bound for compact tests transported by a local
Piola chart. All coefficient bounds are used inside the source.
-/

open ContinuousLinearMap Filter Function MeasureTheory Set
open scoped Topology

namespace DropFormation.Manuscript.AppA.Lemma02LocalPiolaBounds

open Lemma02LocalChartJacobian Lemma02LocalPiolaTest

private theorem norm_fderiv_localPiolaPush_le (F : OpenPartialHomeomorph Cartesian Cartesian)
    {w : Cartesian → Cartesian} {x : Cartesian} (hx : x ∈ F.source)
    (hw : DifferentiableAt ℝ w x) (hC : DifferentiableAt ℝ (localPiolaCoefficient F) x)
    (hI : DifferentiableAt ℝ F.symm (F x)) :
    ‖fderiv ℝ (localPiolaPush F w) (F x)‖ ≤
      (‖localPiolaCoefficient F x‖ * ‖fderiv ℝ w x‖ +
        ‖fderiv ℝ (localPiolaCoefficient F) x‖ * ‖w x‖) * ‖fderiv ℝ F.symm (F x)‖ := by
  let A := localPiolaCoefficient F
  let D := fderiv ℝ w x
  let C := fderiv ℝ A x
  let I := fderiv ℝ F.symm (F x)
  have hProd : HasFDerivAt (fun y : Cartesian => A y (w y))
      ((A x).comp D + C.flip (w x)) (F.symm (F x)) := by
    simpa only [F.left_inv hx] using hC.hasFDerivAt.clm_apply hw.hasFDerivAt
  have hEq : localPiolaPush F w =ᶠ[𝓝 (F x)] fun y => A (F.symm y) (w (F.symm y)) :=
    Filter.eventually_of_mem (F.open_target.mem_nhds (F.map_source hx)) fun _ hy =>
      indicator_of_mem hy _
  have hDeriv : HasFDerivAt (localPiolaPush F w) (((A x).comp D + C.flip (w x)).comp I) (F x) :=
    (hProd.comp (F x) hI.hasFDerivAt).congr_of_eventuallyEq hEq
  rw [hDeriv.fderiv]
  apply (ContinuousLinearMap.opNorm_comp_le _ _).trans
  refine mul_le_mul_of_nonneg_right ((norm_add_le _ _).trans (add_le_add ?_ ?_)) (norm_nonneg _)
  · exact ContinuousLinearMap.opNorm_comp_le _ _
  · simpa only [opNorm_flip] using C.flip.le_opNorm (w x)

private theorem integrableOn_norm_sq {E : Type*} [NormedAddCommGroup E]
    {f : Cartesian → E} {U : Set Cartesian} (hf : Continuous f) (hK : HasCompactSupport f) :
    IntegrableOn (fun x => ‖f x‖ ^ 2) U := by
  have h : MemLp f 2 (volume.restrict U) := hf.memLp_of_hasCompactSupport hK
  exact (memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).1 h

set_option maxHeartbeats 1900000 in
/-- Common local Jacobian, coefficient, and derivative bounds control
the (H^1) energy of all compact tests transported by the chart. -/
theorem localPiolaPush_energy_le (F : OpenPartialHomeomorph Cartesian Cartesian)
    (hF : ContDiffOn ℝ 2 F F.source) (hI : ContDiffOn ℝ 1 F.symm F.target)
    {M : ℝ} (hM : 0 ≤ M)
    (hBound : ∀ x ∈ F.source, localJacobian F x ≤ M ∧ ‖localPiolaCoefficient F x‖ ≤ M ∧
      ‖fderiv ℝ (localPiolaCoefficient F) x‖ ≤ M ∧ ‖fderiv ℝ F.symm (F x)‖ ≤ M)
    {w : Cartesian → Cartesian} (hw : ContDiff ℝ 1 w) (hwK : HasCompactSupport w)
    (hwU : tsupport w ⊆ F.source) :
    (∫ y in F.target, ‖localPiolaPush F w y‖ ^ 2 + ‖fderiv ℝ (localPiolaPush F w) y‖ ^ 2) ≤
      (M ^ 3 + 2 * M ^ 5) * (∫ x in F.source, ‖w x‖ ^ 2 + ‖fderiv ℝ w x‖ ^ 2) := by
  let v := localPiolaPush F w
  let A := localPiolaCoefficient F
  let J := localJacobian F
  let C := M ^ 3 + 2 * M ^ 5
  let e (f : Cartesian → Cartesian) (x : Cartesian) := ‖f x‖ ^ 2 + ‖fderiv ℝ f x‖ ^ 2
  have hF₁ : ContDiffOn ℝ 1 F F.source := hF.of_le (by norm_num)
  obtain ⟨hv, hvK, _⟩ := localPiolaPush_testField F hF hI hw hwK hwU
  have hVInt : IntegrableOn (e v) F.target :=
    (integrableOn_norm_sq hv.continuous hvK).add
      (integrableOn_norm_sq (hv.continuous_fderiv one_ne_zero) (hvK.fderiv ℝ))
  have hWInt : IntegrableOn (e w) F.source :=
    (integrableOn_norm_sq hw.continuous hwK).add
      (integrableOn_norm_sq (hw.continuous_fderiv one_ne_zero) (hwK.fderiv ℝ))
  have hFD (x : Cartesian) (hx : x ∈ F.source) : HasFDerivAt F (fderiv ℝ F x) x :=
    (((hF₁ x hx).contDiffAt (F.open_source.mem_nhds hx)).differentiableAt one_ne_zero).hasFDerivAt
  have hPoint (x : Cartesian) (hx : x ∈ F.source) : J x * e v (F x) ≤ C * e w x := by
    obtain ⟨hJ, hA, hDA, hDI⟩ := hBound x hx
    let a := ‖w x‖
    let b := ‖fderiv ℝ w x‖
    have ha : 0 ≤ a := norm_nonneg _
    have hb : 0 ≤ b := norm_nonneg _
    have hV : ‖v (F x)‖ ≤ M * a := by
      rw [show v (F x) = A x (w x) from localPiolaPush_apply_image F w hx]
      exact ((A x).le_opNorm (w x)).trans (mul_le_mul_of_nonneg_right hA ha)
    have hDiffA : DifferentiableAt ℝ A x :=
      (((contDiffOn_localPiolaCoefficient F hF hI) x hx).contDiffAt
        (F.open_source.mem_nhds hx)).differentiableAt one_ne_zero
    have hDiffI : DifferentiableAt ℝ F.symm (F x) :=
      ((hI _ (F.map_source hx)).contDiffAt
        (F.open_target.mem_nhds (F.map_source hx))).differentiableAt one_ne_zero
    have hDerivative := norm_fderiv_localPiolaPush_le F hx (hw.differentiable_one x) hDiffA hDiffI
    have hD : ‖fderiv ℝ v (F x)‖ ≤ M ^ 2 * (a + b) := by
      calc
        _ ≤ (M * b + M * a) * M := hDerivative.trans
          (mul_le_mul (add_le_add (mul_le_mul_of_nonneg_right hA hb)
            (mul_le_mul_of_nonneg_right hDA ha)) hDI (norm_nonneg _)
            (add_nonneg (mul_nonneg hM hb) (mul_nonneg hM ha)))
        _ = _ := by ring
    have hV₂ := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hM ha)).2 hV
    have hD₂ := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (sq_nonneg M) (add_nonneg ha hb))).2 hD
    have hSumSq : (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by nlinarith only [sq_nonneg (a - b)]
    change J x * (‖v (F x)‖ ^ 2 + ‖fderiv ℝ v (F x)‖ ^ 2) ≤ C * (a ^ 2 + b ^ 2)
    calc
      _ ≤ M * ((M * a) ^ 2 + (M ^ 2 * (a + b)) ^ 2) :=
        mul_le_mul hJ (add_le_add hV₂ hD₂) (add_nonneg (sq_nonneg _) (sq_nonneg _)) hM
      _ = M ^ 3 * a ^ 2 + M ^ 5 * (a + b) ^ 2 := by ring
      _ ≤ M ^ 3 * (a ^ 2 + b ^ 2) + M ^ 5 * (2 * (a ^ 2 + b ^ 2)) :=
        add_le_add (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg b)) (pow_nonneg hM _))
          (mul_le_mul_of_nonneg_left hSumSq (pow_nonneg hM _))
      _ = _ := by dsimp only [C]; ring
  have hImage : F '' F.source = F.target := PartialEquiv.image_source_eq_target F.toPartialEquiv
  have hSourceInt : IntegrableOn (fun x => J x * e v (F x)) F.source := by
    have hImageInt : IntegrableOn (e v) (F '' F.source) := by simpa only [hImage] using hVInt
    simpa only [J, localJacobian, smul_eq_mul] using
      (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul (volume : Measure Cartesian)
        F.open_source.measurableSet (fun x hx => (hFD x hx).hasFDerivWithinAt) F.injOn (e v)).1 hImageInt
  change (∫ y in F.target, e v y) ≤ C * ∫ x in F.source, e w x
  calc
    _ = ∫ x in F.source, J x * e v (F x) := by
      simpa only [J, localJacobian, smul_eq_mul] using
        integral_target_eq_integral_abs_det_fderiv_smul (volume : Measure Cartesian) hFD (e v)
    _ ≤ ∫ x in F.source, C * e w x :=
      setIntegral_mono_on hSourceInt (hWInt.const_mul C) F.open_source.measurableSet hPoint
    _ = _ := integral_const_mul C _

end DropFormation.Manuscript.AppA.Lemma02LocalPiolaBounds
