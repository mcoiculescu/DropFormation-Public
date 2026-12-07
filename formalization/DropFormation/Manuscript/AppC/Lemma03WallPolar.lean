import DropFormation.Manuscript.AppA.Lemma03AffineTransport
import DropFormation.Manuscript.AppC.Lemma02RampCancellation
import DropFormation.Manuscript.AppC.Prop01GraphBoundary
import DropFormation.Manuscript.AppC.Prop01GraphChange
import DropFormation.Manuscript.AppB.ScreenedPressureSlab
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Polar volume on an axial cut of a graph tube

The radial fiber is measured by `s ds` on the unit interval. Its base
measure carries the local squared radius. Together they give the exact
physical volume on an axial cut. The axis has zero volume.
-/

namespace DropFormation.Manuscript.AppC.Lemma03WallPolar

open Filter Function MeasureTheory Set
open AppA.Lemma03AffineTransport
open AppB.ScreenedPressureSlab (transversePart)
open Lemma02RampCancellation (rampSlab)
open Prop01GraphBoundary
open Prop01GraphChange (graphTube)
open scoped ENNReal

noncomputable section

abbrev WallParameter := ℝ × ℝ
abbrev RadialParameter := WallParameter × ℝ

/-- Unweighted angular and axial measure on the cut. -/
def wallParameterMeasure (J : Set ℝ) : Measure WallParameter :=
  ((volume : Measure ℝ).restrict (Ioc 0 (2 * Real.pi))).prod
    (volume.restrict J)

/-- The base measure for normalized radial fibers. -/
def radialBaseMeasure (h : ℝ → ℝ) (J : Set ℝ) : Measure WallParameter :=
  (wallParameterMeasure J).withDensity (fun p ↦ ENNReal.ofReal (h p.2 ^ 2))

/-- The unit radial volume element. -/
def unitRadialMeasure : Measure ℝ :=
  ((volume : Measure ℝ).restrict (Ioc 0 1)).withDensity ENNReal.ofReal

/-- The normalized radial fiber of the physical graph tube. -/
def radialLift (h : ℝ → ℝ) (q : RadialParameter) : Cartesian :=
  wallParam (fun z ↦ q.2 * h z) q.1.1 q.1.2

private def transversePair : Transverse ≃ᵐ WallParameter :=
  ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).toHomeomorph.toMeasurableEquiv).trans
    MeasurableEquiv.finTwoArrow

private theorem measurePreserving_transversePair :
    MeasurePreserving transversePair (volume : Measure Transverse) (volume : Measure WallParameter) :=
  (volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_ofLp (Fin 2))

private def parameterCoordinates : Cartesian ≃ᵐ RadialParameter :=
  ((cartesianSplit (2 : Fin 3)).toHomeomorph.toMeasurableEquiv).trans
    (transversePair.prodCongr (MeasurableEquiv.refl ℝ))

private theorem parameterCoordinates_apply (x : Cartesian) :
    parameterCoordinates x = ((x 0, x 1), x 2) := rfl

private theorem parameterCoordinates_symm_apply (q : RadialParameter) :
    parameterCoordinates.symm q = WithLp.toLp 2 ![q.1.1, q.1.2, q.2] := by
  apply parameterCoordinates.injective
  rw [parameterCoordinates.apply_symm_apply, parameterCoordinates_apply]
  simp

private theorem measurePreserving_parameterCoordinates :
    MeasurePreserving parameterCoordinates (volume : Measure Cartesian)
      (volume : Measure RadialParameter) :=
  (measurePreserving_transversePair.prod (MeasurePreserving.id (volume : Measure ℝ))).comp
    (measurePreserving_cartesianSplit (2 : Fin 3))

private def parameterBox (J : Set ℝ) : Set RadialParameter :=
  (Ioc 0 (2 * Real.pi) ×ˢ J) ×ˢ Ioo 0 1

private theorem measurableSet_parameterBox {J : Set ℝ} (hJ : MeasurableSet J) :
    MeasurableSet (parameterBox J) :=
  (measurableSet_Ioc.prod hJ).prod measurableSet_Ioo

private def cartesianBox (J : Set ℝ) : Set Cartesian := parameterCoordinates ⁻¹' parameterBox J

private theorem mem_cartesianBox {J : Set ℝ} {x : Cartesian} :
    x ∈ cartesianBox J ↔ x 0 ∈ Ioc 0 (2 * Real.pi) ∧ x 1 ∈ J ∧ x 2 ∈ Ioo 0 1 := by
  simp only [cartesianBox, parameterBox, mem_preimage, parameterCoordinates_apply, mem_prod,
    and_assoc]

private def cartesianDensity (h : ℝ → ℝ) (x : Cartesian) : ℝ≥0∞ :=
  ENNReal.ofReal (x 2 * h (x 1) ^ 2)

private theorem measurePreserving_weightedCoordinates {J : Set ℝ} {h : ℝ → ℝ}
    (hc : Continuous h) (hJ : MeasurableSet J) :
    MeasurePreserving parameterCoordinates.symm ((radialBaseMeasure h J).prod unitRadialMeasure)
      ((volume.restrict (cartesianBox J)).withDensity (cartesianDensity h)) := by
  let B := parameterBox J
  let d := cartesianDensity h
  let j : RadialParameter → ℝ≥0∞ := d ∘ parameterCoordinates.symm
  have hR : Measurable (fun p : WallParameter ↦ ENNReal.ofReal (h p.2 ^ 2)) :=
    ((hc.comp continuous_snd).pow 2).measurable.ennreal_ofReal
  have hEnd : (volume : Measure ℝ).restrict (Ioo 0 1) = volume.restrict (Ioc 0 1) :=
    Measure.restrict_congr_set Ioo_ae_eq_Ioc
  have hProd : (radialBaseMeasure h J).prod unitRadialMeasure =
      ((volume : Measure RadialParameter).restrict B).withDensity j := by
    rw [radialBaseMeasure, unitRadialMeasure, ← hEnd,
      prod_withDensity hR ENNReal.measurable_ofReal, wallParameterMeasure,
      Measure.prod_restrict, Measure.prod_restrict]
    congr 1
    funext q
    change ENNReal.ofReal ((h q.1.2) ^ 2) * ENNReal.ofReal q.2 =
      ENNReal.ofReal ((parameterCoordinates.symm q) 2 *
        (h ((parameterCoordinates.symm q) 1)) ^ 2)
    rw [parameterCoordinates_symm_apply, ← ENNReal.ofReal_mul (sq_nonneg _)]
    change ENNReal.ofReal ((h q.1.2) ^ 2 * q.2) =
      ENNReal.ofReal (q.2 * (h q.1.2) ^ 2)
    rw [mul_comm]
  rw [hProd]
  have hForward := measurePreserving_parameterCoordinates.restrict_preimage
    (measurableSet_parameterBox hJ)
  have hBackward := MeasurePreserving.symm parameterCoordinates hForward
  refine ⟨parameterCoordinates.symm.measurable, Measure.ext fun A hA ↦ ?_⟩
  rw [Measure.map_apply parameterCoordinates.symm.measurable hA,
    withDensity_apply _ (parameterCoordinates.symm.measurable hA), withDensity_apply _ hA]
  exact ((hBackward.restrict_preimage hA).lintegral_comp_emb
    parameterCoordinates.symm.measurableEmbedding d)

private def cartesianPolar (h : ℝ → ℝ) (x : Cartesian) : Cartesian :=
  wallParam (fun z ↦ x 2 * h z) (x 0) (x 1)

@[simp] private theorem cartesianPolar_zero (h : ℝ → ℝ) (x : Cartesian) :
    cartesianPolar h x 0 = x 2 * h (x 1) * Real.cos (x 0) := rfl

@[simp] private theorem cartesianPolar_one (h : ℝ → ℝ) (x : Cartesian) :
    cartesianPolar h x 1 = x 2 * h (x 1) * Real.sin (x 0) := rfl

@[simp] private theorem cartesianPolar_two (h : ℝ → ℝ) (x : Cartesian) :
    cartesianPolar h x 2 = x 1 := rfl

private def coord (i : Fin 3) : Cartesian →L[ℝ] ℝ := EuclideanSpace.proj i

private def toCartesian : (Fin 3 → ℝ) →L[ℝ] Cartesian :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.toContinuousLinearMap

private def radiusDifferential (H : ℝ → ℝ) (x : Cartesian) : Cartesian →L[ℝ] ℝ :=
  x 2 • (deriv H (x 1) • coord 1) + H (x 1) • coord 2

private def polarDifferential (H : ℝ → ℝ) (x : Cartesian) : Cartesian →L[ℝ] Cartesian :=
  toCartesian.comp (ContinuousLinearMap.pi ![
    (x 2 * H (x 1)) • ((-Real.sin (x 0)) • coord 0) +
      Real.cos (x 0) • radiusDifferential H x,
    (x 2 * H (x 1)) • (Real.cos (x 0) • coord 0) +
      Real.sin (x 0) • radiusDifferential H x,
    coord 1])

private theorem hasFDerivAt_cartesianPolar {h : ℝ → ℝ}
    (hc : ContDiff ℝ 1 h) (x : Cartesian) :
    HasFDerivAt (cartesianPolar h) (polarDifferential (h) x) x := by
  let H := h
  have hH : HasFDerivAt (fun y : Cartesian ↦ H (y 1))
      (deriv H (x 1) • coord 1) x := by
    change HasFDerivAt (H ∘ coord 1) (deriv H (coord 1 x) • coord 1) x
    exact ((hc.differentiable (by norm_num) (coord 1 x)).hasDerivAt).comp_hasFDerivAt x
      (coord 1).hasFDerivAt
  have hr : HasFDerivAt (fun y : Cartesian ↦ y 2 * H (y 1)) (radiusDifferential H x) x :=
    (coord 2).hasFDerivAt.fun_mul hH
  have hCos : HasFDerivAt (fun y : Cartesian ↦ Real.cos (y 0))
      ((-Real.sin (x 0)) • coord 0) x := by
    change HasFDerivAt (Real.cos ∘ coord 0) ((-Real.sin (coord 0 x)) • coord 0) x
    exact (Real.hasDerivAt_cos (coord 0 x)).comp_hasFDerivAt x (coord 0).hasFDerivAt
  have hSin : HasFDerivAt (fun y : Cartesian ↦ Real.sin (y 0))
      (Real.cos (x 0) • coord 0) x := by
    change HasFDerivAt (Real.sin ∘ coord 0) (Real.cos (coord 0 x) • coord 0) x
    exact (Real.hasDerivAt_sin (coord 0 x)).comp_hasFDerivAt x (coord 0).hasFDerivAt
  have hRaw : HasFDerivAt
      (fun y : Cartesian ↦ ![y 2 * H (y 1) * Real.cos (y 0),
        y 2 * H (y 1) * Real.sin (y 0), y 1])
      (ContinuousLinearMap.pi ![
        (x 2 * H (x 1)) • ((-Real.sin (x 0)) • coord 0) +
          Real.cos (x 0) • radiusDifferential H x,
        (x 2 * H (x 1)) • (Real.cos (x 0) • coord 0) +
          Real.sin (x 0) • radiusDifferential H x,
        coord 1]) x := by
    apply hasFDerivAt_pi.mpr
    intro i
    fin_cases i
    · exact hr.fun_mul hCos
    · exact hr.fun_mul hSin
    · exact (coord 1).hasFDerivAt
  exact toCartesian.hasFDerivAt.comp x hRaw

private theorem det_polarDifferential (H : ℝ → ℝ) (x : Cartesian) :
    (polarDifferential H x).det = x 2 * H (x 1) ^ 2 := by
  let e := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  have hMatrix : LinearMap.toMatrix e e (polarDifferential H x).toLinearMap =
      !![-(x 2 * H (x 1) * Real.sin (x 0)),
          x 2 * deriv H (x 1) * Real.cos (x 0), H (x 1) * Real.cos (x 0);
        x 2 * H (x 1) * Real.cos (x 0),
          x 2 * deriv H (x 1) * Real.sin (x 0), H (x 1) * Real.sin (x 0);
        0, 1, 0] := by
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [e, polarDifferential, radiusDifferential, coord, toCartesian, LinearMap.toMatrix_apply,
        EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply,
        smul_eq_mul] <;> ring
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix e, hMatrix, Matrix.det_fin_three]
  calc
    _ = x 2 * H (x 1) ^ 2 * (Real.sin (x 0) ^ 2 + Real.cos (x 0) ^ 2) := by
      simp [-Real.sin_sq_add_cos_sq, -Real.cos_sq_add_sin_sq]
      ring
    _ = _ := by rw [Real.sin_sq_add_cos_sq, mul_one]

/-- The part of the liquid tube with axial coordinate in `J`. -/
def volumeCut (h : ℝ → ℝ) (J : Set ℝ) : Set Cartesian :=
  rampSlab h J

private def transverseComplex (x : Cartesian) : ℂ := ⟨x 0, x 1⟩

private theorem norm_transverseComplex (x : Cartesian) :
    ‖transverseComplex x‖ = ‖transversePart x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1
  rw [Complex.sq_norm, Complex.normSq_apply, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  simp [transverseComplex, transversePart, pow_two]

private theorem transverseComplex_cartesianPolar (h : ℝ → ℝ)
    (x : Cartesian) :
    transverseComplex (cartesianPolar h x) =
      (↑(x 2 * h (x 1)) : ℂ) * (Real.cos (x 0) + Real.sin (x 0) * Complex.I) := by
  apply Complex.ext <;> simp [transverseComplex, Complex.cos_ofReal_re, Complex.sin_ofReal_re]

private theorem norm_transverseComplex_cartesianPolar {J : Set ℝ} {h : ℝ → ℝ}
    (hpos : ∀ z, 0 < h z) {x : Cartesian} (hx : x ∈ cartesianBox J) :
    ‖transverseComplex (cartesianPolar h x)‖ = x 2 * h (x 1) := by
  have hxRadius : 0 < x 2 * h (x 1) := mul_pos (mem_cartesianBox.1 hx).2.2.1 (hpos _)
  rw [transverseComplex_cartesianPolar, norm_mul, Complex.ofReal_cos, Complex.ofReal_sin,
    Complex.norm_cos_add_sin_mul_I,
    Complex.norm_real, Real.norm_of_nonneg hxRadius.le, mul_one]

private theorem arg_neg_transverseComplex_cartesianPolar {J : Set ℝ} {h : ℝ → ℝ}
    (hpos : ∀ z, 0 < h z) {x : Cartesian} (hx : x ∈ cartesianBox J) :
    Complex.arg (-transverseComplex (cartesianPolar h x)) = x 0 - Real.pi := by
  have hxAngle := (mem_cartesianBox.1 hx).1
  have hxAngle' : x 0 - Real.pi ∈ Ioc (-Real.pi) Real.pi :=
    ⟨by linarith [hxAngle.1], by linarith [hxAngle.2]⟩
  have hxRadius : 0 < x 2 * h (x 1) := mul_pos (mem_cartesianBox.1 hx).2.2.1 (hpos _)
  have hNeg : -transverseComplex (cartesianPolar h x) =
      (↑(x 2 * h (x 1)) : ℂ) *
        (Real.cos (x 0 - Real.pi) + Real.sin (x 0 - Real.pi) * Complex.I) := by
    rw [transverseComplex_cartesianPolar, Real.cos_sub_pi, Real.sin_sub_pi,
      Complex.ofReal_neg, Complex.ofReal_neg]
    ring
  rw [hNeg, Complex.ofReal_cos, Complex.ofReal_sin, Complex.arg_mul_cos_add_sin_mul_I hxRadius hxAngle']

private theorem injOn_cartesianPolar {J : Set ℝ} {h : ℝ → ℝ} (hpos : ∀ z, 0 < h z) :
    InjOn (cartesianPolar h) (cartesianBox J) := by
  intro x hx y hy he
  have h0 := congrArg (fun p ↦ Complex.arg (-transverseComplex p)) he
  rw [arg_neg_transverseComplex_cartesianPolar hpos hx,
    arg_neg_transverseComplex_cartesianPolar hpos hy] at h0
  have h1 : x 1 = y 1 := congrArg (fun p : Cartesian ↦ p 2) he
  have h2 := congrArg (fun p ↦ ‖transverseComplex p‖) he
  rw [norm_transverseComplex_cartesianPolar hpos hx,
    norm_transverseComplex_cartesianPolar hpos hy, h1] at h2
  ext i
  fin_cases i
  · change x 0 = y 0
    linarith
  · exact h1
  · exact mul_right_cancel₀ (hpos (y 1)).ne' h2

private theorem image_cartesianPolar {J : Set ℝ} {h : ℝ → ℝ} (hpos : ∀ z, 0 < h z) :
    cartesianPolar h '' cartesianBox J =
      volumeCut h J ∩ {x | transverseComplex x ≠ 0} := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hBox := mem_cartesianBox.1 hx
    have hNorm := norm_transverseComplex_cartesianPolar hpos hx
    have hR : 0 < h (x 1) := hpos _
    refine ⟨⟨hBox.2.1, ?_⟩, ?_⟩
    · change ‖transversePart (cartesianPolar h x)‖ <
        h ((cartesianPolar h x) 2)
      rw [← norm_transverseComplex, hNorm, cartesianPolar_two]
      simpa only [one_mul] using mul_lt_mul_of_pos_right hBox.2.2.2 hR
    · apply norm_pos_iff.mp
      rw [hNorm]
      exact mul_pos hBox.2.2.1 hR
  · rintro ⟨⟨hz, hTube⟩, hw⟩
    let w := transverseComplex y
    let θ := Complex.arg (-w) + Real.pi
    let r := ‖w‖ / h (y 2)
    let x : Cartesian := WithLp.toLp 2 ![θ, y 2, r]
    have hR : 0 < h (y 2) := hpos _
    have hr : 0 < r := div_pos (norm_pos_iff.mpr hw) hR
    have hr1 : r < 1 := by
      apply (div_lt_iff₀ hR).2
      rw [one_mul, norm_transverseComplex]
      exact hTube
    have hθ : θ ∈ Ioc 0 (2 * Real.pi) :=
      ⟨by dsimp [θ]; linarith [Complex.neg_pi_lt_arg (-w)],
        by dsimp [θ]; linarith [Complex.arg_le_pi (-w)]⟩
    refine ⟨x, mem_cartesianBox.2 ⟨hθ, hz, hr, hr1⟩, ?_⟩
    have hRadius : r * h (y 2) = ‖w‖ := div_mul_cancel₀ _ hR.ne'
    ext i
    fin_cases i
    · change r * h (y 2) * Real.cos θ = y 0
      rw [hRadius]
      change ‖w‖ * Real.cos (Complex.arg (-w) + Real.pi) = y 0
      rw [Real.cos_add_pi, mul_neg, ← norm_neg w, Complex.norm_mul_cos_arg]
      simp [w, transverseComplex]
    · change r * h (y 2) * Real.sin θ = y 1
      rw [hRadius]
      change ‖w‖ * Real.sin (Complex.arg (-w) + Real.pi) = y 1
      rw [Real.sin_add_pi, mul_neg, ← norm_neg w, Complex.norm_mul_sin_arg]
      simp [w, transverseComplex]
    · rfl

private theorem restrict_cartesianPolar_image {J : Set ℝ} {h : ℝ → ℝ}
    (hpos : ∀ z, 0 < h z) :
    (volume : Measure Cartesian).restrict (cartesianPolar h '' cartesianBox J) =
      volume.restrict (volumeCut h J) := by
  rw [image_cartesianPolar hpos]
  have hNull : ∀ᵐ x : Cartesian ∂volume, x 0 ≠ 0 :=
    (PiLp.volume_preserving_ofLp (Fin 3)).quasiMeasurePreserving.ae
      (Measure.ae_eval_ne (fun _ : Fin 3 ↦ (volume : Measure ℝ)) 0 0)
  apply Measure.restrict_congr_set
  filter_upwards [hNull] with x hx
  have hw : transverseComplex x ≠ 0 := fun he ↦ hx (congrArg Complex.re he)
  change (x ∈ volumeCut h J ∧ transverseComplex x ≠ 0) = (x ∈ volumeCut h J)
  exact propext ⟨And.left, fun hxTube => ⟨hxTube, hw⟩⟩

private theorem measurePreserving_cartesianPolar {J : Set ℝ} {h : ℝ → ℝ}
    (hc : ContDiff ℝ 1 h) (hpos : ∀ z, 0 < h z) (hJ : MeasurableSet J) :
    MeasurePreserving (cartesianPolar h)
      ((volume.restrict (cartesianBox J)).withDensity (cartesianDensity h))
      (volume.restrict (volumeCut h J)) := by
  have hs : MeasurableSet (cartesianBox J) :=
    (measurableSet_parameterBox hJ).preimage parameterCoordinates.measurable
  have hP : Continuous (cartesianPolar h) :=
    (show Differentiable ℝ (cartesianPolar h) from fun x ↦
      (hasFDerivAt_cartesianPolar hc x).differentiableAt).continuous
  refine ⟨hP.measurable, ?_⟩
  have hdensity :
      (volume.restrict (cartesianBox J)).withDensity
        (fun x ↦ ENNReal.ofReal |(polarDifferential h x).det|) =
      (volume.restrict (cartesianBox J)).withDensity (cartesianDensity h) := by
    apply withDensity_congr_ae
    filter_upwards [ae_restrict_mem hs] with x hx
    rw [cartesianDensity, det_polarDifferential,
      abs_of_nonneg (mul_nonneg (mem_cartesianBox.1 hx).2.2.1.le (sq_nonneg _))]
  rw [← hdensity,
    map_withDensity_abs_det_fderiv_eq_addHaar volume hs.nullMeasurableSet
      (fun x _ ↦ (hasFDerivAt_cartesianPolar hc x).hasFDerivWithinAt)
      (injOn_cartesianPolar hpos), restrict_cartesianPolar_image hpos]

/-- The normalized radial parametrization pushes forward to physical volume on the axial cut. -/
theorem measurePreserving_radialLift {J : Set ℝ} {h : ℝ → ℝ}
    (hc : ContDiff ℝ 1 h) (hpos : ∀ z, 0 < h z) (hJ : MeasurableSet J) :
    MeasurePreserving (radialLift h) ((radialBaseMeasure h J).prod unitRadialMeasure)
      (volume.restrict (volumeCut h J)) := by
  have hEq : cartesianPolar h ∘ parameterCoordinates.symm = radialLift h := by
    funext q
    simp [Function.comp_apply, parameterCoordinates_symm_apply, cartesianPolar, radialLift]
  rw [← hEq]
  exact (measurePreserving_cartesianPolar hc hpos hJ).comp
    (measurePreserving_weightedCoordinates hc.continuous hJ)

end

end DropFormation.Manuscript.AppC.Lemma03WallPolar
