import DropFormation.Manuscript.AppA.Lemma01Dilation

/-!
# Dilation on (L^2) and the zero-trace graph

The affine change of coordinates acts on (L^2) classes by composition.
On the Sobolev graph the velocity component also acquires a factor of
the radius. The gradient component is composed with the chart alone.
-/

namespace DropFormation.Manuscript.AppA.Lemma01DilationGraph

open ContinuousLinearMap Function MeasureTheory Set
open DropFormation.Manuscript.AppA.Lemma01Dilation
open DropFormation.Manuscript.AppA.Lemma01ZeroTraceGraph
open scoped ENNReal InnerProductSpace

noncomputable section

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]

private theorem dilation_symm_quasiMeasurePreserving (c : Cartesian) {ρ : ℝ} (hρ : 0 < ρ) :
    Measure.QuasiMeasurePreserving (dilation c ρ hρ.ne').symm
      (volume : Measure Cartesian) volume := by
  refine ⟨(dilation c ρ hρ.ne').symm.continuous.measurable, ?_⟩
  rw [map_volume_dilation_symm c hρ]
  exact Measure.smul_absolutelyContinuous

theorem memLp_comp_dilation_symm (c : Cartesian) {ρ : ℝ} (hρ : 0 < ρ)
    {f : Cartesian → E} (hf : MemLp f 2 volume) :
    MemLp (f ∘ (dilation c ρ hρ.ne').symm) 2 volume := by
  have hf' : MemLp f 2 (Measure.map (dilation c ρ hρ.ne').symm volume) := by
    rw [map_volume_dilation_symm c hρ]
    exact hf.smul_measure ENNReal.ofReal_ne_top
  exact hf'.comp_of_map (dilation c ρ hρ.ne').symm.continuous.measurable.aemeasurable

variable [InnerProductSpace ℝ E] [InnerProductSpace ℝ F]

private def lpDilationLinear (c : Cartesian) {ρ : ℝ} (hρ : 0 < ρ) :
    Lp E 2 (volume : Measure Cartesian) →ₗ[ℝ] Lp E 2 (volume : Measure Cartesian) where
  toFun f := (memLp_comp_dilation_symm c hρ (Lp.memLp f)).toLp _
  map_add' f g := by
    let hF := memLp_comp_dilation_symm c hρ (Lp.memLp f)
    let hG := memLp_comp_dilation_symm c hρ (Lp.memLp g)
    exact (MemLp.toLp_congr (memLp_comp_dilation_symm c hρ (Lp.memLp (f + g))) (hF.add hG)
      ((dilation_symm_quasiMeasurePreserving c hρ).ae_eq_comp (Lp.coeFn_add f g))).trans
      (MemLp.toLp_add hF hG)
  map_smul' r f := by
    let hF := memLp_comp_dilation_symm c hρ (Lp.memLp f)
    exact (MemLp.toLp_congr (memLp_comp_dilation_symm c hρ (Lp.memLp (r • f))) (hF.const_smul r)
      ((dilation_symm_quasiMeasurePreserving c hρ).ae_eq_comp (Lp.coeFn_smul r f))).trans
      (MemLp.toLp_const_smul r hF)

private theorem norm_sq_toLp (f : Lp E 2 (volume : Measure Cartesian)) :
    ‖f‖ ^ 2 = ∫ x : Cartesian, ‖f x‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  simp only [real_inner_self_eq_norm_sq]

private theorem norm_lpDilationLinear_sq (c : Cartesian) {ρ : ℝ} (hρ : 0 < ρ)
    (f : Lp E 2 (volume : Measure Cartesian)) :
    ‖lpDilationLinear c hρ f‖ ^ 2 = ρ ^ 3 * ‖f‖ ^ 2 := by
  rw [norm_sq_toLp f, norm_sq_toLp (lpDilationLinear c hρ f)]
  calc
    _ = ∫ x : Cartesian, ‖f ((dilation c ρ hρ.ne').symm x)‖ ^ 2 := by
      apply integral_congr_ae
      filter_upwards [(memLp_comp_dilation_symm c hρ (Lp.memLp f)).coeFn_toLp] with x hx
      change ‖((memLp_comp_dilation_symm c hρ (Lp.memLp f)).toLp _) x‖ ^ 2 = _
      rw [hx, Function.comp_apply]
    _ = _ := integral_comp_dilation_symm c hρ (fun x : Cartesian ↦ ‖f x‖ ^ 2)

/-- The continuous linear map on global (L^2) given by inverse chart
composition. -/
def lpDilation (c : Cartesian) {ρ : ℝ} (hρ : 0 < ρ) :
    Lp E 2 (volume : Measure Cartesian) →L[ℝ] Lp E 2 (volume : Measure Cartesian) :=
  (lpDilationLinear c hρ).mkContinuous (Real.sqrt (ρ ^ 3)) fun f ↦ by
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).1
    rw [norm_lpDilationLinear_sq, mul_pow, Real.sq_sqrt (pow_nonneg hρ.le _)]

theorem coeFn_lpDilation (c : Cartesian) {ρ : ℝ} (hρ : 0 < ρ)
    (f : Lp E 2 (volume : Measure Cartesian)) :
    (lpDilation c hρ f : Cartesian → E) =ᵐ[volume] f ∘ (dilation c ρ hρ.ne').symm :=
  (memLp_comp_dilation_symm c hρ (Lp.memLp f)).coeFn_toLp

theorem lpDilation_toLp (c : Cartesian) {ρ : ℝ} (hρ : 0 < ρ)
    {f : Cartesian → E} (hf : MemLp f 2 volume) :
    lpDilation c hρ (hf.toLp f) = (memLp_comp_dilation_symm c hρ hf).toLp _ :=
  MemLp.toLp_congr (memLp_comp_dilation_symm c hρ (Lp.memLp (hf.toLp f)))
    (memLp_comp_dilation_symm c hρ hf) ((dilation_symm_quasiMeasurePreserving c hρ).ae_eq_comp
      hf.coeFn_toLp)

theorem norm_lpDilation_sq (c : Cartesian) {ρ : ℝ} (hρ : 0 < ρ)
    (f : Lp E 2 (volume : Measure Cartesian)) :
    ‖lpDilation c hρ f‖ ^ 2 = ρ ^ 3 * ‖f‖ ^ 2 :=
  norm_lpDilationLinear_sq c hρ f

private theorem dilation_symm_inverse_parameters (c : Cartesian) {ρ : ℝ} (hρ : 0 < ρ) :
    ((dilation (-(ρ⁻¹ • c)) ρ⁻¹ (inv_pos.mpr hρ).ne').symm : Cartesian → Cartesian) =
      dilation c ρ hρ.ne' := by
  funext x
  rw [dilation_symm_apply, dilation_apply, inv_inv, sub_neg_eq_add, smul_add, smul_smul,
    mul_inv_cancel₀ hρ.ne', one_smul]

theorem dilation_quasiMeasurePreserving (c : Cartesian) {ρ : ℝ} (hρ : 0 < ρ) :
    Measure.QuasiMeasurePreserving (dilation c ρ hρ.ne') (volume : Measure Cartesian) volume := by
  rw [← dilation_symm_inverse_parameters c hρ]
  exact dilation_symm_quasiMeasurePreserving (-(ρ⁻¹ • c)) (inv_pos.mpr hρ)

/-- Normalization of the scalar datum or another (L^2) class by
composition with the forward chart. -/
def lpNormalize (c : Cartesian) {ρ : ℝ} (hρ : 0 < ρ) :
    Lp E 2 (volume : Measure Cartesian) →L[ℝ] Lp E 2 (volume : Measure Cartesian) :=
  lpDilation (-(ρ⁻¹ • c)) (inv_pos.mpr hρ)

theorem coeFn_lpNormalize (c : Cartesian) {ρ : ℝ} (hρ : 0 < ρ)
    (f : Lp E 2 (volume : Measure Cartesian)) :
    (lpNormalize c hρ f : Cartesian → E) =ᵐ[volume] f ∘ dilation c ρ hρ.ne' := by
  simpa only [lpNormalize, dilation_symm_inverse_parameters c hρ] using
    coeFn_lpDilation (-(ρ⁻¹ • c)) (inv_pos.mpr hρ) f

theorem norm_lpNormalize_sq (c : Cartesian) {ρ : ℝ} (hρ : 0 < ρ)
    (f : Lp E 2 (volume : Measure Cartesian)) :
    ‖lpNormalize c hρ f‖ ^ 2 = (ρ ^ 3)⁻¹ * ‖f‖ ^ 2 := by
  rw [lpNormalize, norm_lpDilation_sq, inv_pow]

theorem lpNormalize_lpDilation (c : Cartesian) {ρ : ℝ} (hρ : 0 < ρ)
    (f : Lp E 2 (volume : Measure Cartesian)) :
    lpNormalize c hρ (lpDilation c hρ f) = f := by
  apply Lp.ext
  have hQ := dilation_symm_quasiMeasurePreserving (-(ρ⁻¹ • c)) (inv_pos.mpr hρ)
  rw [dilation_symm_inverse_parameters c hρ] at hQ
  filter_upwards [coeFn_lpNormalize c hρ (lpDilation c hρ f),
    hQ.ae_eq_comp (coeFn_lpDilation c hρ f)] with x hx hx'
  rw [hx]
  simpa only [Function.comp_apply, Homeomorph.symm_apply_apply] using hx'

theorem lpDilation_lpNormalize (c : Cartesian) {ρ : ℝ} (hρ : 0 < ρ)
    (f : Lp E 2 (volume : Measure Cartesian)) :
    lpDilation c hρ (lpNormalize c hρ f) = f := by
  apply Lp.ext
  filter_upwards [coeFn_lpDilation c hρ (lpNormalize c hρ f),
    (dilation_symm_quasiMeasurePreserving c hρ).ae_eq_comp (coeFn_lpNormalize c hρ f)]
    with x hx hx'
  rw [hx]
  simpa only [Function.comp_apply, Homeomorph.apply_symm_apply] using hx'

/-- Inverse chart composition commutes with linear maps of the values.
In particular it commutes with the trace of the gradient matrix. -/
theorem lpDilation_compLp (c : Cartesian) {ρ : ℝ} (hρ : 0 < ρ)
    (L : E →L[ℝ] F) (f : Lp E 2 (volume : Measure Cartesian)) :
    lpDilation c hρ (L.compLp f) = L.compLp (lpDilation c hρ f) := by
  apply Lp.ext
  have h := (dilation_symm_quasiMeasurePreserving c hρ).ae_eq_comp (L.coeFn_compLp' f)
  filter_upwards [coeFn_lpDilation c hρ (L.compLp f), L.coeFn_compLp (lpDilation c hρ f),
    coeFn_lpDilation c hρ f, h] with x hx₁ hx₂ hx₃ hx₄
  rw [hx₁, hx₂, hx₃]
  exact hx₄

private abbrev jetProductEquiv :=
  WithLp.prodContinuousLinearEquiv 2 ℝ (Lp Cartesian 2 (volume : Measure Cartesian))
    (Lp FrobeniusGradient 2 (volume : Measure Cartesian))

/-- The transport of both components in the Sobolev graph. -/
def rescaleJet (c : Cartesian) {ρ : ℝ} (hρ : 0 < ρ) : SobolevJet →L[ℝ] SobolevJet :=
  jetProductEquiv.symm.toContinuousLinearMap.comp
    (((ρ • lpDilation c hρ).prodMap (lpDilation c hρ)).comp jetProductEquiv.toContinuousLinearMap)

@[simp] theorem rescaleJet_fst (c : Cartesian) {ρ : ℝ} (hρ : 0 < ρ) (z : SobolevJet) :
    (rescaleJet c hρ z).fst = ρ • lpDilation c hρ z.fst := rfl

@[simp] theorem rescaleJet_snd (c : Cartesian) {ρ : ℝ} (hρ : 0 < ρ) (z : SobolevJet) :
    (rescaleJet c hρ z).snd = lpDilation c hρ z.snd := rfl

theorem norm_rescaleJet_fst_sq (c : Cartesian) {ρ : ℝ} (hρ : 0 < ρ) (z : SobolevJet) :
    ‖(rescaleJet c hρ z).fst‖ ^ 2 = ρ ^ 5 * ‖z.fst‖ ^ 2 := by
  rw [rescaleJet_fst, norm_smul, Real.norm_of_nonneg hρ.le, mul_pow, norm_lpDilation_sq]
  ring

theorem norm_rescaleJet_snd_sq (c : Cartesian) {ρ : ℝ} (hρ : 0 < ρ) (z : SobolevJet) :
    ‖(rescaleJet c hρ z).snd‖ ^ 2 = ρ ^ 3 * ‖z.snd‖ ^ 2 := by
  rw [rescaleJet_snd, norm_lpDilation_sq]

theorem norm_rescaleJet_sq (c : Cartesian) {ρ : ℝ} (hρ : 0 < ρ) (z : SobolevJet) :
    ‖rescaleJet c hρ z‖ ^ 2 = ρ ^ 5 * ‖z.fst‖ ^ 2 + ρ ^ 3 * ‖z.snd‖ ^ 2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2, norm_rescaleJet_fst_sq, norm_rescaleJet_snd_sq]

theorem rescaleJet_testJet (c : Cartesian) {ρ : ℝ} (hρ : 0 < ρ)
    {w : Cartesian → Cartesian} (hw : ContDiff ℝ 1 w) (hwK : HasCompactSupport w) :
    rescaleJet c hρ (testJet w hw hwK) = testJet (rescaleField c ρ hρ.ne' w)
      (contDiff_rescaleField c ρ hρ.ne' hw) (hasCompactSupport_rescaleField c ρ hρ.ne' hwK) := by
  apply WithLp.ofLp_injective 2
  apply Prod.ext
  · change (rescaleJet c hρ (testJet w hw hwK)).fst = _
    rw [rescaleJet_fst, testJet_fst, lpDilation_toLp]
    exact (MemLp.toLp_const_smul ρ (memLp_comp_dilation_symm c hρ (memLp_testField hw hwK))).symm
  · change (rescaleJet c hρ (testJet w hw hwK)).snd = _
    rw [rescaleJet_snd, testJet_snd, lpDilation_toLp]
    refine MemLp.toLp_congr (memLp_comp_dilation_symm c hρ (memLp_testGradient hw hwK))
      (memLp_testGradient (contDiff_rescaleField c ρ hρ.ne' hw)
        (hasCompactSupport_rescaleField c ρ hρ.ne' hwK)) ?_
    exact Filter.Eventually.of_forall fun x ↦
      (gradientEntries_rescaleField c ρ hρ.ne' (hw.differentiable one_ne_zero) x).symm

theorem mapsTo_rescaleJet_zeroTraceGraph (c : Cartesian) {ρ : ℝ} (hρ : 0 < ρ)
    (U : Set Cartesian) : MapsTo (rescaleJet c hρ) (zeroTraceGraph (normalizedDomain c ρ hρ.ne' U))
      (zeroTraceGraph U) := by
  let U' := normalizedDomain c ρ hρ.ne' U
  have hPre : IsClosed ((rescaleJet c hρ) ⁻¹' (zeroTraceGraph U : Set SobolevJet)) :=
    (isClosed_zeroTraceGraph U).preimage (rescaleJet c hρ).continuous
  have hImage : (LinearMap.range (testJetLinear U') : Set SobolevJet) ⊆
      (rescaleJet c hρ) ⁻¹' (zeroTraceGraph U : Set SobolevJet) := by
    rintro _ ⟨u, rfl⟩
    change rescaleJet c hρ (testJet (u : Cartesian → Cartesian) u.property.1 u.property.2.1) ∈
      zeroTraceGraph U
    rw [rescaleJet_testJet]
    exact testJet_mem_zeroTraceGraph _ _
      (tsupport_rescaleField_subset c ρ hρ.ne' u.property.2.2)
  exact closure_minimal hImage hPre

/-- The bounded map on the completed zero-trace graphs. -/
def rescaleZeroTraceGraph (c : Cartesian) {ρ : ℝ} (hρ : 0 < ρ) (U : Set Cartesian) :
    zeroTraceGraph (normalizedDomain c ρ hρ.ne' U) →L[ℝ] zeroTraceGraph U :=
  ((rescaleJet c hρ).domRestrict (zeroTraceGraph (normalizedDomain c ρ hρ.ne' U))).codRestrict
    (zeroTraceGraph U) (fun z ↦ mapsTo_rescaleJet_zeroTraceGraph c hρ U z.property)

@[simp] theorem coe_rescaleZeroTraceGraph (c : Cartesian) {ρ : ℝ} (hρ : 0 < ρ)
    (U : Set Cartesian) (z : zeroTraceGraph (normalizedDomain c ρ hρ.ne' U)) :
    (rescaleZeroTraceGraph c hρ U z : SobolevJet) = rescaleJet c hρ z := rfl

end

end DropFormation.Manuscript.AppA.Lemma01DilationGraph
