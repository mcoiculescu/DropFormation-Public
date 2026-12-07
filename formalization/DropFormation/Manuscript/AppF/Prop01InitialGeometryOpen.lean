import DropFormation.Manuscript.AppF.Prop01InitialModelCalibration
import DropFormation.Manuscript.AppF.Prop01InitialSignedGeometryOpen

/-!
# A common open neighborhood of the calibrated initial neck

The exact model supplies the scale, endpoint, and shape margins. The
initial volume coordinate and inverse signed chart transmit them to
a neighborhood in the common positive neck class.
-/

noncomputable section

namespace DropFormation.Manuscript.AppF.Prop01Model

open Filter Set Similarity
open scoped Topology

/-- The geometric strict inequalities of Proposition F.1 hold together on
an open neighborhood of the exact model in the common neck class. -/
theorem exists_calibrated_initial_geometry_open {L s c κ l r b m δ ε cLambda CLambda : ℝ}
    [Fact (0 < L)] (f₀ : PositiveInitialNeckClass L s c κ (-(L / 2)) (-b) l r b (L / 2))
    (hs : 23 / 2 < s) (hκ : 0 < κ) (hm : 0 < m) (hδ : 2 < δ)
    (hProfile : f₀.val.val.continuousProfile = modelGraph Fact.out hm δ hδ)
    (hb : b = axialCoordinate (show 0 < L from Fact.out) (modelRadius m δ hδ)
      (modelRadius_pos hm δ hδ) (1 / 16))
    (hNeck : ModelLabelNeck m δ hδ c) (hEndpoint : max (Real.exp (3 * δ / 20 + 1)) 8 < modelEndpoint δ c m)
    (hScaleModel : let S := volumePeriod L (modelRadius m δ hδ)
      cLambda * ε < m ^ δ / neckScale S m δ ∧ m ^ δ / neckScale S m δ < CLambda * ε) :
    let D := PositiveInitialNeckClass L s c κ (-(L / 2)) (-b) l r b (L / 2)
    let X (f : D) := f.normalizedHeight δ hδ
    let Λ (f : D) := heightCoordinate δ (c / f.val.minHeight)
    ∃ V : Set D, IsOpen V ∧ ∃ hV₀ : f₀ ∈ V, ∃ e : V → ℝ ≃o ℝ,
      JointSpatialJets 4 (fun f x => (e f).symm x) ∧
      (∀ x, |x| < Λ f₀ → (e ⟨f₀, hV₀⟩).symm x = x) ∧
      ∀ g : V,
        InitialSignedGeometry hδ (X g) (e g) (g.val.rescaledLeft δ hδ) (g.val.rescaledRight δ hδ) (Λ g) ∧
        g.val.LabelNeckMargin ∧
        max (Real.exp (3 * δ / 20 + 1)) 8 < Λ g ∧
        (cLambda * ε < g.val.val.minHeight ^ δ / g.val.val.curvatureScale δ hδ ∧
          g.val.val.minHeight ^ δ / g.val.val.curvatureScale δ hδ < CLambda * ε) ∧
        ∀ j : ℕ, 3 ≤ j → j ≤ 4 → initialCoreJetSup (X g) j < initialCoreJetSup (profile δ hδ) j + 1 / 2 := by
  let D := PositiveInitialNeckClass L s c κ (-(L / 2)) (-b) l r b (L / 2)
  let X (f : D) := f.normalizedHeight δ hδ
  let Λ (f : D) := heightCoordinate δ (c / f.val.minHeight)
  let S := volumePeriod L (modelRadius m δ hδ)
  have hPeriod : L / 2 = -(L / 2) + L := by ring
  have hS : 0 < S := volumePeriod_pos Fact.out _ (modelRadius_pos hm δ hδ)
  obtain ⟨hMin, _, hScale, hXModel⟩ := model_calibration_in_initialNeckClass f₀ hs hκ hm hδ hProfile
  obtain ⟨hLeft, hRight⟩ := model_rescaled_endpoints_in_initialNeckClass f₀ hs hκ hm hδ hProfile hb
  have hΛ : Λ f₀ = modelEndpoint δ c m := by simp only [Λ, hMin, modelEndpoint]
  have hΛ₀ : 0 < Λ f₀ := hΛ.symm ▸ hNeck.endpoint_pos hm
  have hLarge : max (Real.exp (3 * δ / 20 + 1)) 8 < Λ f₀ := hΛ.symm ▸ hEndpoint
  obtain ⟨Rleft, Rright, hEndpointCollar, hRleft, hRorder, hRright⟩ := hNeck.exists_rescaled_collars hm
  have hJets : JointSpatialJets 11 X :=
    PositiveInitialNeckClass.jointSpatialJets_normalizedHeight (L := L) hs hκ δ hδ
  have hScaleCont : Continuous (fun f : D => f.val.curvatureScale δ hδ) :=
    (InitialNeckClass.continuous_curvatureScale hs hκ δ hδ).comp continuous_subtype_val
  have hMinCont : Continuous (fun f : D => f.val.minHeight) :=
    (InitialNeckClass.continuous_minHeight hs hκ).comp continuous_subtype_val
  obtain ⟨hcLeft, hcCentre, hcRight, _, _, _⟩ :=
    PositiveInitialNeckClass.continuous_neckCoordinates (L := L) (s := s)
      (c := c) (κ := κ) (A := -(L / 2)) (a := -b) (l := l) (r := r) (b := b) (B := L / 2) hs hκ
  have hcResLeft : Continuous (fun f : D => f.rescaledLeft δ hδ) :=
    (hcLeft.sub hcCentre).div hScaleCont (fun f => (f.val.curvatureScale_pos hκ δ hδ).ne')
  have hcResRight : Continuous (fun f : D => f.rescaledRight δ hδ) :=
    (hcRight.sub hcCentre).div hScaleCont (fun f => (f.val.curvatureScale_pos hκ δ hδ).ne')
  have hModelLeft : |f₀.rescaledLeft δ hδ| < Rleft := by
    simpa only [hLeft, abs_neg, abs_of_pos (hNeck.endpoint_pos hm)] using hEndpointCollar
  have hModelRight : |f₀.rescaledRight δ hδ| < Rleft := by
    simpa only [hRight, abs_of_pos (hNeck.endpoint_pos hm)] using hEndpointCollar
  obtain ⟨U, hUOpen, hU₀, E, _, hInv, hGeom⟩ := exists_initial_signed_geometry_open
    (X := X) (a₀ := f₀) (L := Λ) hδ (hJets.of_le (by decide : 6 ≤ 11))
    (fun f => f.normalizedHeight_one_le hPeriod δ hδ) (fun f => f.normalizedHeight_zero δ hδ)
    (fun f => f.normalizedHeight_deriv_zero hs δ hδ) (fun f => f.normalizedHeight_deriv_two_zero hs hκ δ hδ)
    hRleft hRorder hRright (fun x hx => hXModel x hx.le) hcResLeft.continuousAt hcResRight.continuousAt
    hModelLeft hModelRight hΛ₀ (fun f => (f.signed_endpoints hκ δ hδ).1)
    (fun f => (f.signed_endpoints hκ δ hδ).2)
  let fU : U := ⟨f₀, hU₀⟩
  have hInvModel (x : ℝ) (hx : |x| < Λ f₀) : (E fU).symm x = x := by
    have hx₁ : x ∈ Icc (f₀.rescaledLeft δ hδ) (f₀.rescaledRight δ hδ) := by
      rw [hLeft, hRight, ← hΛ]
      exact abs_le.mp hx.le
    have h := (hGeom fU).forward_eq hx₁
    change E fU x = Lemma06ChartLimit.signedChart δ 0 (f₀.normalizedHeight δ hδ x) x at h
    have hxR : |x| < (1 / 8 : ℝ) / m ^ δ := by
      rw [hΛ] at hx
      exact hx.trans (hEndpointCollar.trans (hRorder.trans hRright))
    rw [hXModel x hxR.le, Lemma06ChartLimit.signedChart, heightCoordinate_profile] at h
    have hId : E fU x = x := by
      by_cases hx₀ : x < 0
      · rwa [ite_eq_left hx₀, abs_of_neg hx₀, neg_neg] at h
      · rwa [ite_eq_right hx₀, abs_of_nonneg (le_of_not_gt hx₀)] at h
    apply (E fU).injective
    rw [(E fU).apply_symm_apply, hId]
  have hSValue : f₀.volumePeriod = S := by
    unfold PositiveInitialNeckClass.volumePeriod
    rw [hProfile]
    exact initialLabelPeriod_modelGraph Fact.out hm hδ
  have hScale₀ : 0 < f₀.val.curvatureScale δ hδ := f₀.val.curvatureScale_pos hκ δ hδ
  have hNeckWidth : f₀.val.curvatureScale δ hδ * modelEndpoint δ c m < f₀.volumePeriod / 8 := by
    rw [hScale, hSValue, neckScale, mul_assoc]
    have h := hNeck.radius_lt.trans (by norm_num : (1 / 16 : ℝ) < 1 / 8)
    change S * modelNeckRadius δ c m < S / 8
    calc
      _ < S * (1 / 8 : ℝ) := mul_lt_mul_of_pos_left h hS
      _ = _ := by ring
  have hMargin₀ : f₀.LabelNeckMargin := by
    have hLeft' := (div_eq_iff hScale₀.ne').mp hLeft
    have hRight' := (div_eq_iff hScale₀.ne').mp hRight
    change f₀.labelLeft - f₀.labelCentre = _ at hLeft'
    change f₀.labelRight - f₀.labelCentre = _ at hRight'
    exact ⟨by nlinarith only [hNeckWidth, hLeft'], by nlinarith only [hNeckWidth, hRight']⟩
  have hMargin : ∀ᶠ f : D in 𝓝 f₀, f.LabelNeckMargin :=
    (PositiveInitialNeckClass.isOpen_labelNeckMargin hs hκ).mem_nhds hMargin₀
  have hΛCont : Continuous Λ := PositiveInitialNeckClass.continuous_signedEndpointModulus hs hκ δ hδ
  have hΛNear := continuousAt_const.eventually_lt hΛCont.continuousAt hLarge
  let scaleRatio (f : D) := f.val.minHeight ^ δ / f.val.curvatureScale δ hδ
  have hRatCont : Continuous scaleRatio :=
    (hMinCont.rpow_const (fun f => Or.inl f.val.minHeight_pos.ne')).div hScaleCont
      (fun f => (f.val.curvatureScale_pos hκ δ hδ).ne')
  have hRat₀ : cLambda * ε < scaleRatio f₀ ∧ scaleRatio f₀ < CLambda * ε := by
    simpa only [scaleRatio, hMin, hScale] using hScaleModel
  have hRatNear := (continuousAt_const.eventually_lt hRatCont.continuousAt hRat₀.1).and
    (hRatCont.continuousAt.eventually_lt continuousAt_const hRat₀.2)
  have hRad : 1 < (1 / 8 : ℝ) / m ^ δ :=
    (by linarith only [(le_max_right (Real.exp (3 * δ / 20 + 1)) 8).trans_lt hEndpoint] :
      1 < modelEndpoint δ c m).trans (hEndpointCollar.trans (hRorder.trans hRright))
  have hModelCore : EqOn (X f₀) (profile δ hδ)
      (Ioo (-((1 / 8 : ℝ) / m ^ δ)) ((1 / 8 : ℝ) / m ^ δ)) :=
    fun x hx => hXModel x (abs_lt.mpr hx).le
  have hCore3 := eventually_initial_core_jet_margin hJets (show 3 ≤ 11 by decide) hRad
    (show (0 : ℝ) < 1 / 2 by norm_num) _ hModelCore
  have hCore4 := eventually_initial_core_jet_margin hJets (show 4 ≤ 11 by decide) hRad
    (show (0 : ℝ) < 1 / 2 by norm_num) _ hModelCore
  have hUNear : ∀ᶠ f : D in 𝓝 f₀, f ∈ U := hUOpen.mem_nhds hU₀
  have hNear := hUNear.and (hMargin.and (hΛNear.and (hRatNear.and (hCore3.and hCore4))))
  obtain ⟨V, hV, hVOpen, hV₀⟩ := eventually_nhds_iff.mp hNear
  let i (f : V) : U := ⟨f, (hV f f.property).1⟩
  have hi : Continuous i := continuous_subtype_val.subtype_mk _
  have hRestrict : JointSpatialJets 4 (fun (f : V) x => (E (i f)).symm x) :=
    ⟨fun f => hInv.slices (i f), fun j hj => (hInv.joint j hj).comp
      ((hi.comp continuous_fst).prodMk continuous_snd)⟩
  refine ⟨V, hVOpen, hV₀, fun f => E (i f), hRestrict, ?_, ?_⟩
  · exact hInvModel
  · intro f
    obtain ⟨_, hM, hΛf, hRatio, h3, h4⟩ := hV f f.property
    refine ⟨hGeom (i f), hM, hΛf, hRatio, ?_⟩
    intro j hj₃ hj₄
    interval_cases j
    · exact h3
    · exact h4

end DropFormation.Manuscript.AppF.Prop01Model
