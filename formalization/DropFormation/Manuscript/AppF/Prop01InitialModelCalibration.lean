import DropFormation.Manuscript.AppF.Prop01InitialModelMembership
import DropFormation.Manuscript.AppF.Prop01InitialNormalizedNeck

/-!
# The initial model in the moving-neck normalization

The minimum and curvature selected by the common neck class give exactly
the model height and length. Therefore the actual normalized model agrees
with the distinguished profile on the whole inner collar.
-/

noncomputable section

namespace DropFormation.Manuscript.AppF.Prop01Model

open Set Similarity
open DropFormation.Manuscript.S02.Prop01Labels (volumeLabel)

private theorem labelHeight_eq_model_of_profile_eq {L m δ : ℝ} (hL : 0 < L) (hm : 0 < m)
    (hδ : 2 < δ) (f : C(AddCircle L, ℝ)) (hf : ∀ z, 0 < f z)
    (hEq : f = modelGraph hL hm δ hδ) :
    initialLabelHeight (liftCircle L f) (initialLabelIso hL f hf).symm =
      labelLift (volumePeriod L (modelRadius m δ hδ)) m δ hδ := by
  subst f
  exact initialLabelHeight_modelGraph hL hm hδ

private theorem deriv_deriv_eq_iteratedDeriv_two (h : ℝ → ℝ) :
    deriv (deriv h) = iteratedDeriv 2 h := by
  rw [show (2 : ℕ) = 1 + 1 by norm_num, iteratedDeriv_succ, iteratedDeriv_one]

/-- The exact model has the expected center, scale, and distinguished
inner-collar normalization in the common neck class. -/
theorem model_calibration_in_initialNeckClass {L s c κ a l r b m δ : ℝ} [Fact (0 < L)]
    (f : PositiveInitialNeckClass L s c κ (-(L / 2)) a l r b (L / 2))
    (hs : 23 / 2 < s) (hκ : 0 < κ) (hm : 0 < m) (hδ : 2 < δ)
    (hEq : f.val.val.continuousProfile = modelGraph Fact.out hm δ hδ) :
    let S := volumePeriod L (modelRadius m δ hδ)
    f.val.minHeight = m ∧ f.labelCentre = 0 ∧ f.val.curvatureScale δ hδ = neckScale S m δ ∧
      ∀ ζ : ℝ, |ζ| ≤ (1 / 8 : ℝ) / m ^ δ → f.normalizedHeight δ hδ ζ = profile δ hδ ζ := by
  let hL : 0 < L := Fact.out
  let S := volumePeriod L (modelRadius m δ hδ)
  have hS := volumePeriod_pos hL _ (modelRadius_pos hm δ hδ)
  have hPeriod : L / 2 = -(L / 2) + L := by ring
  have hMinHeight : f.val.minHeight = m := by
    rw [f.minHeight_eq_minimumRadius hPeriod, hEq]
    exact minimumRadius_modelGraph hL hm hδ
  have hAxialZero : f.axialHeight 0 = m := by
    unfold PositiveInitialNeckClass.axialHeight
    rw [hEq]
    simpa only [liftCircle, AddCircle.coe_zero] using modelGraph_zero hL hm δ hδ
  have hMinPoint : f.val.minPoint = 0 := by
    by_contra hNe
    have h0 : (0 : ℝ) ∈ Icc (-(L / 2)) (L / 2) := ⟨by linarith, by linarith⟩
    have h := f.val.singleNeck.min_strict 0 h0 (Ne.symm hNe)
    change f.val.minHeight < f.axialHeight 0 at h
    rw [hMinHeight, hAxialZero] at h
    exact (lt_irrefl m) h
  have hCentre : f.labelCentre = 0 := by
    change f.labelIso f.val.minPoint = _
    rw [hMinPoint]
    change volumeLabel (fun z _ => f.axialHeight z) (fun _ _ => 0) 0 0 0 0 = 0
    simp only [volumeLabel, intervalIntegral.integral_same, mul_zero, sub_zero]
  have hLabelHeight : f.labelHeight = labelLift S m δ hδ :=
    labelHeight_eq_model_of_profile_eq hL hm hδ _ f.property hEq
  have hZ (q : ℝ) : HasDerivAt f.labelIso.symm
      ((f.axialHeight (f.labelIso.symm q) ^ (2 : ℕ))⁻¹) q :=
    hasDerivAt_initialLabelIso_symm hL _ f.property q
  have hAt : f.labelIso.symm f.labelCentre = f.val.minPoint :=
    f.labelIso.symm_apply_apply _
  have hScaleSq := f.val.curvatureScale_sq_eq_label hs hκ δ hδ hZ hAt
  change f.val.curvatureScale δ hδ ^ (2 : ℕ) =
    f.val.minHeight * deriv (deriv (profile δ hδ)) 0 / deriv (deriv f.labelHeight) f.labelCentre at hScaleSq
  rw [hMinHeight, hLabelHeight, hCentre, deriv_deriv_eq_iteratedDeriv_two,
    deriv_deriv_eq_iteratedDeriv_two] at hScaleSq
  have hScale : f.val.curvatureScale δ hδ = neckScale S m δ :=
    (sq_eq_sq₀ (f.val.curvatureScale_pos hκ δ hδ).le (neckScale_pos hS hm).le).mp
      (hScaleSq.trans (neckScale_sq_eq_curvature_ratio hS hm hδ).symm)
  refine ⟨hMinHeight, hCentre, hScale, fun ζ hζ => ?_⟩
  have hmδ := Real.rpow_pos_of_pos hm δ
  have hInner : m ^ δ * |ζ| ≤ 1 / 8 := by
    simpa only [mul_comm] using (le_div_iff₀ hmδ).mp hζ
  simpa only [PositiveInitialNeckClass.normalizedHeight, modelNormalizedHeight, hMinHeight, hLabelHeight,
    hCentre, hScale, zero_add] using modelNormalizedHeight_eq_profile hS hm hδ hInner

/-- The left and right rescaled endpoints of the exact model are the
negative and positive values of the selected height coordinate. -/
theorem model_rescaled_endpoints_in_initialNeckClass {L s c κ l r b m δ : ℝ} [Fact (0 < L)]
    (f : PositiveInitialNeckClass L s c κ (-(L / 2)) (-b) l r b (L / 2))
    (hs : 23 / 2 < s) (hκ : 0 < κ) (hm : 0 < m) (hδ : 2 < δ)
    (hEq : f.val.val.continuousProfile = modelGraph Fact.out hm δ hδ)
    (hB : b = axialCoordinate (show 0 < L from Fact.out) (modelRadius m δ hδ)
      (modelRadius_pos hm δ hδ) (1 / 16)) :
    f.rescaledLeft δ hδ = -modelEndpoint δ c m ∧ f.rescaledRight δ hδ = modelEndpoint δ c m := by
  let hL : 0 < L := Fact.out
  let S := volumePeriod L (modelRadius m δ hδ)
  have hS := volumePeriod_pos hL _ (modelRadius_pos hm δ hδ)
  have hmδ := Real.rpow_pos_of_pos hm δ
  obtain ⟨_, hCentre, hScale, _⟩ := model_calibration_in_initialNeckClass f hs hκ hm hδ hEq
  have hAbsGeneric (g : C(AddCircle L, ℝ)) (hp : ∀ z, 0 < g z)
      (hg : g = modelGraph hL hm δ hδ) (x : ℝ) (hx : x ∈ Ioo (-b) b)
      (hLevel : liftCircle L g x = c) :
      |initialLabelIso hL g hp x / initialLabelPeriod g| = modelNeckRadius δ c m := by
    subst g
    exact model_normalized_label_abs_at_level hL hm hδ (by simpa only [← hB] using hx) hLevel
  have hAbs (x : ℝ) (hx : x ∈ Ioo (-b) b) (hLevel : f.axialHeight x = c) :
      |(f.labelIso x - f.labelCentre) / f.val.curvatureScale δ hδ| = modelEndpoint δ c m := by
    have hAbsUnit : |f.unitLabelIso x| = modelNeckRadius δ c m := by
      rw [show f.unitLabelIso x = initialLabelIso hL _ f.property x / initialLabelPeriod _ from
        initialNormalizedLabelIso_apply hL _ f.property x]
      exact hAbsGeneric _ f.property hEq x hx hLevel
    rw [hCentre, sub_zero, f.labelIso_eq_period_mul_unit, hScale, neckScale, abs_div,
      abs_mul, abs_of_pos f.volumePeriod_pos, abs_of_pos (mul_pos hS hmδ), hAbsUnit]
    have hSval : f.volumePeriod = S := by
      unfold PositiveInitialNeckClass.volumePeriod
      rw [hEq]
      exact initialLabelPeriod_modelGraph hL hm hδ
    rw [hSval, modelNeckRadius]
    field_simp [hS.ne', hmδ.ne']
    exact mul_comm _ _
  have hLeft : f.val.leftCrossing ∈ Ioo (-b) b :=
    ⟨f.val.singleNeck.left_window.1, f.val.singleNeck.left_window.2.trans
      (f.val.singleNeck.min_window.1.trans (f.val.singleNeck.min_window.2.trans
        (f.val.singleNeck.right_window.1.trans f.val.singleNeck.right_window.2)))⟩
  have hRight : f.val.rightCrossing ∈ Ioo (-b) b :=
    ⟨f.val.singleNeck.left_window.1.trans (f.val.singleNeck.left_window.2.trans
      (f.val.singleNeck.min_window.1.trans (f.val.singleNeck.min_window.2.trans
        f.val.singleNeck.right_window.1))), f.val.singleNeck.right_window.2⟩
  have hPositiveScale := f.val.curvatureScale_pos hκ δ hδ
  have hLeftAbs : |f.rescaledLeft δ hδ| = modelEndpoint δ c m :=
    hAbs f.val.leftCrossing hLeft f.val.singleNeck.left_level
  have hRightAbs : |f.rescaledRight δ hδ| = modelEndpoint δ c m :=
    hAbs f.val.rightCrossing hRight f.val.singleNeck.right_level
  have hLeftSign : f.rescaledLeft δ hδ < 0 :=
    div_neg_of_neg_of_pos (sub_neg.mpr f.labelLeft_lt_centre) hPositiveScale
  have hRightSign : 0 < f.rescaledRight δ hδ :=
    div_pos (sub_pos.mpr f.labelCentre_lt_right) hPositiveScale
  rw [abs_of_neg hLeftSign] at hLeftAbs
  exact ⟨neg_eq_iff_eq_neg.mp hLeftAbs, by simpa only [abs_of_pos hRightSign] using hRightAbs⟩

/-- The selected neck fits strictly inside two fixed collars of the
region where the model has its exact similarity profile. -/
theorem ModelLabelNeck.exists_rescaled_collars {m δ c : ℝ} {hδ : 2 < δ}
    (neck : ModelLabelNeck m δ hδ c) (hm : 0 < m) :
    ∃ r R : ℝ, modelEndpoint δ c m < r ∧ 0 < r ∧ r < R ∧ R < (1 / 8 : ℝ) / m ^ δ := by
  let L := modelEndpoint δ c m
  have hL : 0 < L := neck.endpoint_pos hm
  have hmδ : 0 < m ^ δ := Real.rpow_pos_of_pos hm _
  have hTwo : 2 * L < (1 / 8 : ℝ) / m ^ δ := by
    have h := neck.radius_lt
    change m ^ δ * L < 1 / 16 at h
    apply (lt_div_iff₀ hmδ).mpr
    calc
      2 * L * m ^ δ = 2 * (m ^ δ * L) := by ring
      _ < 1 / 8 := by linarith only [h]
  refine ⟨3 * L / 2, 7 * L / 4, ?_, ?_, ?_, ?_⟩
  · change L < 3 * L / 2
    linarith only [hL]
  · positivity
  · linarith only [hL]
  · exact (show 7 * L / 4 < 2 * L by linarith only [hL]).trans hTwo

end DropFormation.Manuscript.AppF.Prop01Model
