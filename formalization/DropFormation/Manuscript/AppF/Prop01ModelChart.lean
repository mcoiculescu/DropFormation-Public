import DropFormation.Manuscript.AppF.Prop01Model
import Mathlib.Data.Sign.Basic

/-!
# The signed chart of the initial model

The two normalized endpoints have the same height. Their common signed
radius is the exact height coordinate of that level. On an open interval
containing both endpoints the forward signed chart is the identity.
-/

noncomputable section

namespace DropFormation.Manuscript.AppF.Prop01Model

open Set Filter Similarity SignType
open scoped Topology

/-- The common signed endpoint modulus in (asm:initialscales). -/
def modelEndpoint (δ c₀ m : ℝ) : ℝ := heightCoordinate δ (c₀ / m)

/-- The radius of the sublevel arc on the unit label circle. -/
def modelNeckRadius (δ c₀ m : ℝ) : ℝ := m ^ δ * modelEndpoint δ c₀ m

/-- The exact model neck in the centered representative interval. -/
structure ModelLabelNeck (m δ : ℝ) (hδ : 2 < δ) (c₀ : ℝ) : Prop where
  radius_pos : 0 < modelNeckRadius δ c₀ m
  radius_lt : modelNeckRadius δ c₀ m < 1 / 16
  endpoint : liftCircle 1 (modelRadius m δ hδ) (modelNeckRadius δ c₀ m) = c₀
  transverse : 0 < deriv (liftCircle 1 (modelRadius m δ hδ)) (modelNeckRadius δ c₀ m)
  sublevel : ∀ x : ℝ, |x| ≤ 1 / 2 →
    (liftCircle 1 (modelRadius m δ hδ) x < c₀ ↔ |x| < modelNeckRadius δ c₀ m)

theorem exists_modelLabelNeck (δ : ℝ) (hδ : 2 < δ) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ c₀ ≤ 1 ∧ ∀ {m : ℝ}, 0 < m → m < c₀ →
      ModelLabelNeck m δ hδ c₀ := by
  obtain ⟨c₀, hc₀, hc₁, hModel⟩ := exists_model_neck δ hδ
  refine ⟨c₀, hc₀, hc₁, ?_⟩
  intro m hm hmc
  obtain ⟨r, hr₀, hr, hEdge, hSlope, hSub⟩ := hModel hm hmc
  have hrInner : |r| ≤ (1 / 8 : ℝ) := by
    rw [abs_of_pos hr₀]
    exact hr.le.trans (by norm_num)
  have hG : m * profile δ hδ (r / m ^ δ) = c₀ := by
    simpa only [lift_modelRadius_eq m δ hδ (hrInner.trans (by norm_num)),
      rawRadius_inner m δ hδ hrInner] using hEdge
  have hf : profile δ hδ (r / m ^ δ) = c₀ / m := by
    apply (eq_div_iff hm.ne').mpr
    simpa only [mul_comm] using hG
  have hPow := Real.rpow_pos_of_pos hm δ
  have hEndpoint : modelEndpoint δ c₀ m = r / m ^ δ := by
    rw [modelEndpoint, ← hf, heightCoordinate_profile, abs_of_pos (div_pos hr₀ hPow)]
  have hRadius : modelNeckRadius δ c₀ m = r := by
    rw [modelNeckRadius, hEndpoint, ← mul_div_assoc, mul_comm, mul_div_cancel_right₀ _ hPow.ne']
  refine ⟨hRadius ▸ hr₀, hRadius ▸ hr, ?_, ?_, ?_⟩
  · rwa [hRadius]
  · rwa [hRadius]
  · intro x hx
    simpa only [hRadius, labelLift, div_one] using hSub 1 x (by simpa only [div_one] using hx)

theorem ModelLabelNeck.endpoint_pos {δ m c₀ : ℝ} {hδ : 2 < δ}
    (neck : ModelLabelNeck m δ hδ c₀) (hm : 0 < m) : 0 < modelEndpoint δ c₀ m :=
  pos_of_mul_pos_right neck.radius_pos (Real.rpow_nonneg hm.le δ)

theorem ModelLabelNeck.exterior_height {δ m c₀ : ℝ} {hδ : 2 < δ}
    (neck : ModelLabelNeck m δ hδ c₀) {x : ℝ} (hx : |x| ≤ 1 / 2)
    (hOutside : modelNeckRadius δ c₀ m ≤ |x|) : c₀ ≤ liftCircle 1 (modelRadius m δ hδ) x :=
  le_of_not_gt fun h => hOutside.not_gt ((neck.sublevel x hx).mp h)

theorem ModelLabelNeck.left_endpoint {δ m c₀ : ℝ} {hδ : 2 < δ}
    (neck : ModelLabelNeck m δ hδ c₀) :
    liftCircle 1 (modelRadius m δ hδ) (-modelNeckRadius δ c₀ m) = c₀ :=
  ((even_lift_modelRadius m δ hδ) (modelNeckRadius δ c₀ m)).trans neck.endpoint

/-- The signed endpoints exceed every prescribed bound when the minimum is small. -/
theorem exists_modelEndpoint_gt (δ : ℝ) (hδ : 2 < δ) {c₀ : ℝ} (hc₀ : 0 < c₀) (R : ℝ) :
    ∃ mBound : ℝ, 0 < mBound ∧ ∀ m : ℝ, 0 < m → m < mBound →
      R < modelEndpoint δ c₀ m := by
  let Y := max R 0 + 1
  have hY : 0 ≤ Y := by dsimp [Y]; positivity
  obtain ⟨X, hX, hZ⟩ := exists_heightCoordinate_eq hδ hY
  have hX₀ : 0 < X := zero_lt_one.trans_le hX
  refine ⟨c₀ / X, div_pos hc₀ hX₀, ?_⟩
  intro m hm hmBound
  have hmX : X < c₀ / m := by
    apply (lt_div_iff₀ hm).mpr
    simpa only [mul_comm] using (lt_div_iff₀ hX₀).mp hmBound
  calc
    R < Y := (le_max_left R 0).trans_lt (lt_add_one _)
    _ = heightCoordinate δ X := hZ.symm
    _ < modelEndpoint δ c₀ m := strictMonoOn_heightCoordinate hδ hX (hX.trans hmX.le) hmX

/-- The model radius normalized by its height and curvature scales. -/
def modelNormalizedHeight (S m δ : ℝ) (hδ : 2 < δ) (ζ : ℝ) : ℝ :=
  labelLift S m δ hδ (neckScale S m δ * ζ) / m

theorem modelNormalizedHeight_eq_profile {S m δ : ℝ} (hS : 0 < S) (hm : 0 < m)
    (hδ : 2 < δ) {ζ : ℝ} (hInner : m ^ δ * |ζ| ≤ 1 / 8) :
    modelNormalizedHeight S m δ hδ ζ = profile δ hδ ζ := by
  have hScale : 0 < neckScale S m δ := neckScale_pos hS hm
  have hScaledLabel : (neckScale S m δ * ζ) / S = m ^ δ * ζ := by
    rw [neckScale, mul_assoc, mul_div_cancel_left₀ _ hS.ne']
  have hSmall : |(neckScale S m δ * ζ) / S| ≤ 1 / 8 := by
    rw [hScaledLabel, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hm _)]
    exact hInner
  rw [modelNormalizedHeight, labelLift_inner S m δ hδ hSmall,
    mul_div_cancel_left₀ _ hScale.ne', mul_div_cancel_left₀ _ hm.ne']

/-- The signed coordinate of the model in its normalized label variable. -/
def modelSignedForward (S m δ : ℝ) (hδ : 2 < δ) (ζ : ℝ) : ℝ :=
  (sign ζ : ℝ) * heightCoordinate δ (modelNormalizedHeight S m δ hδ ζ)

theorem modelSignedForward_eq_id {S m δ : ℝ} (hS : 0 < S) (hm : 0 < m)
    (hδ : 2 < δ) {ζ : ℝ} (hInner : m ^ δ * |ζ| ≤ 1 / 8) :
    modelSignedForward S m δ hδ ζ = ζ := by
  rw [modelSignedForward, modelNormalizedHeight_eq_profile hS hm hδ hInner,
    heightCoordinate_profile, sign_mul_abs]

/-- The inverse of the forward chart on the closed signed neck. -/
theorem ModelLabelNeck.modelSignedForward_bijOn {S m δ c₀ : ℝ} {hδ : 2 < δ}
    (neck : ModelLabelNeck m δ hδ c₀) (hS : 0 < S) (hm : 0 < m) :
    let D := Icc (-modelEndpoint δ c₀ m) (modelEndpoint δ c₀ m)
    BijOn (modelSignedForward S m δ hδ) D D := by
  dsimp only
  have hId : EqOn (modelSignedForward S m δ hδ) id
      (Icc (-modelEndpoint δ c₀ m) (modelEndpoint δ c₀ m)) := by
    intro ζ hζ
    have hMul := mul_le_mul_of_nonneg_left (abs_le.mpr hζ) (Real.rpow_nonneg hm.le δ)
    exact modelSignedForward_eq_id hS hm hδ (hMul.trans (neck.radius_lt.le.trans (by norm_num)))
  exact (Set.bijOn_id _).congr hId.symm

theorem modelNormalizedHeight_iteratedDeriv {S m δ : ℝ} (hS : 0 < S) (hm : 0 < m)
    (hδ : 2 < δ) {ζ : ℝ} (hInner : m ^ δ * |ζ| < 1 / 8) (j : ℕ) :
    iteratedDeriv j (modelNormalizedHeight S m δ hδ) ζ =
      iteratedDeriv j (profile δ hδ) ζ := by
  have hNear : ∀ᶠ z in 𝓝 ζ, m ^ δ * |z| < (1 / 8 : ℝ) :=
    (continuous_const.mul continuous_abs).continuousAt.eventually_lt continuousAt_const hInner
  have hEq : modelNormalizedHeight S m δ hδ =ᶠ[𝓝 ζ] profile δ hδ :=
    hNear.mono fun _ hz => modelNormalizedHeight_eq_profile hS hm hδ hz.le
  exact hEq.iteratedDeriv_eq j

/-- The normalized core derivatives of the initial model agree with the exact similarity
profile through every order. -/
theorem ModelLabelNeck.modelNormalizedHeight_core_iteratedDeriv
    {S m δ c₀ : ℝ} {hδ : 2 < δ} (neck : ModelLabelNeck m δ hδ c₀)
    (hS : 0 < S) (hm : 0 < m) (hLarge : 1 ≤ modelEndpoint δ c₀ m)
    (j : ℕ) {ζ : ℝ} (hζ : |ζ| ≤ 1) :
    iteratedDeriv j (modelNormalizedHeight S m δ hδ) ζ =
      iteratedDeriv j (profile δ hδ) ζ := by
  have hMul := mul_le_mul_of_nonneg_left (hζ.trans hLarge) (Real.rpow_nonneg hm.le δ)
  exact modelNormalizedHeight_iteratedDeriv hS hm hδ (hMul.trans_lt
    (neck.radius_lt.trans (by norm_num))) j

/-- The derivative suprema of the model on the normalization interval agree exactly
with those of the similarity profile. -/
theorem ModelLabelNeck.modelNormalizedHeight_core_jetSup {S m δ c₀ : ℝ} {hδ : 2 < δ}
    (neck : ModelLabelNeck m δ hδ c₀) (hS : 0 < S) (hm : 0 < m)
    (hLarge : 1 ≤ modelEndpoint δ c₀ m) (j : ℕ) :
    sSup ((fun ζ => |iteratedDeriv j (modelNormalizedHeight S m δ hδ) ζ|) '' Icc (-1 : ℝ) 1) =
      sSup ((fun ζ => |iteratedDeriv j (profile δ hδ) ζ|) '' Icc (-1 : ℝ) 1) := by
  apply congrArg sSup
  apply Set.image_congr
  intro ζ hζ
  rw [neck.modelNormalizedHeight_core_iteratedDeriv hS hm hLarge j (abs_le.mpr hζ)]

/-- The model neck expressed in the physical volume label. -/
def modelPhysicalNeck (S m δ : ℝ) (hδ : 2 < δ) (c₀ : ℝ) : Set ℝ :=
  {s | |s / S| ≤ 1 / 2 ∧ labelLift S m δ hδ s < c₀}

theorem ModelLabelNeck.modelPhysicalNeck_eq_Ioo {S m δ c₀ : ℝ} {hδ : 2 < δ}
    (neck : ModelLabelNeck m δ hδ c₀) (hS : 0 < S) :
    modelPhysicalNeck S m δ hδ c₀ =
      Ioo (-(neckScale S m δ * modelEndpoint δ c₀ m))
        (neckScale S m δ * modelEndpoint δ c₀ m) := by
  ext s
  have hFactor : S * modelNeckRadius δ c₀ m = neckScale S m δ * modelEndpoint δ c₀ m := by
    simp only [modelNeckRadius, neckScale, mul_assoc]
  change (|s / S| ≤ 1 / 2 ∧ labelLift S m δ hδ s < c₀) ↔
    -(neckScale S m δ * modelEndpoint δ c₀ m) < s ∧
      s < neckScale S m δ * modelEndpoint δ c₀ m
  have hSub : ∀ hs : |s / S| ≤ 1 / 2,
      labelLift S m δ hδ s < c₀ ↔ |s / S| < modelNeckRadius δ c₀ m :=
    fun hs => neck.sublevel (s / S) hs
  have hAbs : |s / S| < modelNeckRadius δ c₀ m ↔
      |s| < neckScale S m δ * modelEndpoint δ c₀ m := by
    rw [abs_div, abs_of_pos hS, div_lt_iff₀ hS, mul_comm _ S, hFactor]
  rw [← abs_lt]
  constructor
  · rintro ⟨hs, ht⟩
    exact hAbs.mp ((hSub hs).mp ht)
  · intro hs
    have hSmall := hAbs.mpr hs
    have hLarge : |s / S| ≤ 1 / 2 := hSmall.le.trans (neck.radius_lt.le.trans (by norm_num))
    exact ⟨hLarge, (hSub hLarge).mpr hSmall⟩

/-- The closed model neck is strictly inside the initial one-eighth window. -/
theorem ModelLabelNeck.modelPhysicalNeck_closure {S m δ c₀ : ℝ} {hδ : 2 < δ}
    (neck : ModelLabelNeck m δ hδ c₀) (hS : 0 < S) (hm : 0 < m) :
    closure (modelPhysicalNeck S m δ hδ c₀) ⊆ {s : ℝ | |s| < S / 8} := by
  let R := neckScale S m δ * modelEndpoint δ c₀ m
  have hFactor : R = S * modelNeckRadius δ c₀ m := by
    simp only [R, modelNeckRadius, neckScale, mul_assoc]
  have hR : 0 < R := mul_pos (neckScale_pos hS hm) (neck.endpoint_pos hm)
  rw [neck.modelPhysicalNeck_eq_Ioo hS, closure_Ioo (by linarith)]
  intro s hs
  change |s| < S / 8
  have habs : |s| ≤ R := abs_le.mpr hs
  have hRsmall : R < S / 16 := by
    rw [hFactor]
    calc
      _ < S * (1 / 16) := mul_lt_mul_of_pos_left neck.radius_lt hS
      _ = _ := by ring
  linarith

/-- The inverse of the normalized initial signed chart is the identity. Its slope
and higher derivatives give the strict chart margins throughout the closed neck. -/
theorem ModelLabelNeck.modelSignedInverse_margins {S m δ c₀ : ℝ} {hδ : 2 < δ}
    (neck : ModelLabelNeck m δ hδ c₀) (hS : 0 < S) (hm : 0 < m) :
    let D := Icc (-modelEndpoint δ c₀ m) (modelEndpoint δ c₀ m)
    InvOn id (modelSignedForward S m δ hδ) D D ∧
      ∀ y ∈ D, (2 / 3 : ℝ) < deriv (id : ℝ → ℝ) y ∧
        deriv (id : ℝ → ℝ) y < 3 / 2 ∧
        ∀ j : ℕ, 2 ≤ j → j ≤ 4 →
          (Real.sqrt (1 + y ^ 2)) ^ (j - 1) * |iteratedDeriv j (id : ℝ → ℝ) y| < 1 / 2 := by
  dsimp only
  have hId : EqOn (modelSignedForward S m δ hδ) id
      (Icc (-modelEndpoint δ c₀ m) (modelEndpoint δ c₀ m)) := by
    intro y hy
    have hMul := mul_le_mul_of_nonneg_left (abs_le.mpr hy) (Real.rpow_nonneg hm.le δ)
    exact modelSignedForward_eq_id hS hm hδ (hMul.trans (neck.radius_lt.le.trans (by norm_num)))
  refine ⟨⟨fun _ hy => hId hy, fun _ hy => hId hy⟩, ?_⟩
  intro y _
  rw [(hasDerivAt_id y).deriv]
  refine ⟨by norm_num, by norm_num, ?_⟩
  intro j hj _
  have hj₀ : j ≠ 0 := by omega
  have hj₁ : j ≠ 1 := by omega
  norm_num [iteratedDeriv_id, hj₀, hj₁]

/-- The two normalized core derivative margins of the selected proof hold for the
model because all derivatives coincide with those of the profile there. -/
theorem ModelLabelNeck.modelNormalizedHeight_core_jetSup_strict
    {S m δ c₀ : ℝ} {hδ : 2 < δ} (neck : ModelLabelNeck m δ hδ c₀)
    (hS : 0 < S) (hm : 0 < m) (hLarge : 1 ≤ modelEndpoint δ c₀ m) (j : ℕ) :
    sSup ((fun ζ => |iteratedDeriv j (modelNormalizedHeight S m δ hδ) ζ|) '' Icc (-1 : ℝ) 1) <
      sSup ((fun ζ => |iteratedDeriv j (profile δ hδ) ζ|) '' Icc (-1 : ℝ) 1) + 1 / 2 := by
  rw [neck.modelNormalizedHeight_core_jetSup hS hm hLarge j]
  exact lt_add_of_pos_right _ (by norm_num)

end DropFormation.Manuscript.AppF.Prop01Model
