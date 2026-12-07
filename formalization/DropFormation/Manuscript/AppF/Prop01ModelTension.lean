import DropFormation.Manuscript.AppF.Prop01Model
import DropFormation.Manuscript.S03.Prop01
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Initial moments and tension for the model in Proposition F.1

The neck integral changes variables at the two moving level crossings.
The two exterior integrals are uniformly bounded by positivity at the
crossing level. The neck range exhausts the real line as the initial
height tends to zero.
-/

noncomputable section

namespace DropFormation.Manuscript.AppF.Prop01ModelTension

open Filter MeasureTheory Set
open scoped Interval Topology

/-- The inverse-radius moment integrand on the normalized label circle. -/
def unitMomentIntegrand (m δ : ℝ) (hδ : 2 < δ) (k : ℕ) (x : ℝ) : ℝ :=
  (liftCircle 1 (Prop01Model.modelRadius m δ hδ) x ^ k)⁻¹

/-- The model moment over one period in the normalized label. -/
def modelUnitMoment (m δ : ℝ) (hδ : 2 < δ) (k : ℕ) : ℝ :=
  ∫ x in (-(1 / 2 : ℝ))..(1 / 2), unitMomentIntegrand m δ hδ k x

/-- The same moment in the physical volume label of period \(S\). -/
def modelLabelMoment (S m δ : ℝ) (hδ : 2 < δ) (k : ℕ) : ℝ :=
  ∫ s in (-(S / 2))..(S / 2), (Prop01Model.labelLift S m δ hδ s ^ k)⁻¹

/-- The initial tension ratio, using the model minimum \(m\). -/
def initialTension (S m δ : ℝ) (hδ : 2 < δ) : ℝ :=
  modelLabelMoment S m δ hδ 3 / (m * modelLabelMoment S m δ hδ 4)

/-- The model moment with its leading power of the initial height removed. -/
def normalizedModelMoment (m δ : ℝ) (hδ : 2 < δ) (k : ℕ) : ℝ :=
  m ^ ((k : ℝ) - δ) * modelUnitMoment m δ hδ k

theorem modelLabelMoment_eq_integral_Icc {S m δ : ℝ} (hS : 0 < S)
    (hδ : 2 < δ) (k : ℕ) :
    modelLabelMoment S m δ hδ k =
      ∫ s in Icc (-(S / 2)) (S / 2), (Prop01Model.labelLift S m δ hδ s ^ k)⁻¹ := by
  rw [modelLabelMoment, intervalIntegral.integral_of_le (show -(S / 2) ≤ S / 2 by linarith),
    ← integral_Icc_eq_integral_Ioc]

theorem modelLabelMoment_eq_scale {S m δ : ℝ} (hS : 0 < S) (hδ : 2 < δ) (k : ℕ) :
    modelLabelMoment S m δ hδ k = S * modelUnitMoment m δ hδ k := by
  change (∫ s in (-(S / 2))..(S / 2), unitMomentIntegrand m δ hδ k (s / S)) =
    S * ∫ x in (-(1 / 2 : ℝ))..(1 / 2), unitMomentIntegrand m δ hδ k x
  have hend : (S / 2) / S = 1 / 2 := by
    rw [div_div, mul_comm (2 : ℝ) S, ← div_div, div_self hS.ne']
  rw [intervalIntegral.integral_comp_div _ hS.ne', smul_eq_mul, neg_div, hend]

private theorem continuous_unitMomentIntegrand {m δ : ℝ} (hm : 0 < m)
    (hδ : 2 < δ) (k : ℕ) :
    Continuous (unitMomentIntegrand m δ hδ k) := by
  apply ((Prop01Model.contDiff_lift_modelRadius m δ hδ).continuous.pow k).inv₀
  intro x
  exact pow_ne_zero _ (Prop01Model.modelRadius_pos hm δ hδ (x : AddCircle (1 : ℝ))).ne'

private theorem unitMomentIntegrand_pos {m δ : ℝ} (hm : 0 < m)
    (hδ : 2 < δ) (k : ℕ) (x : ℝ) :
    0 < unitMomentIntegrand m δ hδ k x :=
  inv_pos.mpr (pow_pos (Prop01Model.modelRadius_pos hm δ hδ (x : AddCircle (1 : ℝ))) _)

private theorem modelUnitMoment_split {m δ r : ℝ} (hm : 0 < m)
    (hδ : 2 < δ) (k : ℕ) :
    modelUnitMoment m δ hδ k =
      (∫ x in -r..r, unitMomentIntegrand m δ hδ k x) +
        2 * ∫ x in r..(1 / 2), unitMomentIntegrand m δ hδ k x := by
  let g := unitMomentIntegrand m δ hδ k
  have hInt (a b : ℝ) : IntervalIntegrable g volume a b :=
    (continuous_unitMomentIntegrand hm hδ k).intervalIntegrable a b
  have hEven (x : ℝ) : g (-x) = g x := by
    dsimp only [g, unitMomentIntegrand]
    rw [Prop01Model.even_lift_modelRadius m δ hδ x]
  have hReflect : (∫ x in (-(1 / 2 : ℝ))..(-r), g x) = ∫ x in r..(1 / 2), g x := by
    simpa only [hEven] using
      (intervalIntegral.integral_comp_neg (a := r) (b := (1 / 2 : ℝ)) g).symm
  change (∫ x in (-(1 / 2 : ℝ))..(1 / 2), g x) =
    (∫ x in -r..r, g x) + 2 * ∫ x in r..(1 / 2), g x
  calc
    _ = (∫ x in (-(1 / 2 : ℝ))..r, g x) + ∫ x in r..(1 / 2), g x :=
      (intervalIntegral.integral_add_adjacent_intervals (hInt _ _) (hInt _ _)).symm
    _ = _ := by
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hInt (-(1 / 2)) (-r)) (hInt (-r) r), hReflect]
      ring

private theorem modelUnitMoment_neck {m δ r : ℝ} (hm : 0 < m)
    (hδ : 2 < δ) (hr : 0 < r) (hr₁ : r ≤ 1 / 8) (k : ℕ) :
    (∫ x in -r..r, unitMomentIntegrand m δ hδ k x) =
      (m ^ k)⁻¹ * m ^ δ *
        ∫ y in -(r / m ^ δ)..(r / m ^ δ), Similarity.momentIntegrand δ hδ k y := by
  let p := m ^ δ
  let g := Similarity.momentIntegrand δ hδ k
  have hp : 0 < p := Real.rpow_pos_of_pos hm _
  have hEq : (∫ x in -r..r, unitMomentIntegrand m δ hδ k x) =
      ∫ x in -r..r, (m ^ k)⁻¹ * g (x / p) := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le (by linarith : -r ≤ r)] at hx
    have hxSmall : |x| ≤ 1 / 8 := (abs_le.mpr hx).trans hr₁
    have hModel : liftCircle 1 (Prop01Model.modelRadius m δ hδ) x =
        m * Similarity.profile δ hδ (x / p) := by
      simpa only [Prop01Model.labelLift, div_one, Prop01Model.neckScale, one_mul, p] using
        (Prop01Model.labelLift_inner 1 m δ hδ (s := x) (by simpa only [div_one] using hxSmall))
    change (liftCircle 1 (Prop01Model.modelRadius m δ hδ) x ^ k)⁻¹ =
      (m ^ k)⁻¹ * (Similarity.profile δ hδ (x / p) ^ k)⁻¹
    rw [hModel, mul_pow, mul_inv_rev]
    exact mul_comm _ _
  rw [hEq, intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_div g hp.ne',
    smul_eq_mul, neg_div]
  change (m ^ k)⁻¹ * (p * ∫ y in -(r / p)..(r / p), g y) =
    (m ^ k)⁻¹ * p * ∫ y in -(r / p)..(r / p), g y
  rw [mul_assoc]

/-- The exact neck part and bounded remainder in the model moment expansion. -/
theorem modelMoment_split_at_level (δ : ℝ) (hδ : 2 < δ) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ c₀ ≤ 1 ∧ ∀ {m : ℝ}, 0 < m → m < c₀ →
      ∃ r : ℝ, 0 < r ∧ r < 1 / 16 ∧
        r / m ^ δ = Similarity.heightCoordinate δ (c₀ / m) ∧
        ∀ k : ℕ,
          let Y := Similarity.heightCoordinate δ (c₀ / m)
          let E := 2 * ∫ x in r..(1 / 2), unitMomentIntegrand m δ hδ k x
          0 ≤ E ∧ E ≤ (c₀ ^ k)⁻¹ ∧
            modelUnitMoment m δ hδ k =
              (m ^ k)⁻¹ * m ^ δ *
                (∫ y in -Y..Y, Similarity.momentIntegrand δ hδ k y) + E := by
  obtain ⟨c₀, hc₀, hc₁, hNeck⟩ := Prop01Model.exists_model_neck δ hδ
  refine ⟨c₀, hc₀, hc₁, ?_⟩
  intro m hm hm₀
  obtain ⟨r, hr, hrSmall, hrEq, _hSlope, hSublevel⟩ := hNeck hm hm₀
  let p := m ^ δ
  let Y := Similarity.heightCoordinate δ (c₀ / m)
  have hp : 0 < p := Real.rpow_pos_of_pos hm _
  have hr₁ : r ≤ (1 / 8 : ℝ) := hrSmall.le.trans (by norm_num)
  have hr₂ : r ≤ (1 / 2 : ℝ) := hr₁.trans (by norm_num)
  have hLabel (x : ℝ) :
      Prop01Model.labelLift 1 m δ hδ x =
        liftCircle 1 (Prop01Model.modelRadius m δ hδ) x := by
    rw [Prop01Model.labelLift, div_one]
  have hAt : m * Similarity.profile δ hδ (r / p) = c₀ := by
    have h := Prop01Model.labelLift_inner 1 m δ hδ (s := r)
      (by simpa only [div_one, abs_of_pos hr] using hr₁)
    rw [hLabel, Prop01Model.neckScale, one_mul] at h
    exact h.symm.trans hrEq
  have hProfile : Similarity.profile δ hδ (r / p) = c₀ / m :=
    (eq_div_iff hm.ne').mpr (by rw [mul_comm]; exact hAt)
  have hEdge : r / p = Y := by
    calc
      _ = Similarity.heightCoordinate δ (Similarity.profile δ hδ (r / p)) := by
        rw [Similarity.heightCoordinate_profile, abs_of_pos (div_pos hr hp)]
      _ = _ := by rw [hProfile]
  refine ⟨r, hr, hrSmall, hEdge, ?_⟩
  intro k
  dsimp only
  let g := unitMomentIntegrand m δ hδ k
  have hOuterPoint (x : ℝ) (hx : x ∈ Icc r (1 / 2)) :
      g x ≤ (c₀ ^ k)⁻¹ := by
    have hx₀ : 0 ≤ x := hr.le.trans hx.1
    have hBand := hSublevel 1 x (by simpa only [div_one, abs_of_nonneg hx₀] using hx.2)
    rw [hLabel, div_one, abs_of_nonneg hx₀] at hBand
    have hHeight : c₀ ≤ liftCircle 1 (Prop01Model.modelRadius m δ hδ) x :=
      le_of_not_gt fun h => hx.1.not_gt (hBand.mp h)
    exact (inv_le_inv₀
      (pow_pos (Prop01Model.modelRadius_pos hm δ hδ (x : AddCircle (1 : ℝ))) k)
      (pow_pos hc₀ k)).mpr (pow_le_pow_left₀ hc₀.le hHeight k)
  have hOuterUpper : (∫ x in r..(1 / 2), g x) ≤ (1 / 2 - r) * (c₀ ^ k)⁻¹ := by
    have h := intervalIntegral.integral_mono_on (μ := volume) hr₂
      ((continuous_unitMomentIntegrand hm hδ k).intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _) hOuterPoint
    rwa [intervalIntegral.integral_const, smul_eq_mul] at h
  have hOuterNonneg : 0 ≤ ∫ x in r..(1 / 2), g x :=
    intervalIntegral.integral_nonneg_of_forall hr₂
      fun x => (unitMomentIntegrand_pos hm hδ k x).le
  refine ⟨mul_nonneg (by norm_num) hOuterNonneg, ?_, ?_⟩
  · calc
      _ ≤ 2 * ((1 / 2 - r) * (c₀ ^ k)⁻¹) :=
        mul_le_mul_of_nonneg_left hOuterUpper (by norm_num)
      _ ≤ _ := by
        rw [← mul_assoc]
        exact mul_le_of_le_one_left (by positivity) (by linarith)
  · rw [modelUnitMoment_split (r := r) hm hδ k, modelUnitMoment_neck hm hδ hr hr₁ k, hEdge]

private theorem normalizedMoment_cancel {m δ : ℝ} (hm : 0 < m) (k : ℕ) :
    m ^ ((k : ℝ) - δ) * ((m ^ k)⁻¹ * m ^ δ) = 1 := by
  rw [Real.rpow_sub hm, Real.rpow_natCast, div_eq_mul_inv]
  calc
    _ = m ^ k * ((m ^ δ)⁻¹ * m ^ δ) * (m ^ k)⁻¹ := by ring
    _ = 1 := by
      rw [inv_mul_cancel₀ (Real.rpow_pos_of_pos hm δ).ne', mul_one,
        mul_inv_cancel₀ (pow_ne_zero k hm.ne')]

/-- The normalized initial moments converge to the canonical full-line moments. -/
theorem tendsto_normalizedModelMoment (δ : ℝ) (hδ : 2 < δ) (k : ℕ)
    (hk : δ < (k : ℝ)) :
    Tendsto (fun m => normalizedModelMoment m δ hδ k) (𝓝[>] 0)
      (𝓝 (∫ y : ℝ, Similarity.momentIntegrand δ hδ k y)) := by
  obtain ⟨c₀, hc₀, _hc₁, hSplit⟩ := modelMoment_split_at_level δ hδ
  let Y (m : ℝ) := Similarity.heightCoordinate δ (c₀ / m)
  let f := Similarity.momentIntegrand δ hδ k
  let core (m : ℝ) := ∫ y in -(Y m)..Y m, f y
  let I := ∫ y : ℝ, f y
  have hArg : Tendsto (fun m : ℝ => c₀ / m) (𝓝[>] 0) atTop := by
    simpa only [div_eq_mul_inv] using Tendsto.const_mul_atTop hc₀ tendsto_inv_nhdsGT_zero
  have hCoordinate : Tendsto (Similarity.heightCoordinate δ) atTop atTop :=
    (Similarity.heightCoordinate_isEquivalent δ hδ).symm.tendsto_atTop
      (tendsto_rpow_atTop (by linarith))
  have hY : Tendsto Y (𝓝[>] 0) atTop := hCoordinate.comp hArg
  have hNegY : Tendsto (fun m => -Y m) (𝓝[>] 0) atBot :=
    tendsto_neg_atTop_atBot.comp hY
  have hf : Integrable f := (Similarity.integrable_inv_profile_pow_iff δ hδ k).mpr hk
  have hCore : Tendsto core (𝓝[>] 0) (𝓝 I) :=
    intervalIntegral_tendsto_integral hf hNegY hY
  have hExponent : 0 < (k : ℝ) - δ := sub_pos.mpr hk
  have hPow : Tendsto (fun m : ℝ => m ^ ((k : ℝ) - δ)) (𝓝[>] 0) (𝓝 0) := by
    have hcont := (Real.continuous_rpow_const hExponent.le).continuousAt (x := (0 : ℝ))
    simpa only [Real.zero_rpow hExponent.ne'] using hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hUpper : Tendsto (fun m => core m + m ^ ((k : ℝ) - δ) * (c₀ ^ k)⁻¹)
      (𝓝[>] 0) (𝓝 I) := by
    simpa only [zero_mul, add_zero] using
      hCore.add (hPow.mul (tendsto_const_nhds (x := (c₀ ^ k)⁻¹)))
  have hlt : ∀ᶠ m in 𝓝[>] (0 : ℝ), m < c₀ :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hc₀)
  have hbounds : ∀ᶠ m in 𝓝[>] 0, core m ≤ normalizedModelMoment m δ hδ k ∧
      normalizedModelMoment m δ hδ k ≤ core m + m ^ ((k : ℝ) - δ) * (c₀ ^ k)⁻¹ := by
    filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0), hlt] with m hm hm₀
    obtain ⟨r, _hr, _hr₁, _hEdge, hMoment⟩ := hSplit hm hm₀
    obtain ⟨hE₀, hE, hEq⟩ := hMoment k
    let E := 2 * ∫ x in r..(1 / 2), unitMomentIntegrand m δ hδ k x
    change 0 ≤ E at hE₀
    change E ≤ (c₀ ^ k)⁻¹ at hE
    change modelUnitMoment m δ hδ k = (m ^ k)⁻¹ * m ^ δ * core m + E at hEq
    have hmPos : 0 < m := hm
    have hM : 0 ≤ m ^ ((k : ℝ) - δ) := Real.rpow_nonneg hmPos.le _
    rw [normalizedModelMoment, hEq, mul_add, ← mul_assoc, normalizedMoment_cancel hmPos, one_mul]
    exact ⟨le_add_of_nonneg_right (mul_nonneg hM hE₀),
      by linarith only [mul_le_mul_of_nonneg_left hE hM]⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hCore hUpper
    (hbounds.mono fun _ h => h.1) (hbounds.mono fun _ h => h.2)

/-- Normalization by the physical period gives the same limit for any positive period. -/
theorem tendsto_normalizedModelLabelMoment (δ : ℝ) (hδ : 2 < δ) (k : ℕ)
    (hk : δ < (k : ℝ)) (S : ℝ → ℝ)
    (hS : ∀ᶠ m in 𝓝[>] (0 : ℝ), 0 < S m) :
    Tendsto (fun m => m ^ ((k : ℝ) - δ) * (modelLabelMoment (S m) m δ hδ k / S m))
      (𝓝[>] 0) (𝓝 (∫ y : ℝ, Similarity.momentIntegrand δ hδ k y)) := by
  apply (tendsto_normalizedModelMoment δ hδ k hk).congr'
  filter_upwards [hS] with m hm
  simp only [normalizedModelMoment, modelLabelMoment_eq_scale hm,
    mul_div_cancel_left₀ _ hm.ne']

/-- The physical volume period cancels in the model ratio. -/
theorem initialTension_eq_normalized {S m δ : ℝ} (hS : 0 < S) (hm : 0 < m)
    (hδ : 2 < δ) :
    initialTension S m δ hδ =
      normalizedModelMoment m δ hδ 3 / normalizedModelMoment m δ hδ 4 := by
  have hExp : m ^ ((4 : ℝ) - δ) = m ^ ((3 : ℝ) - δ) * m := by
    rw [show (4 : ℝ) - δ = (3 - δ) + 1 by ring, Real.rpow_add hm, Real.rpow_one]
  let N := modelUnitMoment m δ hδ 3
  let D := modelUnitMoment m δ hδ 4
  let p := m ^ ((3 : ℝ) - δ)
  simp only [initialTension, modelLabelMoment_eq_scale hS, normalizedModelMoment, Nat.cast_ofNat]
  rw [hExp]
  change (S * N) / (m * (S * D)) = (p * N) / (p * m * D)
  rw [mul_left_comm m S D, mul_div_mul_left _ _ hS.ne', mul_assoc,
    mul_div_mul_left _ _ (Real.rpow_pos_of_pos hm _).ne']

/-- The model initial tension tends to the selected ratio from Proposition 3.1. -/
theorem tendsto_selected_initialTension (S : ℝ → ℝ)
    (hS : ∀ᶠ m in 𝓝[>] (0 : ℝ), 0 < S m) :
    Tendsto (fun m => initialTension (S m) m S03.Prop01.deltaZero S03.Prop01.two_lt_deltaZero)
      (𝓝[>] 0) (𝓝 S03.Prop01.selectedTension) := by
  let δ := S03.Prop01.deltaZero
  have hδ : 2 < δ := S03.Prop01.two_lt_deltaZero
  have hSelection := S03.Prop01.deltaZero_selected
  have h3 : δ < (3 : ℝ) := hSelection.1
  have h4 : δ < (4 : ℕ) := by norm_num; linarith
  have hN := tendsto_normalizedModelMoment δ hδ 3 (by simpa using h3)
  have hD := tendsto_normalizedModelMoment δ hδ 4 h4
  have hD₀ : 0 < ∫ y : ℝ, Similarity.momentIntegrand δ hδ 4 y :=
    Similarity.integral_inv_profile_pow_pos δ hδ 4 h4
  have hRatio := hN.div hD hD₀.ne'
  have hSelected :
      (∫ y : ℝ, Similarity.momentIntegrand δ hδ 3 y) /
          (∫ y : ℝ, Similarity.momentIntegrand δ hδ 4 y) = S03.Prop01.selectedTension :=
    hSelection.2.2.2.trans (S03.Prop01MomentSeries.tension_eq_delta
      S03.Prop01.one_lt_selectedTension).symm
  rw [hSelected] at hRatio
  apply hRatio.congr'
  filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0), hS] with m hm hSm
  exact (initialTension_eq_normalized hSm hm hδ).symm

/-- One initial-height threshold gives the manuscript's strict tension margin for all periods. -/
theorem selected_initialTension_close {η : ℝ} (hη : 0 < η) :
    ∃ m₁ : ℝ, 0 < m₁ ∧ ∀ {m S : ℝ}, 0 < m → m < m₁ → 0 < S →
      |initialTension S m S03.Prop01.deltaZero S03.Prop01.two_lt_deltaZero -
        S03.Prop01.selectedTension| < η / 4 := by
  have h := tendsto_selected_initialTension (fun _ => 1)
    (Eventually.of_forall fun _ => zero_lt_one)
  have hClose : ∀ᶠ m in 𝓝[>] (0 : ℝ),
      |initialTension 1 m S03.Prop01.deltaZero S03.Prop01.two_lt_deltaZero -
        S03.Prop01.selectedTension| < η / 4 := by
    simpa only [Real.dist_eq] using Metric.tendsto_nhds.mp h (η / 4) (by positivity)
  obtain ⟨m₁, hm₁, hSmall⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hClose
  refine ⟨m₁, hm₁, ?_⟩
  intro m S hm hm₀ hS
  rw [initialTension_eq_normalized hS hm,
    ← initialTension_eq_normalized zero_lt_one hm]
  exact hSmall (show m ∈ Ioo (0 : ℝ) m₁ from ⟨hm, hm₀⟩)

end DropFormation.Manuscript.AppF.Prop01ModelTension
