import DropFormation.Manuscript.S03.Prop01Continuity
import DropFormation.Manuscript.S04.Lemma01GainArithmetic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp

/-!
# Lemma 4.1, covariance and weighted integration

The analytic gain estimate uses the density proportional to the similarity
coordinate times the fifth inverse power of the height. Its first moment
is finite in the relevant exponent range, so the covariance argument only
uses integrability of the product and each of the two factors.
-/

open Filter MeasureTheory Set

noncomputable section

namespace DropFormation.Manuscript.S04.Lemma01Covariance

private theorem integral_add_pi {μ : Measure ℝ} {f g : ℝ → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) :
    ∫ x, (f + g) x ∂μ = (∫ x, f x ∂μ) + ∫ x, g x ∂μ := by
  simpa only [Pi.add_apply] using integral_add hf hg

private theorem integral_sub_pi {μ : Measure ℝ} {f g : ℝ → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) :
    ∫ x, (f - g) x ∂μ = (∫ x, f x ∂μ) - ∫ x, g x ∂μ := by
  simpa only [Pi.sub_apply] using integral_sub hf hg

def momentCovariance (μ : Measure ℝ) (f g : ℝ → ℝ) : ℝ :=
  (∫ x, f x * g x ∂μ) - (∫ x, f x ∂μ) * (∫ x, g x ∂μ)

/-- Expansion of the two-sample covariance identity for monotone functions. -/
theorem momentCovariance_nonneg_of_monotoneOn {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {s : Set ℝ} {f g : ℝ → ℝ} (hs : ∀ᵐ x ∂μ, x ∈ s)
    (hfm : MonotoneOn f s) (hgm : MonotoneOn g s)
    (hf : Integrable f μ) (hg : Integrable g μ)
    (hfg : Integrable (fun x => f x * g x) μ) :
    0 ≤ momentCovariance μ f g := by
  let F := ∫ x, f x ∂μ
  let G := ∫ x, g x ∂μ
  let M := ∫ x, f x * g x ∂μ
  have inner (x : ℝ) :
      (∫ y, (f x - f y) * (g x - g y) ∂μ) = f x * g x - f x * G - F * g x + M := by
    have heq (y : ℝ) : (f x - f y) * (g x - g y) =
        f x * g x - f x * g y - f y * g x + f y * g y := by ring
    simp only [heq]
    let C : ℝ → ℝ := fun _ => f x * g x
    let H : ℝ → ℝ := fun y => f x * g y
    let K : ℝ → ℝ := fun y => f y * g x
    have hC : Integrable C μ := integrable_const _
    have hH : Integrable H μ := hg.const_mul _
    have hK : Integrable K μ := hf.mul_const _
    change (∫ y, ((C - H - K) + (fun z => f z * g z)) y ∂μ) = _
    rw [integral_add_pi ((hC.sub hH).sub hK) hfg, integral_sub_pi (hC.sub hH) hK,
      integral_sub_pi hC hH]
    unfold C H K
    rw [integral_const, integral_const_mul, integral_mul_const]
    simp [F, G, M]
  have hNonneg : ∀ᵐ x ∂μ, 0 ≤ f x * g x - f x * G - F * g x + M := by
    filter_upwards [hs] with x hx
    rw [← inner x]
    apply integral_nonneg_of_ae
    filter_upwards [hs] with y hy
    rcases le_total y x with h | h
    · exact mul_nonneg (sub_nonneg.mpr (hfm hy hx h)) (sub_nonneg.mpr (hgm hy hx h))
    · exact mul_nonneg_of_nonpos_of_nonpos
        (sub_nonpos.mpr (hfm hx hy h)) (sub_nonpos.mpr (hgm hx hy h))
  let H : ℝ → ℝ := fun x => f x * G
  let K : ℝ → ℝ := fun x => F * g x
  let C : ℝ → ℝ := fun _ => M
  have hH : Integrable H μ := hf.mul_const _
  have hK : Integrable K μ := hg.const_mul _
  have hC : Integrable C μ := integrable_const _
  have hInt := integral_nonneg_of_ae hNonneg
  change 0 ≤ ∫ x, (((fun y => f y * g y) - H - K) + C) x ∂μ at hInt
  rw [integral_add_pi ((hfg.sub hH).sub hK) hC, integral_sub_pi (hfg.sub hH) hK,
    integral_sub_pi hfg hH] at hInt
  unfold H K C at hInt
  rw [integral_mul_const, integral_const_mul, integral_const] at hInt
  simp only [probReal_univ, one_smul] at hInt
  change 0 ≤ M - F * G - F * G + M at hInt
  change 0 ≤ M - F * G
  linarith

theorem sq_integral_le_integral_sq {μ : Measure ℝ} [IsProbabilityMeasure μ] {f : ℝ → ℝ}
    (hf : Integrable f μ) (hfsq : Integrable (fun x => f x ^ 2) μ) :
    (∫ x, f x ∂μ) ^ 2 ≤ ∫ x, f x ^ 2 ∂μ := by
  let m := ∫ x, f x ∂μ
  have hN : 0 ≤ ∫ x, (f x - m) ^ 2 ∂μ := integral_nonneg (fun x => sq_nonneg (f x - m))
  have heq (x : ℝ) : (f x - m) ^ 2 = f x ^ 2 - (2 * m) * f x + m ^ 2 := by ring
  simp only [heq] at hN
  let H : ℝ → ℝ := fun x => (2 * m) * f x
  let C : ℝ → ℝ := fun _ => m ^ 2
  have hH : Integrable H μ := hf.const_mul _
  have hC : Integrable C μ := integrable_const _
  change 0 ≤ ∫ x, (((fun y => f y ^ 2) - H) + C) x ∂μ at hN
  rw [integral_add_pi (hfsq.sub hH) hC, integral_sub_pi hfsq hH] at hN
  unfold H C at hN
  rw [integral_const_mul, integral_const] at hN
  simp only [probReal_univ, one_smul] at hN
  change 0 ≤ (∫ x, f x ^ 2 ∂μ) - (2 * m) * m + m ^ 2 at hN
  change m ^ 2 ≤ _
  linarith

open Similarity (heightCoordinate)

def heightDensity (δ x : ℝ) : ℝ := heightCoordinate δ x * x ^ (-5 : ℝ)

def heightRatio (c x : ℝ) : ℝ := x / (x + c)

def heightQuadratic (x : ℝ) : ℝ := x * (x - 1)

def logDerivativeFactor (δ x : ℝ) : ℝ :=
  let c := 2 * δ - 1
  4 - (3 - δ) * x - c * (c + 1) / 2 * heightRatio c x

theorem hasDerivAt_heightQuadratic_mul_density {δ x : ℝ} (hδ : 2 < δ) (hx : 1 < x) :
    HasDerivAt (fun y => heightQuadratic y * heightDensity δ y)
      (logDerivativeFactor δ x * heightDensity δ x) x := by
  have hx₀ : 0 < x := by linarith
  have hx₁ : 0 < x - 1 := by linarith
  have hxc : 0 < x + (2 * δ - 1) := by linarith
  have hZ := Similarity.hasDerivAt_heightCoordinate (by linarith : 1 < δ) hx
  have hPower := (hasDerivAt_id x).rpow_const (p := (-5 : ℝ)) (Or.inl hx₀.ne')
  have hG : HasDerivAt heightQuadratic (2 * x - 1) x := by
    refine ((hasDerivAt_id x).mul ((hasDerivAt_id x).sub_const 1)).congr_deriv ?_
    change 1 * (x - 1) + x * 1 = 2 * x - 1
    ring
  refine (hG.mul (hZ.mul hPower)).congr_deriv ?_
  simp only [heightQuadratic, heightDensity, logDerivativeFactor, heightRatio, id_eq, Pi.mul_apply]
  rw [Real.rpow_sub_one hx₀.ne']
  field_simp [hx₀.ne', hx₁.ne', hxc.ne']
  ring

/-- An explicit primitive of the derivative of the time-integrated response. -/
def weightPrimitive (c x : ℝ) : ℝ :=
  ((c - 1) ^ 2 / 2) *
    (Real.log (x + c) + c / (x + c) - (Real.log (1 + c) + c / (1 + c)))

theorem weightPrimitive_one (c : ℝ) : weightPrimitive c 1 = 0 := by simp [weightPrimitive]

theorem hasDerivAt_weightPrimitive {c x : ℝ} (hc : 0 < c) (hx : 1 < x) :
    HasDerivAt (weightPrimitive c) (((c - 1) ^ 2 / 2) * x / (x + c) ^ 2) x := by
  have hxC : 0 < x + c := by linarith
  have hxA := (hasDerivAt_id x).add_const c
  have hL := (Real.hasDerivAt_log hxC.ne').comp x hxA
  have hD := (hasDerivAt_const x c).div hxA hxC.ne'
  refine ((((hL.add hD).sub_const (Real.log (1 + c) + c / (1 + c))).const_mul
    ((c - 1) ^ 2 / 2))).congr_deriv ?_
  simp only [id_eq, mul_one, zero_mul, zero_sub]
  field_simp [hxC.ne']
  ring


open Asymptotics
open scoped Topology

theorem integrableOn_heightCoordinate_mul_rpow {δ a : ℝ} (hδ : 2 < δ)
    (hTail : δ + a < -1) :
    IntegrableOn (fun x => heightCoordinate δ x * x ^ a) (Ioi (1 : ℝ)) := by
  have hCont : ContinuousOn (fun x => heightCoordinate δ x * x ^ a) (Ici (1 : ℝ)) :=
    (Similarity.continuous_heightCoordinate hδ).continuousOn.mul
      (continuous_id.continuousOn.rpow_const (fun x hx =>
        Or.inl (zero_lt_one.trans_le (show 1 ≤ x from hx)).ne'))
  have hAsym := (Similarity.heightCoordinate_isEquivalent δ hδ).isBigO.mul
    (isBigO_refl (fun x : ℝ => x ^ a) atTop)
  have hAsym' : (fun x => heightCoordinate δ x * x ^ a) =O[atTop]
      (fun x : ℝ => x ^ (δ + a)) := by
    refine hAsym.congr' (EventuallyEq.rfl) ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    exact (Real.rpow_add (zero_lt_one.trans_le hx) δ a).symm
  have hAt : IntegrableAtFilter (fun x => heightCoordinate δ x * x ^ a) atTop volume :=
    hAsym'.integrableAtFilter
      ⟨Ici 1, Ici_mem_atTop 1, hCont.aestronglyMeasurable measurableSet_Ici⟩
      (integrableAtFilter_rpow_atTop_iff.mpr hTail)
  exact ((integrableOn_Ici_iff_integrableAtFilter_atTop).mpr
    ⟨hAt, hCont.locallyIntegrableOn measurableSet_Ici⟩).mono_set Ioi_subset_Ici_self

theorem integrableOn_heightDensity {δ : ℝ} (hδ : 2 < δ) (hδ' : δ < 3) :
    IntegrableOn (heightDensity δ) (Ioi (1 : ℝ)) :=
  integrableOn_heightCoordinate_mul_rpow hδ (by linarith : δ + (-5) < -1)

theorem integrableOn_heightDensity_mul_id {δ : ℝ} (hδ : 2 < δ) (hδ' : δ < 3) :
    IntegrableOn (fun x => heightDensity δ x * x) (Ioi (1 : ℝ)) := by
  refine (integrableOn_heightCoordinate_mul_rpow (a := -4) hδ (by linarith)).congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hx₀ : 0 < x := zero_lt_one.trans hx
  simp only [heightDensity, mul_assoc]
  rw [← Real.rpow_add_one hx₀.ne']
  norm_num

theorem heightDensity_pos {δ x : ℝ} (hδ : 2 < δ) (hx : 1 < x) :
    0 < heightDensity δ x :=
  mul_pos (mul_pos (Real.sqrt_pos_of_pos (by linarith))
    (Real.rpow_pos_of_pos (by linarith) _)) (Real.rpow_pos_of_pos (by linarith) _)

theorem heightDensity_mass_pos {δ : ℝ} (hδ : 2 < δ) (hδ' : δ < 3) :
    0 < ∫ x in Ioi (1 : ℝ), heightDensity δ x := by
  have hAN : 0 ≤ᵐ[volume.restrict (Ioi 1)] heightDensity δ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact (heightDensity_pos hδ hx).le
  refine (integral_pos_iff_support_of_nonneg_ae hAN (integrableOn_heightDensity hδ hδ')).mpr ?_
  have hAE : (Function.support (heightDensity δ)) =ᵐ[volume.restrict (Ioi 1)] univ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    change (heightDensity δ x ≠ 0) = True
    exact propext (iff_true_intro (heightDensity_pos hδ hx).ne')
  rw [measure_congr hAE, Measure.restrict_apply_univ, Real.volume_Ioi]
  simp

theorem monotoneOn_heightRatio {c : ℝ} (hc : 0 < c) :
    MonotoneOn (heightRatio c) (Ioi 1) := by
  intro x hx y hy hxy
  have hx' : 0 < x + c := by linarith [show 1 < x from hx]
  have hy' : 0 < y + c := by linarith [show 1 < y from hy]
  unfold heightRatio
  apply (div_le_div_iff₀ hx' hy').mpr
  nlinarith only [mul_le_mul_of_nonneg_right hxy hc.le]

theorem monotoneOn_weightPrimitive {c : ℝ} (hc : 0 < c) :
    MonotoneOn (weightPrimitive c) (Ioi 1) := by
  refine monotoneOn_of_deriv_nonneg (convex_Ioi _) ?_ ?_ ?_
  · exact fun x hx => (hasDerivAt_weightPrimitive hc hx).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ioi] at hx
    exact (hasDerivAt_weightPrimitive hc hx).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Ioi] at hx
    have hx' : 1 < x := hx
    rw [(hasDerivAt_weightPrimitive hc hx').deriv]
    exact div_nonneg (mul_nonneg (by positivity) (by linarith)) (sq_nonneg _)

theorem heightQuadratic_mul_weightPrimitive_deriv {c x : ℝ} (hc : 0 < c) (hx : 1 < x) :
    heightQuadratic x * deriv (weightPrimitive c) x =
      ((c - 1) ^ 2 / 2) * ((x - 1) * heightRatio c x ^ 2) := by
  have hxC : 0 < x + c := by linarith
  rw [(hasDerivAt_weightPrimitive hc hx).deriv]
  unfold heightQuadratic heightRatio
  field_simp [hxC.ne']


open scoped ENNReal NNReal

def heightMass (δ : ℝ) : ℝ := ∫ x in Ioi (1 : ℝ), heightDensity δ x

def densityWeight (δ x : ℝ) : ℝ≥0 := (heightDensity δ x / heightMass δ).toNNReal

def heightMeasure (δ : ℝ) : Measure ℝ :=
  (volume.restrict (Ioi (1 : ℝ))).withDensity fun x => (densityWeight δ x : ℝ≥0∞)

theorem measurable_heightDensity (δ : ℝ) : Measurable (heightDensity δ) := by
  unfold heightDensity heightCoordinate
  fun_prop

theorem measurable_densityWeight (δ : ℝ) : Measurable (densityWeight δ) := by
  unfold densityWeight
  exact ((measurable_heightDensity δ).div_const _).real_toNNReal

theorem densityWeight_eq {δ x : ℝ} (hδ : 2 < δ) (hδ' : δ < 3) (hx : 1 < x) :
    (densityWeight δ x : ℝ) = heightDensity δ x / heightMass δ :=
  Real.coe_toNNReal _ (div_nonneg (heightDensity_pos hδ hx).le (heightDensity_mass_pos hδ hδ').le)

theorem ae_mem_Ioi_heightMeasure (δ : ℝ) : ∀ᵐ x ∂heightMeasure δ, x ∈ Ioi (1 : ℝ) := by
  refine (ae_withDensity_iff (measurable_densityWeight δ).coe_nnreal_ennreal).2 ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  exact fun _ => hx

theorem heightMeasure_isProbability {δ : ℝ} (hδ : 2 < δ) (hδ' : δ < 3) :
    IsProbabilityMeasure (heightMeasure δ) := by
  constructor
  rw [heightMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hDen : 0 < heightMass δ := heightDensity_mass_pos hδ hδ'
  have hNN : ∀ᵐ x ∂volume.restrict (Ioi (1 : ℝ)), 0 ≤ heightDensity δ x / heightMass δ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact div_nonneg (heightDensity_pos hδ hx).le hDen.le
  have hEq : (fun x => (densityWeight δ x : ℝ≥0∞)) =ᵐ[volume.restrict (Ioi (1 : ℝ))]
      (fun x => ENNReal.ofReal (heightDensity δ x / heightMass δ)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    simp only [densityWeight, ENNReal.ofReal]
  rw [lintegral_congr_ae hEq,
    ← ofReal_integral_eq_lintegral_ofReal ((integrableOn_heightDensity hδ hδ').div_const _) hNN,
    integral_div]
  change ENNReal.ofReal (heightMass δ / heightMass δ) = 1
  simp [hDen.ne']

theorem integral_heightMeasure {δ : ℝ} (hδ : 2 < δ) (hδ' : δ < 3) (f : ℝ → ℝ) :
    ∫ x, f x ∂heightMeasure δ =
      (∫ x in Ioi (1 : ℝ), heightDensity δ x * f x) / heightMass δ := by
  rw [heightMeasure, integral_withDensity_eq_integral_smul (measurable_densityWeight δ),
    ← integral_div]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  simp only [NNReal.smul_def, smul_eq_mul, densityWeight_eq hδ hδ' hx]
  ring

theorem integrable_heightMeasure_iff {δ : ℝ} (hδ : 2 < δ) (hδ' : δ < 3) (f : ℝ → ℝ) :
    Integrable f (heightMeasure δ) ↔ IntegrableOn (fun x => heightDensity δ x * f x) (Ioi (1 : ℝ)) := by
  rw [heightMeasure, integrable_withDensity_iff_integrable_coe_smul (measurable_densityWeight δ)]
  have hDen : 0 < heightMass δ := heightDensity_mass_pos hδ hδ'
  have hEq : (fun x => (densityWeight δ x : ℝ) • f x) =ᵐ[volume.restrict (Ioi (1 : ℝ))]
      (fun x => (heightDensity δ x * f x) / heightMass δ) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    simp only [smul_eq_mul, densityWeight_eq hδ hδ' hx]
    ring
  rw [integrable_congr hEq]
  refine ⟨fun h => (h.mul_const (heightMass δ)).congr (Eventually.of_forall fun x => ?_),
    fun h => h.div_const _⟩
  exact div_mul_cancel₀ _ hDen.ne'


theorem heightMeasure_integrable_id {δ : ℝ} (hδ : 2 < δ) (hδ' : δ < 3) :
    Integrable (fun x => x) (heightMeasure δ) :=
  (integrable_heightMeasure_iff hδ hδ' _).2 (integrableOn_heightDensity_mul_id hδ hδ')

/-- The signed expectation identity from integrating the derivative of $GP\,w$.
The hypotheses give the two integrable derivative terms and vanishing traces
at the endpoints of the unbounded integration interval. -/
theorem integral_logDerivative_mul_eq_neg {δ : ℝ} (hδ : 2 < δ)
    {w w' : ℝ → ℝ} (hw : ∀ x ∈ Ioi (1 : ℝ), HasDerivAt w (w' x) x)
    (hLeft : IntegrableOn (fun x => logDerivativeFactor δ x * heightDensity δ x * w x)
      (Ioi (1 : ℝ)))
    (hRight : IntegrableOn (fun x => heightQuadratic x * heightDensity δ x * w' x)
      (Ioi (1 : ℝ)))
    (hZero : Tendsto (fun x => heightQuadratic x * heightDensity δ x * w x) (𝓝[>] 1) (𝓝 0))
    (hInfinity : Tendsto (fun x => heightQuadratic x * heightDensity δ x * w x) atTop (𝓝 0)) :
    (∫ x in Ioi (1 : ℝ), logDerivativeFactor δ x * heightDensity δ x * w x) =
      -(∫ x in Ioi (1 : ℝ), heightQuadratic x * heightDensity δ x * w' x) := by
  have h := integral_Ioi_mul_deriv_eq_deriv_mul
    (u := fun x => heightQuadratic x * heightDensity δ x)
    (u' := fun x => logDerivativeFactor δ x * heightDensity δ x)
    (v := w) (v' := w')
    (fun _ hx => hasDerivAt_heightQuadratic_mul_density hδ hx) hw hRight hLeft hZero hInfinity
  simp only [sub_self, zero_sub] at h
  linarith only [h]


theorem fourth_heightMoment_eq_mass (δ : ℝ) :
    Similarity.heightMoment 4 δ = 4 * heightMass δ := by
  change 4 * (∫ x in Ioi (1 : ℝ), heightCoordinate δ x * x ^ (-(4 : ℝ) - 1)) =
    4 * ∫ x in Ioi (1 : ℝ), heightCoordinate δ x * x ^ (-5 : ℝ)
  norm_num

theorem third_heightMoment_eq_weighted_id (δ : ℝ) :
    Similarity.heightMoment 3 δ =
      3 * ∫ x in Ioi (1 : ℝ), heightDensity δ x * x := by
  change 3 * (∫ x in Ioi (1 : ℝ), heightCoordinate δ x * x ^ (-(3 : ℝ) - 1)) =
    3 * ∫ x in Ioi (1 : ℝ), heightDensity δ x * x
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
  have h : 0 < x := zero_lt_one.trans hx
  simp only [heightDensity, mul_assoc]
  rw [← Real.rpow_add_one h.ne']
  norm_num

theorem heightMean_eq_of_selected {δ : ℝ} (hδ : 2 < δ)
    (hsel : Similarity.IsSelectedExponent δ hδ) :
    (∫ x, x ∂heightMeasure δ) =
      Lemma01GainArithmetic.profileMean (2 * δ - 1) := by
  have hδ' : δ < 3 := hsel.1
  have hm : 0 < heightMass δ := heightDensity_mass_pos hδ hδ'
  have hObs := (Similarity.isSelectedExponent_iff_selectionResidual_eq_zero
    hδ hδ').mp hsel
  unfold Similarity.selectionResidual at hObs
  rw [third_heightMoment_eq_weighted_id, fourth_heightMoment_eq_mass] at hObs
  rw [integral_heightMeasure hδ hδ' (fun x => x)]
  have hDen : 0 < δ - 1 := by linarith
  unfold Lemma01GainArithmetic.profileMean
  rw [show 2 * δ - 1 - 1 = 2 * (δ - 1) by ring]
  field_simp [hm.ne', hDen.ne'] at hObs ⊢
  nlinarith only [hObs]


theorem heightCoordinate_mul_rpow_isBigO {δ a : ℝ} (hδ : 2 < δ) :
    (fun x => heightCoordinate δ x * x ^ a) =O[atTop] (fun x : ℝ => x ^ (δ + a)) := by
  have hAsym := (Similarity.heightCoordinate_isEquivalent δ hδ).isBigO.mul
    (isBigO_refl (fun x : ℝ => x ^ a) atTop)
  refine hAsym.congr' (EventuallyEq.rfl) ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  exact (Real.rpow_add (zero_lt_one.trans_le hx) δ a).symm

theorem tendsto_heightQuadratic_mul_density_one {δ : ℝ} (hδ : 2 < δ) :
    Tendsto (fun x => heightQuadratic x * heightDensity δ x) (𝓝[>] 1) (𝓝 0) := by
  have hD : ContinuousAt (heightDensity δ) 1 :=
    (Similarity.continuous_heightCoordinate hδ).continuousAt.mul
      (continuousAt_id.rpow_const (Or.inl (one_ne_zero : (1 : ℝ) ≠ 0)))
  have hG : ContinuousAt heightQuadratic 1 := continuousAt_id.mul (continuousAt_id.sub_const 1)
  have hProd : ContinuousAt (fun x => heightQuadratic x * heightDensity δ x) 1 := hG.mul hD
  have hT : Tendsto (fun x => heightQuadratic x * heightDensity δ x)
      (𝓝[>] 1) (𝓝 (heightQuadratic 1 * heightDensity δ 1)) :=
    hProd.tendsto.mono_left nhdsWithin_le_nhds
  simpa only [heightQuadratic, sub_self, mul_zero, zero_mul] using hT

theorem tendsto_heightQuadratic_mul_density_atTop {δ : ℝ} (hδ : 2 < δ) (hδ' : δ < 3) :
    Tendsto (fun x => heightQuadratic x * heightDensity δ x) atTop (𝓝 0) := by
  have hEq : (fun x => heightQuadratic x * heightDensity δ x) =ᶠ[atTop]
      (fun x : ℝ => (heightCoordinate δ x * x ^ (-3 : ℝ)) * (1 - x⁻¹)) := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    have hx₀ : 0 < x := zero_lt_one.trans_le hx
    have hp : x ^ (-3 : ℝ) = x ^ (-5 : ℝ) * x ^ 2 := by
      rw [show (-3 : ℝ) = -5 + 2 by norm_num, Real.rpow_add hx₀]
      norm_num
    simp only [heightDensity, heightQuadratic, hp]
    field_simp [hx₀.ne']
  have hQ : Tendsto (fun x : ℝ => x ^ (δ - 3)) atTop (𝓝 0) := by
    simpa only [neg_sub] using tendsto_rpow_neg_atTop (sub_pos.mpr hδ')
  have hD := (heightCoordinate_mul_rpow_isBigO (a := (-3 : ℝ)) hδ).trans_tendsto hQ
  have hF : Tendsto (fun x : ℝ => 1 - x⁻¹) atTop (𝓝 1) := by
    simpa only [sub_zero] using
      ((tendsto_const_nhds : Tendsto (fun _ : ℝ => (1 : ℝ)) atTop (𝓝 1)).sub
        tendsto_inv_atTop_zero)
  simpa only [zero_mul] using (hD.mul hF).congr' hEq.symm

theorem heightRatio_bounds {c x : ℝ} (hc : 0 < c) (hx : 1 < x) :
    0 ≤ heightRatio c x ∧ heightRatio c x ≤ 1 := by
  have hxC : 0 < x + c := by linarith
  exact ⟨div_nonneg (by linarith) hxC.le, (div_le_one hxC).mpr (by linarith)⟩

theorem integrableOn_heightDensity_mul_heightRatio {δ c : ℝ}
    (hδ : 2 < δ) (hδ' : δ < 3) (hc : 0 < c) :
    IntegrableOn (fun x => heightDensity δ x * heightRatio c x) (Ioi (1 : ℝ)) := by
  apply Integrable.mono (integrableOn_heightDensity hδ hδ')
  · exact ((measurable_heightDensity δ).mul (by unfold heightRatio; fun_prop)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    obtain ⟨hNonneg, hOne⟩ := heightRatio_bounds hc hx
    rw [norm_mul, Real.norm_eq_abs (heightRatio c x), abs_of_nonneg hNonneg]
    exact mul_le_of_le_one_right (norm_nonneg _) hOne

theorem integrable_heightMeasure_heightRatio {δ c : ℝ}
    (hδ : 2 < δ) (hδ' : δ < 3) (hc : 0 < c) :
    Integrable (heightRatio c) (heightMeasure δ) :=
  (integrable_heightMeasure_iff hδ hδ' _).mpr (integrableOn_heightDensity_mul_heightRatio hδ hδ' hc)

theorem integrableOn_logDerivative_mul_density {δ : ℝ} (hδ : 2 < δ) (hδ' : δ < 3) :
    IntegrableOn (fun x => logDerivativeFactor δ x * heightDensity δ x) (Ioi (1 : ℝ)) := by
  let c := 2 * δ - 1
  have hc : 0 < c := by dsimp [c]; linarith
  have h4 := (integrableOn_heightDensity hδ hδ').const_mul 4
  have hX := (integrableOn_heightDensity_mul_id hδ hδ').const_mul (3 - δ)
  have hRat := (integrableOn_heightDensity_mul_heightRatio hδ hδ' hc).const_mul
    (c * (c + 1) / 2)
  refine ((h4.sub hX).sub hRat).congr (Eventually.of_forall fun x => ?_)
  simp only [Pi.sub_apply, logDerivativeFactor]
  unfold c
  ring

theorem integral_logDerivative_mul_density_eq_zero {δ : ℝ} (hδ : 2 < δ) (hδ' : δ < 3) :
    ∫ x in Ioi (1 : ℝ), logDerivativeFactor δ x * heightDensity δ x = 0 := by
  simpa only [mul_one, mul_zero, integral_zero, neg_zero] using
    integral_logDerivative_mul_eq_neg hδ (w := fun _ => 1) (w' := fun _ => 0)
      (fun x _ => hasDerivAt_const x 1)
      (by simpa only [mul_one] using integrableOn_logDerivative_mul_density hδ hδ')
      (by simp only [mul_zero, integrableOn_zero])
      (by simpa only [mul_one] using tendsto_heightQuadratic_mul_density_one hδ)
      (by simpa only [mul_one] using tendsto_heightQuadratic_mul_density_atTop hδ hδ')


private theorem isBigO_mul_rpow {f g : ℝ → ℝ} {a b : ℝ}
    (hf : f =O[atTop] (fun x : ℝ => x ^ a)) (hg : g =O[atTop] (fun x : ℝ => x ^ b)) :
    (fun x => f x * g x) =O[atTop] (fun x : ℝ => x ^ (a + b)) := by
  refine (hf.mul hg).congr' (EventuallyEq.rfl) ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  exact (Real.rpow_add (zero_lt_one.trans_le hx) a b).symm

theorem weightPrimitive_continuousOn {c : ℝ} (hc : 0 < c) :
    ContinuousOn (weightPrimitive c) (Ici 1) := by
  apply continuousOn_of_forall_continuousAt
  intro x hx
  have hxC : 0 < x + c := by linarith [show 1 ≤ x from hx]
  have hBase : ContinuousAt (fun y : ℝ => y + c) x := continuousAt_id.add continuousAt_const
  have hL : ContinuousAt (fun y : ℝ => Real.log (y + c)) x :=
    (Real.continuousAt_log hxC.ne').comp_of_eq hBase rfl
  have hD : ContinuousAt (fun y : ℝ => c / (y + c)) x :=
    continuousAt_const.div (continuousAt_id.add continuousAt_const) hxC.ne'
  exact ((hL.add hD).sub continuousAt_const).const_mul _

theorem weightPrimitive_isBigO_log {c : ℝ} (hc : 0 < c) :
    weightPrimitive c =O[atTop] Real.log := by
  have hShift : (fun x : ℝ => Real.log (x + c)) =O[atTop] (fun x : ℝ => Real.log (2 * x)) := by
    apply IsBigO.of_bound 1
    filter_upwards [eventually_ge_atTop (max 1 c)] with x hx
    have hx₁ : 1 ≤ x := (le_max_left _ _).trans hx
    have hcx : c ≤ x := (le_max_right _ _).trans hx
    have hL : 1 ≤ x + c := by linarith
    have hR : 1 ≤ 2 * x := by linarith
    simpa only [one_mul, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hL),
      abs_of_nonneg (Real.log_nonneg hR)] using
        Real.log_le_log (zero_lt_one.trans_le hL) (show x + c ≤ 2 * x by linarith)
  have hLog : (fun x : ℝ => Real.log (x + c)) =O[atTop] Real.log :=
    hShift.trans (Real.isBigO_log_const_mul_log_atTop 2)
  have hOne : (fun _ : ℝ => (1 : ℝ)) =O[atTop] Real.log := by
    apply IsBigO.of_bound 1
    filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop 1] with x hx
    simpa only [norm_one, one_mul, Real.norm_eq_abs, abs_of_nonneg (zero_le_one.trans hx)] using hx
  have hDiv : (fun x : ℝ => c / (x + c)) =O[atTop] (fun _ : ℝ => (1 : ℝ)) := by
    have hT : Tendsto (fun x : ℝ => c / (x + c)) atTop (𝓝 0) := by
      simpa only [div_eq_mul_inv, mul_zero, Function.comp_apply, id_eq] using
        (tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop c tendsto_id)).const_mul c
    exact isBigO_const_of_tendsto hT one_ne_zero
  have hC : (fun _ : ℝ => Real.log (1 + c) + c / (1 + c)) =O[atTop] Real.log :=
    (isBigO_const_const _ one_ne_zero _).trans hOne
  exact ((hLog.add (hDiv.trans hOne)).sub hC).const_mul_left _

theorem weightPrimitive_isBigO_rpow {c a : ℝ} (hc : 0 < c) (ha : 0 < a) :
    weightPrimitive c =O[atTop] (fun x : ℝ => x ^ a) :=
  (weightPrimitive_isBigO_log hc).trans (isLittleO_log_rpow_atTop ha).isBigO

theorem integrableOn_of_continuousOn_of_isBigO_rpow {f : ℝ → ℝ} {a : ℝ}
    (hCont : ContinuousOn f (Ici (1 : ℝ)))
    (hAsym : f =O[atTop] (fun x : ℝ => x ^ a)) (ha : a < -1) :
    IntegrableOn f (Ioi (1 : ℝ)) := by
  have hAt : IntegrableAtFilter f atTop volume :=
    hAsym.integrableAtFilter
      ⟨Ici 1, Ici_mem_atTop 1, hCont.aestronglyMeasurable measurableSet_Ici⟩
      (integrableAtFilter_rpow_atTop_iff.mpr ha)
  exact ((integrableOn_Ici_iff_integrableAtFilter_atTop).mpr
    ⟨hAt, hCont.locallyIntegrableOn measurableSet_Ici⟩).mono_set Ioi_subset_Ici_self

theorem integrableOn_heightDensity_mul_weightPrimitive {δ c : ℝ}
    (hδ : 2 < δ) (hδ' : δ < 3) (hc : 0 < c) :
    IntegrableOn (fun x => heightDensity δ x * weightPrimitive c x) (Ioi (1 : ℝ)) := by
  have ha : 0 < (3 - δ) / 2 := by linarith
  refine integrableOn_of_continuousOn_of_isBigO_rpow ?_
    (isBigO_mul_rpow (heightCoordinate_mul_rpow_isBigO (a := (-5 : ℝ)) hδ)
      (weightPrimitive_isBigO_rpow hc ha)) (by linarith)
  refine (ContinuousOn.mul ((Similarity.continuous_heightCoordinate hδ).continuousOn.mul ?_)
    (weightPrimitive_continuousOn hc))
  exact continuous_id.continuousOn.rpow_const (fun x hx =>
    Or.inl (zero_lt_one.trans_le (show 1 ≤ x from hx)).ne')


theorem heightMeasure_logDerivative_mean_zero {δ : ℝ} (hδ : 2 < δ) (hδ' : δ < 3) :
    ∫ x, logDerivativeFactor δ x ∂heightMeasure δ = 0 := by
  rw [integral_heightMeasure hδ hδ', show
    (∫ x in Ioi (1 : ℝ), heightDensity δ x * logDerivativeFactor δ x) =
      ∫ x in Ioi (1 : ℝ), logDerivativeFactor δ x * heightDensity δ x from
    integral_congr_ae (Eventually.of_forall (fun x => mul_comm _ _)),
    integral_logDerivative_mul_density_eq_zero hδ hδ', zero_div]

theorem heightRatio_mean_eq_of_selected {δ : ℝ} (hδ : 2 < δ)
    (hsel : Similarity.IsSelectedExponent δ hδ) :
    (∫ x, heightRatio (2 * δ - 1) x ∂heightMeasure δ) =
      Lemma01GainArithmetic.ratioMean (2 * δ - 1) := by
  let μ := heightMeasure δ
  let c := 2 * δ - 1
  let d := 3 - δ
  let B := c * (c + 1) / 2
  let F : ℝ → ℝ := fun _ => 4
  let H : ℝ → ℝ := fun x => d * x
  let K : ℝ → ℝ := fun x => B * heightRatio c x
  have hδ' : δ < 3 := hsel.1
  let _ : IsProbabilityMeasure μ := heightMeasure_isProbability hδ hδ'
  have hC₀ : 0 < c := by dsimp [c]; linarith
  have hC₁ : 0 < c - 1 := by dsimp [c]; linarith
  have hC₂ : 0 < c + 1 := by positivity
  have hB : 0 < B := by dsimp [B]; positivity
  have hF : Integrable F μ := integrable_const _
  have hH : Integrable H μ := (heightMeasure_integrable_id hδ hδ').const_mul _
  have hK : Integrable K μ := (integrable_heightMeasure_heightRatio hδ hδ' hC₀).const_mul _
  have hMean := heightMeasure_logDerivative_mean_zero hδ hδ'
  change (∫ x, (F - H - K) x ∂μ) = 0 at hMean
  rw [integral_sub_pi (hF.sub hH) hK, integral_sub_pi hF hH] at hMean
  unfold F H K at hMean
  rw [integral_const, integral_const_mul, integral_const_mul] at hMean
  simp only [probReal_univ, one_smul] at hMean
  change 4 - d * (∫ x, x ∂heightMeasure δ) -
    B * (∫ x, heightRatio c x ∂heightMeasure δ) = 0 at hMean
  rw [heightMean_eq_of_selected hδ hsel] at hMean
  change 4 - d * Lemma01GainArithmetic.profileMean c -
    B * (∫ x, heightRatio c x ∂heightMeasure δ) = 0 at hMean
  have hSolve : (∫ x, heightRatio c x ∂heightMeasure δ) =
      (4 - d * Lemma01GainArithmetic.profileMean c) / B := by
    exact (eq_div_iff hB.ne').mpr (by linarith only [hMean])
  change (∫ x, heightRatio c x ∂heightMeasure δ) = _
  rw [hSolve]
  have hDC : d = (5 - c) / 2 := by dsimp [c, d]; ring
  rw [hDC]
  change (4 - (5 - c) / 2 * Lemma01GainArithmetic.profileMean c) / B =
    Lemma01GainArithmetic.ratioMean c
  unfold Lemma01GainArithmetic.profileMean Lemma01GainArithmetic.ratioMean B
  field_simp [hC₀.ne', hC₁.ne', hC₂.ne']
  ring

theorem integrable_heightRatio_sq {δ c : ℝ} (hc : 0 < c)
    (hδ : 2 < δ) (hδ' : δ < 3) :
    Integrable (fun x => heightRatio c x ^ 2) (heightMeasure δ) := by
  let _ := heightMeasure_isProbability hδ hδ'
  apply Integrable.mono' (integrable_const (1 : ℝ))
  · unfold heightRatio
    exact Measurable.aestronglyMeasurable (by fun_prop)
  · filter_upwards [ae_mem_Ioi_heightMeasure δ] with x hx
    obtain ⟨hU₀, hU₁⟩ := heightRatio_bounds hc hx
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact pow_le_one₀ hU₀ hU₁

theorem heightRatio_quadratic_identity {c x : ℝ} (hc : 0 < c) (hx : 1 < x) :
    (x - 1) * heightRatio c x ^ 2 = x - c * heightRatio c x - (c + 1) * heightRatio c x ^ 2 := by
  have hxC : 0 < x + c := by linarith
  unfold heightRatio
  field_simp [hxC.ne']
  ring

theorem heightRatio_jensen {δ : ℝ} (hδ : 2 < δ)
    (hsel : Similarity.IsSelectedExponent δ hδ) (hcL : 10 / 3 < 2 * δ - 1)
    (hcU : 2 * δ - 1 < 67 / 20) :
    (∫ x, (x - 1) * heightRatio (2 * δ - 1) x ^ 2 ∂heightMeasure δ) ≤ 59 / 189 := by
  let μ := heightMeasure δ
  let c := 2 * δ - 1
  let f : ℝ → ℝ := fun x => x
  let g : ℝ → ℝ := heightRatio c
  let g₂ : ℝ → ℝ := fun x => g x ^ 2
  let G : ℝ → ℝ := fun x => c * g x
  let G₂ : ℝ → ℝ := fun x => (c + 1) * g₂ x
  have hδ' : δ < 3 := hsel.1
  have hc : 0 < c := by dsimp [c]; linarith
  have hC : 0 ≤ c + 1 := by positivity
  have hf : Integrable f μ := heightMeasure_integrable_id hδ hδ'
  have hg : Integrable g μ := integrable_heightMeasure_heightRatio hδ hδ' hc
  have hg₂ : Integrable g₂ μ := integrable_heightRatio_sq hc hδ hδ'
  let _ : IsProbabilityMeasure μ := heightMeasure_isProbability hδ hδ'
  have hG : Integrable G μ := hg.const_mul _
  have hG₂ : Integrable G₂ μ := hg₂.const_mul _
  have hI : (∫ x, (x - 1) * g x ^ 2 ∂μ) = ∫ x, (f - G - G₂) x ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [ae_mem_Ioi_heightMeasure δ] with x hx
    exact heightRatio_quadratic_identity hc hx
  change (∫ x, (x - 1) * g x ^ 2 ∂μ) ≤ _
  rw [hI, integral_sub_pi (hf.sub hG) hG₂, integral_sub_pi hf hG]
  unfold G G₂
  rw [integral_const_mul, integral_const_mul]
  have hMean : (∫ x, f x ∂μ) = Lemma01GainArithmetic.profileMean c := heightMean_eq_of_selected hδ hsel
  have hRatio : (∫ x, g x ∂μ) = Lemma01GainArithmetic.ratioMean c := heightRatio_mean_eq_of_selected hδ hsel
  have hJ := sq_integral_le_integral_sq hg hg₂
  have hz : 1 / 3 ≤ ∫ x, g x ∂μ := by
    rw [hRatio]
    exact Lemma01GainArithmetic.one_third_le_ratioMean hcL hcU
  calc
    _ ≤ Lemma01GainArithmetic.profileMean c - c * (∫ x, g x ∂μ) -
        (c + 1) * (∫ x, g x ∂μ) ^ 2 := by
      rw [hMean]
      exact sub_le_sub_left (mul_le_mul_of_nonneg_left hJ hC) _
    _ ≤ 59 / 189 := Lemma01GainArithmetic.jensenRemainder_le hcL hz


theorem integrableOn_heightDensity_mul_id_mul_weightPrimitive {δ c : ℝ}
    (hδ : 2 < δ) (hδ' : δ < 3) (hc : 0 < c) :
    IntegrableOn (fun x => heightDensity δ x * x * weightPrimitive c x) (Ioi (1 : ℝ)) := by
  have ha : 0 < (3 - δ) / 2 := by linarith
  have hg : IntegrableOn
      (fun x => (heightCoordinate δ x * x ^ (-4 : ℝ)) * weightPrimitive c x)
      (Ioi (1 : ℝ)) := by
    refine integrableOn_of_continuousOn_of_isBigO_rpow ?_
      (isBigO_mul_rpow (heightCoordinate_mul_rpow_isBigO (a := (-4 : ℝ)) hδ)
        (weightPrimitive_isBigO_rpow hc ha)) (by linarith)
    refine (ContinuousOn.mul ((Similarity.continuous_heightCoordinate hδ).continuousOn.mul ?_)
      (weightPrimitive_continuousOn hc))
    exact continuous_id.continuousOn.rpow_const (fun x hx =>
      Or.inl (zero_lt_one.trans_le (show 1 ≤ x from hx)).ne')
  refine hg.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hx₀ : 0 < x := zero_lt_one.trans hx
  have hPow : x ^ (-4 : ℝ) = x ^ (-5 : ℝ) * x := by
    rw [← Real.rpow_add_one hx₀.ne']
    norm_num
  rw [hPow, heightDensity]
  ring

theorem integrableOn_heightDensity_mul_heightRatio_mul_weightPrimitive {δ c : ℝ}
    (hδ : 2 < δ) (hδ' : δ < 3) (hc : 0 < c) :
    IntegrableOn (fun x => heightDensity δ x * heightRatio c x * weightPrimitive c x)
      (Ioi (1 : ℝ)) := by
  apply Integrable.mono (integrableOn_heightDensity_mul_weightPrimitive hδ hδ' hc)
  · exact ((measurable_heightDensity δ).mul (by unfold heightRatio; fun_prop)
      |>.mul (by unfold weightPrimitive; fun_prop)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    obtain ⟨hR₀, hR₁⟩ := heightRatio_bounds hc hx
    simp only [norm_mul, Real.norm_eq_abs (heightRatio c x), abs_of_nonneg hR₀]
    calc
      _ ≤ (‖heightDensity δ x‖ * 1) * ‖weightPrimitive c x‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hR₁ (norm_nonneg _)) (norm_nonneg _)
      _ = _ := by simp

theorem integrableOn_logDerivative_mul_density_mul_weightPrimitive {δ : ℝ}
    (hδ : 2 < δ) (hδ' : δ < 3) :
    IntegrableOn (fun x => logDerivativeFactor δ x * heightDensity δ x *
      weightPrimitive (2 * δ - 1) x) (Ioi (1 : ℝ)) := by
  let c := 2 * δ - 1
  have hc : 0 < c := by dsimp [c]; linarith
  have h₄ := (integrableOn_heightDensity_mul_weightPrimitive hδ hδ' hc).const_mul 4
  have hX := (integrableOn_heightDensity_mul_id_mul_weightPrimitive hδ hδ' hc).const_mul (3 - δ)
  have hU := (integrableOn_heightDensity_mul_heightRatio_mul_weightPrimitive hδ hδ' hc).const_mul
    (c * (c + 1) / 2)
  refine ((h₄.sub hX).sub hU).congr (Eventually.of_forall fun x => ?_)
  simp only [Pi.sub_apply, logDerivativeFactor]
  unfold c
  ring

theorem integrableOn_density_mul_heightRatio_remainder {δ c : ℝ}
    (hδ : 2 < δ) (hδ' : δ < 3) (hc : 0 < c) :
    IntegrableOn (fun x => heightDensity δ x * ((x - 1) * heightRatio c x ^ 2))
      (Ioi (1 : ℝ)) := by
  apply Integrable.mono (integrableOn_heightDensity_mul_id hδ hδ')
  · exact ((measurable_heightDensity δ).mul (by unfold heightRatio; fun_prop)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    obtain ⟨hR₀, hR₁⟩ := heightRatio_bounds hc hx
    have hD : 0 < heightDensity δ x := heightDensity_pos hδ hx
    have hx₁ : 0 < x - 1 := sub_pos.mpr hx
    have hx₀ : 0 < x := zero_lt_one.trans hx
    simp only [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hD.le
      (mul_nonneg hx₁.le (sq_nonneg _))), abs_of_nonneg (mul_nonneg hD.le hx₀.le)]
    refine mul_le_mul_of_nonneg_left ?_ hD.le
    exact (mul_le_of_le_one_right hx₁.le (pow_le_one₀ hR₀ hR₁)).trans (by linarith)

theorem integrableOn_heightQuadratic_mul_density_mul_weightDeriv {δ c : ℝ}
    (hδ : 2 < δ) (hδ' : δ < 3) (hc : 0 < c) :
    IntegrableOn (fun x => heightQuadratic x * heightDensity δ x * deriv (weightPrimitive c) x)
      (Ioi (1 : ℝ)) := by
  refine ((integrableOn_density_mul_heightRatio_remainder hδ hδ' hc).const_mul
    ((c - 1) ^ 2 / 2)).congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  calc
    _ = heightDensity δ x * (((c - 1) ^ 2 / 2) * ((x - 1) * heightRatio c x ^ 2)) := by ring
    _ = heightDensity δ x * (heightQuadratic x * deriv (weightPrimitive c) x) := by
      rw [heightQuadratic_mul_weightPrimitive_deriv hc hx]
    _ = _ := by ring

theorem tendsto_heightQuadratic_mul_density_mul_weightPrimitive_one {δ c : ℝ}
    (hδ : 2 < δ) (hc : 0 < c) :
    Tendsto (fun x => heightQuadratic x * heightDensity δ x * weightPrimitive c x)
      (𝓝[>] (1 : ℝ)) (𝓝 0) := by
  have hw : Tendsto (weightPrimitive c) (𝓝[>] (1 : ℝ)) (𝓝 0) := by
    simpa only [weightPrimitive_one]
      using ((weightPrimitive_continuousOn hc (1 : ℝ) (by simp)).mono Ioi_subset_Ici_self).tendsto
  simpa only [zero_mul] using (tendsto_heightQuadratic_mul_density_one hδ).mul hw

theorem tendsto_heightQuadratic_mul_density_mul_weightPrimitive_atTop {δ c : ℝ}
    (hδ : 2 < δ) (hδ' : δ < 3) (hc : 0 < c) :
    Tendsto (fun x => heightQuadratic x * heightDensity δ x * weightPrimitive c x) atTop (𝓝 0) := by
  have hG : heightQuadratic =O[atTop] (fun x : ℝ => x ^ (2 : ℝ)) := by
    apply IsBigO.of_bound 1
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    have hp : 0 ≤ x * (x - 1) := mul_nonneg (zero_le_one.trans hx) (sub_nonneg.mpr hx)
    simp only [heightQuadratic, Real.rpow_two, Real.norm_eq_abs, abs_of_nonneg hp,
      abs_of_nonneg (sq_nonneg x), one_mul]
    nlinarith
  have ha : 0 < (3 - δ) / 2 := by linarith
  have hBig := isBigO_mul_rpow
    (isBigO_mul_rpow hG (heightCoordinate_mul_rpow_isBigO (a := (-5 : ℝ)) hδ))
    (weightPrimitive_isBigO_rpow hc ha)
  have hExp : (2 + (δ + (-5))) + (3 - δ) / 2 = -(3 - δ) / 2 := by ring
  rw [hExp] at hBig
  exact hBig.trans_tendsto (by simpa only [neg_div] using tendsto_rpow_neg_atTop ha)

theorem integral_logDerivative_mul_density_mul_weightPrimitive_eq_neg {δ : ℝ}
    (hδ : 2 < δ) (hδ' : δ < 3) :
    (∫ x in Ioi (1 : ℝ), logDerivativeFactor δ x * heightDensity δ x *
      weightPrimitive (2 * δ - 1) x) =
      -(∫ x in Ioi (1 : ℝ), heightQuadratic x * heightDensity δ x *
        deriv (weightPrimitive (2 * δ - 1)) x) := by
  have hc : 0 < 2 * δ - 1 := by linarith
  exact integral_logDerivative_mul_eq_neg hδ
    (fun x hx => (hasDerivAt_weightPrimitive hc hx).congr_deriv
      (hasDerivAt_weightPrimitive hc hx).deriv.symm)
    (integrableOn_logDerivative_mul_density_mul_weightPrimitive hδ hδ')
    (integrableOn_heightQuadratic_mul_density_mul_weightDeriv hδ hδ' hc)
    (tendsto_heightQuadratic_mul_density_mul_weightPrimitive_one hδ hc)
    (tendsto_heightQuadratic_mul_density_mul_weightPrimitive_atTop hδ hδ' hc)


theorem heightCovariance_identity {δ : ℝ} (hδ : 2 < δ) (hδ' : δ < 3) :
    let c := 2 * δ - 1
    let μ := heightMeasure δ
    let w := weightPrimitive c
    (3 - δ) * momentCovariance μ id w + c * (c + 1) / 2 * momentCovariance μ (heightRatio c) w =
      ((c - 1) ^ 2 / 2) * ∫ x, (x - 1) * heightRatio c x ^ 2 ∂μ := by
  let c := 2 * δ - 1
  let d := 3 - δ
  let μ := heightMeasure δ
  let U := heightRatio c
  let w := weightPrimitive c
  let A := (c - 1) ^ 2 / 2
  let B := c * (c + 1) / 2
  let F : ℝ → ℝ := fun _ => 4
  let H : ℝ → ℝ := fun x => d * x
  let K : ℝ → ℝ := fun x => B * U x
  let Fw : ℝ → ℝ := fun x => 4 * w x
  let Hw : ℝ → ℝ := fun x => d * (x * w x)
  let Kw : ℝ → ℝ := fun x => B * (U x * w x)
  have hc : 0 < c := by dsimp [c]; linarith
  let _ : IsProbabilityMeasure μ := heightMeasure_isProbability hδ hδ'
  have hX := heightMeasure_integrable_id hδ hδ'
  have hU := integrable_heightMeasure_heightRatio hδ hδ' hc
  have hw : Integrable w μ := (integrable_heightMeasure_iff hδ hδ' _).2
    (integrableOn_heightDensity_mul_weightPrimitive hδ hδ' hc)
  have hXw : Integrable (fun x => x * w x) μ := (integrable_heightMeasure_iff hδ hδ' _).2
    ((integrableOn_heightDensity_mul_id_mul_weightPrimitive hδ hδ' hc).congr
      (Eventually.of_forall (fun x => mul_assoc (heightDensity δ x) x (w x))))
  have hUw : Integrable (fun x => U x * w x) μ := (integrable_heightMeasure_iff hδ hδ' _).2
    ((integrableOn_heightDensity_mul_heightRatio_mul_weightPrimitive hδ hδ' hc).congr
      (Eventually.of_forall (fun x => mul_assoc (heightDensity δ x) (U x) (w x))))
  have hF : Integrable F μ := integrable_const _
  have hH : Integrable H μ := hX.const_mul _
  have hK : Integrable K μ := hU.const_mul _
  have hFw : Integrable Fw μ := hw.const_mul _
  have hHw : Integrable Hw μ := hXw.const_mul _
  have hKw : Integrable Kw μ := hUw.const_mul _
  have hZero := heightMeasure_logDerivative_mean_zero hδ hδ'
  change (∫ x, (F - H - K) x ∂μ) = 0 at hZero
  rw [integral_sub_pi (hF.sub hH) hK, integral_sub_pi hF hH] at hZero
  unfold F H K at hZero
  rw [integral_const, integral_const_mul, integral_const_mul] at hZero
  simp only [probReal_univ, one_smul] at hZero
  have hLinear :
      (∫ x, logDerivativeFactor δ x * w x ∂μ) =
        4 * (∫ x, w x ∂μ) - d * (∫ x, x * w x ∂μ) - B * (∫ x, U x * w x ∂μ) := by
    have heq : (fun x => logDerivativeFactor δ x * w x) = Fw - Hw - Kw := by
      funext x
      simp only [logDerivativeFactor, Fw, Hw, Kw, Pi.sub_apply]
      unfold d B c U
      ring
    rw [heq, integral_sub_pi (hFw.sub hHw) hKw, integral_sub_pi hFw hHw]
    unfold Fw Hw Kw
    rw [integral_const_mul, integral_const_mul, integral_const_mul]
  have hIBP : (∫ x, logDerivativeFactor δ x * w x ∂μ) =
      -A * ∫ x, (x - 1) * U x ^ 2 ∂μ := by
    unfold μ
    rw [integral_heightMeasure hδ hδ', integral_heightMeasure hδ hδ']
    have hL :
        (∫ x in Ioi (1 : ℝ), heightDensity δ x * (logDerivativeFactor δ x * w x)) =
          ∫ x in Ioi (1 : ℝ), logDerivativeFactor δ x * heightDensity δ x * w x :=
      integral_congr_ae (Eventually.of_forall (fun x => by ring))
    have hR : (∫ x in Ioi (1 : ℝ), heightQuadratic x * heightDensity δ x *
        deriv (weightPrimitive c) x) = A *
        ∫ x in Ioi (1 : ℝ), heightDensity δ x * ((x - 1) * U x ^ 2) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
      calc
        _ = heightDensity δ x * (heightQuadratic x * deriv (weightPrimitive c) x) := by ring
        _ = _ := by rw [heightQuadratic_mul_weightPrimitive_deriv hc hx]; unfold A U; ring
    rw [hL, integral_logDerivative_mul_density_mul_weightPrimitive_eq_neg hδ hδ', ← show c = 2 * δ - 1 from rfl, hR]
    ring
  have hCenter := congrArg (fun t : ℝ => t * (∫ x, w x ∂μ)) hZero
  unfold momentCovariance
  change d * ((∫ x, x * w x ∂μ) - (∫ x, x ∂μ) * (∫ x, w x ∂μ)) +
    B * ((∫ x, U x * w x ∂μ) - (∫ x, U x ∂μ) * (∫ x, w x ∂μ)) =
      A * ∫ x, (x - 1) * U x ^ 2 ∂μ
  rw [hLinear] at hIBP
  nlinarith only [hCenter, hIBP]

theorem heightCovariance_gain_lt_five_sixths {δ : ℝ} (hδ : 2 < δ)
    (hsel : Similarity.IsSelectedExponent δ hδ)
    (hcL : 10 / 3 < 2 * δ - 1) (hcU : 2 * δ - 1 < 67 / 20) :
    (3 / 4) * momentCovariance (heightMeasure δ) id (weightPrimitive (2 * δ - 1)) < 5 / 6 := by
  let c := 2 * δ - 1
  let μ := heightMeasure δ
  let U := heightRatio c
  let w := weightPrimitive c
  let d := 3 - δ
  let A := (c - 1) ^ 2 / 2
  let B := c * (c + 1) / 2
  have hδ' : δ < 3 := hsel.1
  have hc : 0 < c := by linarith
  let _ : IsProbabilityMeasure μ := heightMeasure_isProbability hδ hδ'
  have hw : Integrable w μ := (integrable_heightMeasure_iff hδ hδ' _).2
    (integrableOn_heightDensity_mul_weightPrimitive hδ hδ' hc)
  have hU := integrable_heightMeasure_heightRatio hδ hδ' hc
  have hUw : Integrable (fun x => U x * w x) μ := (integrable_heightMeasure_iff hδ hδ' _).2
    ((integrableOn_heightDensity_mul_heightRatio_mul_weightPrimitive hδ hδ' hc).congr
      (Eventually.of_forall (fun x => mul_assoc (heightDensity δ x) (U x) (w x))))
  have hCovU : 0 ≤ momentCovariance μ U w :=
    momentCovariance_nonneg_of_monotoneOn (ae_mem_Ioi_heightMeasure δ)
      (monotoneOn_heightRatio hc) (monotoneOn_weightPrimitive hc) hU hw hUw
  have hCov := heightCovariance_identity hδ hδ'
  change d * momentCovariance μ id w + B * momentCovariance μ U w =
    A * ∫ x, (x - 1) * U x ^ 2 ∂μ at hCov
  have hJ := heightRatio_jensen hδ hsel hcL hcU
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hd : 0 < d := sub_pos.mpr hδ'
  have hBound : d * momentCovariance μ id w ≤ A * (59 / 189) := by
    linarith only [hCov, mul_nonneg hB hCovU, mul_le_mul_of_nonneg_left hJ hA]
  have hFactor : 3 * A / (4 * d) < 8 / 3 := by
    rw [show d = (5 - c) / 2 by dsimp [d, c]; ring]
    exact Lemma01GainArithmetic.covarianceFactor_lt hcL hcU
  change (3 / 4) * momentCovariance μ id w < (5 / 6 : ℝ)
  calc
    _ ≤ (3 / 4) * (A * (59 / 189) / d) :=
      mul_le_mul_of_nonneg_left ((le_div_iff₀ hd).mpr ((mul_comm _ _).trans_le hBound))
        (by norm_num)
    _ = (3 * A / (4 * d)) * (59 / 189) := by
      field_simp [hd.ne']
    _ < (8 / 3) * (59 / 189) := mul_lt_mul_of_pos_right hFactor (by norm_num)
    _ < 5 / 6 := by norm_num

end DropFormation.Manuscript.S04.Lemma01Covariance
