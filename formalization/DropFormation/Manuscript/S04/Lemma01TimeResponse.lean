import DropFormation.Manuscript.S04.Lemma01Covariance
import DropFormation.Manuscript.S04.Lemma01Signed
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Lemma 4.1, primitive for the time-integrated modulation

Along the height trajectory of the dilated similarity coordinate, the
derivative of the logarithmic primitive is the negative response factor.
-/

open Filter MeasureTheory Set
open scoped Topology

noncomputable section

namespace DropFormation.Manuscript.S04.Lemma01TimeResponse

open Similarity
open Lemma01Covariance (weightPrimitive hasDerivAt_weightPrimitive weightPrimitive_continuousOn
  weightPrimitive_one)

theorem weightPrimitive_eq_time_integral {δ x : ℝ} (hδ : 2 < δ) (hx : 1 < x) :
    weightPrimitive (2 * δ - 1) x =
      ∫ v in Ioi (0 : ℝ), responseModulation δ hδ
        (Real.exp (-responseRate δ * v) * heightCoordinate δ x) := by
  let c := 2 * δ - 1
  let γ := responseRate δ
  let z₀ := heightCoordinate δ x
  let z (v : ℝ) := Real.exp (-γ * v) * z₀
  let y (v : ℝ) := profile δ hδ (z v)
  let w := weightPrimitive c
  let f (v : ℝ) := responseModulation δ hδ (z v)
  have hc : 0 < c := by dsimp [c]; linarith
  have hγ : 0 < γ := responseRate_pos hδ
  have hδ₀ : 0 < δ := by linarith
  have hδ₁ : 0 < δ - 1 := by linarith
  have hZ₀ : 0 < z₀ := by
    unfold z₀ heightCoordinate
    exact mul_pos (Real.sqrt_pos_of_pos (by linarith)) (Real.rpow_pos_of_pos (by linarith) _)
  have hz (v : ℝ) : 0 < z v := mul_pos (Real.exp_pos _) hZ₀
  have hy (v : ℝ) : 1 < y v := one_lt_profile_of_pos δ hδ (hz v)
  have hRate : γ = δ / (2 * (δ - 1)) := by
    unfold γ responseRate qOfDelta
    field_simp [hδ₁.ne']
    ring
  have hZDer (v : ℝ) : HasDerivAt z (-γ * z v) v := by
    refine ((((hasDerivAt_const v (-γ)).mul (hasDerivAt_id v)).exp).mul_const z₀).congr_deriv ?_
    simp only [z, Pi.mul_apply, id_eq, zero_mul, zero_add, mul_one]
    ring
  have hDer (v : ℝ) : HasDerivAt (fun t => w (y t)) (-(f v)) v := by
    refine ((hasDerivAt_weightPrimitive hc (hy v)).comp v
      ((hasDerivAt_profile_of_pos δ hδ (hz v)).comp v (hZDer v))).congr_deriv ?_
    change (((c - 1) ^ 2 / 2) * y v / (y v + c) ^ 2 *
      ((y v - 1) * (y v + c) / (δ * (y v) * (z v)) * (-γ * z v))) =
      -((δ - 1) * (y v - 1) / (y v + c))
    have hy₀ : 0 < y v := zero_lt_one.trans (hy v)
    have hyc : 0 < y v + c := add_pos hy₀ hc
    rw [hRate]
    field_simp [hδ₀.ne', hδ₁.ne', hy₀.ne', hyc.ne', (hz v).ne']
    unfold c
    ring
  have hFInt : IntegrableOn f (Ioi (0 : ℝ)) := by
    have hBoundInt := (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hγ) 0).const_mul ((δ - 1) * z₀)
    apply Integrable.mono' hBoundInt
    · have hzC : Continuous z := by
        unfold z
        fun_prop
      exact ((continuous_responseModulation δ hδ).comp hzC).aestronglyMeasurable
    · apply ae_of_all
      intro v
      have hBound := responseModulation_le_abs_rpow δ hδ (z v) (r := 1)
        (by norm_num) (by norm_num)
      change ‖f v‖ ≤ (δ - 1) * z₀ * Real.exp (-γ * v)
      rw [Real.norm_eq_abs, abs_of_nonneg (responseModulation_nonneg δ hδ (z v))]
      rw [Real.rpow_one, abs_of_pos (hz v)] at hBound
      calc
        f v ≤ (δ - 1) * z v := hBound
        _ = _ := by unfold z; ring
  have hZLim : Tendsto z atTop (𝓝 0) := by
    have hTopBot : Tendsto (fun v : ℝ => -γ * v) atTop atBot :=
      (tendsto_const_mul_atBot_of_neg (neg_lt_zero.mpr hγ)).mpr tendsto_id
    simpa only [z, Function.comp_apply, zero_mul] using
      (Real.tendsto_exp_atBot.comp hTopBot).mul_const z₀
  have hYLim : Tendsto y atTop (𝓝 1) := by
    simpa only [y, Function.comp_def, profile_zero] using
      ((continuous_profile δ hδ).continuousAt (x := 0)).tendsto.comp hZLim
  have hYWithin : Tendsto y atTop (𝓝[Ici (1 : ℝ)] 1) :=
    tendsto_nhdsWithin_iff.mpr ⟨hYLim, Eventually.of_forall (fun v => (hy v).le)⟩
  have hWLim : Tendsto (fun v => w (y v)) atTop (𝓝 0) := by
    have hWc := weightPrimitive_continuousOn hc (1 : ℝ) (by simp)
    simpa only [w, Function.comp_def, weightPrimitive_one] using hWc.tendsto.comp hYWithin
  have hY₀ : y 0 = x := by
    symm
    apply eq_profile_of_heightCoordinate_eq hδ hx.le
    simp [z, abs_of_pos hZ₀, z₀]
  have hI := integral_Ioi_of_hasDerivAt_of_tendsto
    (hDer 0).continuousAt.continuousWithinAt (fun v _ => hDer v) hFInt.neg hWLim
  simp only [integral_neg, zero_sub, neg_inj, hY₀] at hI
  exact hI.symm


theorem integral_abs_heightResponse_eq_covariance {δ : ℝ} (hδ : 2 < δ)
    (hsel : IsSelectedExponent δ hδ) (hNonpos : ∀ v, heightResponse δ hδ v ≤ 0) :
    (∫ v in Ioi (0 : ℝ), |heightResponse δ hδ v|) =
      (3 / 4) * Lemma01Covariance.momentCovariance (Lemma01Covariance.heightMeasure δ)
        id (weightPrimitive (2 * δ - 1)) := by
  let j := ∫ y : ℝ, momentIntegrand δ hδ 4 y
  let D := signedResponseDensity δ
  let M := Lemma01Covariance.heightMass δ
  let μ := Lemma01Covariance.heightMeasure δ
  let w := weightPrimitive (2 * δ - 1)
  let P := Lemma01Covariance.heightDensity δ
  let q := qOfDelta δ
  let b (v x : ℝ) :=
    responseModulation δ hδ (Real.exp (-responseRate δ * v) * heightCoordinate δ x)
  have hδ' : δ < 3 := hsel.1
  have hc : 0 < 2 * δ - 1 := by linarith
  have hM : 0 < M := Lemma01Covariance.heightDensity_mass_pos hδ hδ'
  have h4 : δ < ((4 : ℕ) : ℝ) := by norm_num; linarith
  have hJ : j = 8 * M := by
    unfold j
    rw [full_moment_eq_two_mul_heightMoment δ hδ 4 h4,
      Lemma01Covariance.fourth_heightMoment_eq_mass]
    unfold M
    ring
  have hMean : (∫ x, x ∂μ) = 4 * q / 3 := by
    rw [show (∫ x, x ∂μ) = Lemma01GainArithmetic.profileMean (2 * δ - 1) from
      Lemma01Covariance.heightMean_eq_of_selected hδ hsel]
    unfold Lemma01GainArithmetic.profileMean q qOfDelta
    rw [show 2 * δ - 1 - 1 = 2 * (δ - 1) by ring]
    field_simp [show δ - 1 ≠ 0 by linarith]
  have hW := Lemma01Covariance.integrableOn_heightDensity_mul_weightPrimitive hδ hδ' hc
  have hXW := Lemma01Covariance.integrableOn_heightDensity_mul_id_mul_weightPrimitive hδ hδ' hc
  let F : ℝ → ℝ := fun x => (4 * q) * (P x * w x)
  let G : ℝ → ℝ := fun x => 3 * (P x * x * w x)
  have hF : IntegrableOn F (Ioi (1 : ℝ)) := hW.const_mul _
  have hG : IntegrableOn G (Ioi (1 : ℝ)) := hXW.const_mul _
  have hSplit : (∫ x in Ioi (1 : ℝ), D x * w x) = ∫ x in Ioi (1 : ℝ), (F - G) x := by
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [Pi.sub_apply, D, P, F, G, q, signedResponseDensity, Lemma01Covariance.heightDensity]
    ring
  have hSum : (∫ x in Ioi (1 : ℝ), (F - G) x) =
      (∫ x in Ioi (1 : ℝ), F x) - ∫ x in Ioi (1 : ℝ), G x := by
    simpa only [Pi.sub_apply] using integral_sub hF hG
  have hWμ := Lemma01Covariance.integral_heightMeasure hδ hδ' w
  have hXWμ := Lemma01Covariance.integral_heightMeasure hδ hδ' (fun x => x * w x)
  change (∫ x, w x ∂μ) = (∫ x in Ioi (1 : ℝ), P x * w x) / M at hWμ
  change (∫ x, x * w x ∂μ) = (∫ x in Ioi (1 : ℝ), P x * (x * w x)) / M at hXWμ
  have hEval : (∫ x in Ioi (1 : ℝ), D x * w x) =
      -3 * M * Lemma01Covariance.momentCovariance μ id w := by
    rw [hSplit, hSum]
    unfold F G
    rw [integral_const_mul, integral_const_mul]
    unfold Lemma01Covariance.momentCovariance
    simp only [id_eq, mul_assoc]
    rw [hMean, hWμ, hXWμ]
    field_simp [hM.ne']
    ring
  have hSwap := integral_integral_swap (f := fun v x => D x * b v x)
    (integrable_heightResponseIntegrand_prod hδ hδ')
  change (∫ v in Ioi (0 : ℝ), ∫ x in Ioi (1 : ℝ), D x * b v x) =
    (∫ x in Ioi (1 : ℝ), ∫ v in Ioi (0 : ℝ), D x * b v x) at hSwap
  calc
    _ = -(2 / j) * ∫ v in Ioi (0 : ℝ), ∫ x in Ioi (1 : ℝ), D x * b v x := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun v => ?_)
      change |heightResponse δ hδ v| = -(2 / j) * ∫ x in Ioi (1 : ℝ), D x * b v x
      rw [abs_of_nonpos (hNonpos v)]
      simp only [heightResponse, j, D, b]
      ring
    _ = -(2 / j) * ∫ x in Ioi (1 : ℝ), ∫ v in Ioi (0 : ℝ), D x * b v x := by rw [hSwap]
    _ = -(2 / j) * ∫ x in Ioi (1 : ℝ), D x * w x := by
      congr 1
      refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
      rw [integral_const_mul]
      exact congrArg (fun a => D x * a) (weightPrimitive_eq_time_integral hδ hx).symm
    _ = _ := by rw [hEval, hJ]; field_simp [hM.ne']; ring

end DropFormation.Manuscript.S04.Lemma01TimeResponse
