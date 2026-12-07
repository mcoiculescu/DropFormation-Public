import DropFormation.Manuscript.S04.Lemma01Signed
import Mathlib.Analysis.Calculus.FDeriv.Measurable

/-!
# The weighted absolute moment and response decay in Lemma 4.1

Change variables on the positive branch using the height coordinate, and
then reflect to the other branch using the evenness of the absolute flux.
-/

namespace DropFormation.Similarity

open Filter Function MeasureTheory Set
open scoped Topology

theorem integrableOn_weighted_responsePotentialFlux {δ r : ℝ}
    (hδ : 2 < δ) (hr : 0 < r) (hrν : r < 3 / δ - 1) :
    IntegrableOn (fun y : ℝ ↦ |y| ^ r * |y * deriv (responsePotential δ hδ) y|)
      (Ioi (0 : ℝ)) := by
  let F := fun y : ℝ ↦ |y| ^ r * |y * deriv (responsePotential δ hδ) y|
  change IntegrableOn F (Ioi 0)
  rw [← image_heightCoordinate_Ioi δ hδ]
  have hD (x : ℝ) (hx : x ∈ Ioi (1 : ℝ)) :
      HasDerivWithinAt (heightCoordinate δ) (deriv (heightCoordinate δ) x) (Ioi 1) x :=
    HasDerivAt.hasDerivWithinAt
      (hasDerivAt_heightCoordinate (one_lt_two.trans hδ) hx).differentiableAt.hasDerivAt
  have hm : MonotoneOn (heightCoordinate δ) (Ioi 1) :=
    ((strictMonoOn_heightCoordinate hδ).mono Ioi_subset_Ici_self).monotoneOn
  rw [integrableOn_image_iff_integrableOn_deriv_smul_of_monotoneOn measurableSet_Ioi hD hm]
  refine (integrableOn_weightedHeightDensity hδ hr hrν).congr_fun ?_ measurableSet_Ioi
  intro x hx
  have hZ : 0 < heightCoordinate δ x := heightCoordinate_pos_of_one_lt δ hδ hx
  have hx' : 1 < x := hx
  have hc : 0 < 2 * δ - 1 := by linarith
  have hx1 : 0 < x - 1 := sub_pos.mpr hx'
  have hxc : 0 < x + (2 * δ - 1) := by linarith
  have hD₀ : 0 ≤ deriv (heightCoordinate δ) x := by
    rw [(hasDerivAt_heightCoordinate (one_lt_two.trans hδ) hx').deriv]
    positivity
  have hchain := congrArg abs (deriv_responsePotential_heightCoordinate δ hδ hx')
  rw [abs_mul, abs_of_nonneg hD₀] at hchain
  symm
  change deriv (heightCoordinate δ) x *
    (|heightCoordinate δ x| ^ r *
      |heightCoordinate δ x * deriv (responsePotential δ hδ) (heightCoordinate δ x)|) = _
  rw [abs_of_pos hZ, abs_mul, abs_of_pos hZ]
  calc
    _ = (heightCoordinate δ x ^ r * heightCoordinate δ x) *
        (|deriv (responsePotential δ hδ) (heightCoordinate δ x)| *
          deriv (heightCoordinate δ) x) := by ring
    _ = _ := by
      rw [hchain]
      simp only [weightedHeightDensity, signedResponseDensity, abs_mul, abs_of_pos hZ]
      ring

/-- The \(|y|^r\)-weighted absolute flux is integrable when \(r<3/\delta-1\). -/
theorem integrable_weighted_responsePotentialFlux {δ r : ℝ}
    (hδ : 2 < δ) (hr : 0 < r) (hrν : r < 3 / δ - 1) :
    Integrable (fun y : ℝ ↦ |y| ^ r * |y * deriv (responsePotential δ hδ) y|) := by
  let F := fun y : ℝ ↦ |y| ^ r * |y * deriv (responsePotential δ hδ) y|
  change Integrable F
  have heven : Function.Even F := by
    intro y
    simp only [F, abs_neg, deriv_responsePotential_neg, neg_mul_neg]
  have hright : IntegrableOn F (Ioi 0) := integrableOn_weighted_responsePotentialFlux hδ hr hrν
  have hleft : IntegrableOn F (Iic 0) := by
    rw [← Measure.map_neg_eq_self (volume : Measure ℝ)]
    let e : MeasurableEmbedding fun y : ℝ ↦ -y := (Homeomorph.neg ℝ).measurableEmbedding
    rw [e.integrableOn_map_iff]
    have heven_comp : F ∘ (fun y : ℝ ↦ -y) = F := funext heven
    have hpreimage : (fun y : ℝ ↦ -y) ⁻¹' Iic 0 = Ici 0 := by
      ext y
      simp
    rw [heven_comp, hpreimage]
    exact (integrableOn_Ici_iff_integrableOn_Ioi).mpr hright
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ)), integrableOn_union]
  exact ⟨hleft, hright⟩

private theorem measurable_signedResponseIntegrand_prod {δ : ℝ} (hδ : 2 < δ) :
    Measurable (fun z : ℝ × ℝ ↦ signedResponseIntegrand δ hδ z.1 z.2) := by
  have hDeriv : Measurable (fun z : ℝ × ℝ ↦ deriv (responsePotential δ hδ) z.2) :=
    (measurable_deriv _).comp measurable_snd
  have hScale : Continuous (fun z : ℝ × ℝ ↦ Real.exp (-responseRate δ * z.1) * z.2) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_fst)).mul continuous_snd
  exact (measurable_snd.mul hDeriv).mul
    ((continuous_responseModulation δ hδ).measurable.comp hScale.measurable)

theorem measurable_signedResponse {δ : ℝ} (hδ : 2 < δ) :
    Measurable (signedResponse δ hδ) :=
  measurable_const.mul (StronglyMeasurable.integral_prod_right'
    (measurable_signedResponseIntegrand_prod hδ).stronglyMeasurable (ν := volume)).measurable

/-- The signed-label moment gives the exponential bound on the response kernel. -/
theorem signedResponse_exponential_bound {δ r : ℝ} (hδ : 2 < δ) (hδ' : δ < 3)
    (hr : 0 < r) (hrν : r < 3 / δ - 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v : ℝ,
      |signedResponse δ hδ v| ≤ C * Real.exp (-(r * responseRate δ) * v) := by
  let j : ℝ := ∫ y : ℝ, momentIntegrand δ hδ 4 y
  let w := fun y : ℝ ↦ |y| ^ r * |y * deriv (responsePotential δ hδ) y|
  let A : ℝ := ∫ y, w y
  have hj : 0 < j := integral_inv_profile_pow_pos δ hδ 4 (by norm_num; linarith)
  have hW : Integrable w := integrable_weighted_responsePotentialFlux hδ hr hrν
  have hA : 0 ≤ A :=
    integral_nonneg fun y ↦ mul_nonneg (Real.rpow_nonneg (abs_nonneg y) _) (abs_nonneg _)
  have hδ₁ : 0 ≤ δ - 1 := by linarith
  have hr₂ : r ≤ 2 := by
    have hdiv : 3 / δ < 3 := (div_lt_iff₀ (by linarith : 0 < δ)).mpr (by linarith)
    linarith
  refine ⟨j⁻¹ * (δ - 1) * A, mul_nonneg (mul_nonneg (inv_nonneg.mpr hj.le) hδ₁) hA, ?_⟩
  intro v
  let B : ℝ := (δ - 1) * Real.exp (-(r * responseRate δ) * v)
  have hDom (y : ℝ) : ‖signedResponseIntegrand δ hδ v y‖ ≤ B * w y := by
    rw [signedResponseIntegrand, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (responseModulation_nonneg δ hδ _)]
    calc
      _ ≤ |y * deriv (responsePotential δ hδ) y| *
          ((δ - 1) * |Real.exp (-responseRate δ * v) * y| ^ r) :=
        mul_le_mul_of_nonneg_left (responseModulation_le_abs_rpow δ hδ _ hr hr₂) (abs_nonneg _)
      _ = _ := by
        rw [abs_mul (Real.exp _) y, abs_of_nonneg (Real.exp_nonneg _),
          Real.mul_rpow (Real.exp_nonneg _) (abs_nonneg y), ← Real.exp_mul,
          show -responseRate δ * v * r = -(r * responseRate δ) * v by ring]
        dsimp only [B, w]
        ring
  have hDomInt : Integrable (fun y ↦ B * w y) := hW.const_mul B
  have hInt : Integrable (signedResponseIntegrand δ hδ v) :=
    hDomInt.mono'
      ((measurable_signedResponseIntegrand_prod hδ).comp measurable_prodMk_left).aestronglyMeasurable
      (Filter.Eventually.of_forall hDom)
  have hBound : |∫ y, signedResponseIntegrand δ hδ v y| ≤ B * A := by
    have hIntegral := (norm_integral_le_integral_norm (signedResponseIntegrand δ hδ v)).trans
      (integral_mono hInt.norm hDomInt hDom)
    simpa only [Real.norm_eq_abs, integral_const_mul, A] using hIntegral
  change |j⁻¹ * (∫ y, signedResponseIntegrand δ hδ v y)| ≤ _
  rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hj.le)]
  calc
    _ ≤ j⁻¹ * (B * A) := mul_le_mul_of_nonneg_left hBound (inv_nonneg.mpr hj.le)
    _ = _ := by dsimp only [B]; ring

theorem exists_weighted_signedResponseGain_lt_one_from_signedTail {δ : ℝ}
    (hδ : 2 < δ) (hδ' : δ < 3) (hgain : weightedResponseGain (signedResponse δ hδ) 0 < 1) :
    ∃ μ : ℝ, 0 < μ ∧ μ ≤ 1 / 100 ∧ weightedResponseGain (signedResponse δ hδ) μ < 1 ∧
      IntegrableOn (fun v : ℝ ↦ Real.exp (μ * v) * |signedResponse δ hδ v|) (Ioi 0) := by
  let r : ℝ := (3 / δ - 1) / 2
  have hν : 0 < 3 / δ - 1 :=
    sub_pos.mpr ((lt_div_iff₀ (by linarith : 0 < δ)).mpr (by linarith))
  have hr : 0 < r := by dsimp only [r]; linarith
  have hrν : r < 3 / δ - 1 := by dsimp only [r]; linarith
  obtain ⟨C, hC₀, hC⟩ := signedResponse_exponential_bound hδ hδ' hr hrν
  let rate := r * responseRate δ
  have hrate : 0 < rate := mul_pos hr (responseRate_pos hδ)
  let k := signedResponse δ hδ
  let F := fun μ v : ℝ ↦ Real.exp (μ * v) * |k v|
  let M := fun v : ℝ ↦ C * Real.exp (-(rate / 2) * v)
  let m := volume.restrict (Ioi (0 : ℝ))
  have hMeas (μ : ℝ) : Measurable (F μ) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).measurable.mul
      (continuous_abs.measurable.comp (measurable_signedResponse hδ))
  have hMajor : Integrable M m :=
    (integrableOn_exp_mul_Ioi (a := -(rate / 2)) (by linarith) 0).const_mul C
  have hDom {μ : ℝ} (hμ : μ ≤ rate / 2) : ∀ᵐ v ∂m, ‖F μ v‖ ≤ M v := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with v hv
    have hv₀ : 0 < v := hv
    dsimp only [F, M]
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_nonneg _) (abs_nonneg _))]
    calc
      _ ≤ Real.exp (μ * v) * (C * Real.exp (-rate * v)) :=
        mul_le_mul_of_nonneg_left (hC v) (Real.exp_nonneg _)
      _ = C * Real.exp (μ * v + -rate * v) := by rw [Real.exp_add, mul_left_comm]
      _ ≤ C * Real.exp (-(rate / 2) * v) := by
        apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC₀
        nlinarith [mul_le_mul_of_nonneg_right hμ hv₀.le]
  have hCap : 0 < min (1 / 100 : ℝ) (rate / 2) := lt_min (by norm_num) (by positivity)
  have hNear : ∀ᶠ μ in 𝓝[>] (0 : ℝ), μ < min (1 / 100) (rate / 2) :=
    (gt_mem_nhds hCap).filter_mono nhdsWithin_le_nhds
  have hLim : Tendsto (weightedResponseGain k) (𝓝[>] (0 : ℝ)) (𝓝 (weightedResponseGain k 0)) := by
    change Tendsto (fun μ ↦ ∫ v, F μ v ∂m) (𝓝[>] (0 : ℝ)) (𝓝 (∫ v, F 0 v ∂m))
    apply tendsto_integral_filter_of_dominated_convergence M
    · exact Eventually.of_forall fun μ ↦ (hMeas μ).aestronglyMeasurable
    · exact hNear.mono fun μ hμ ↦ hDom ((hμ.trans_le (min_le_right _ _)).le)
    · exact hMajor
    · refine Eventually.of_forall fun v ↦ ?_
      exact ((Real.continuous_exp.comp (continuous_id.mul continuous_const)).mul
        continuous_const).continuousAt.continuousWithinAt
  have hPos : ∀ᶠ μ in 𝓝[>] (0 : ℝ), 0 < μ := eventually_mem_nhdsWithin
  obtain ⟨μ, hμ, hsmall, hstrict⟩ :=
    (hPos.and (hNear.and (hLim.eventually (gt_mem_nhds hgain)))).exists
  refine ⟨μ, hμ, (hsmall.trans_le (min_le_left _ _)).le, hstrict, ?_⟩
  exact hMajor.mono' (hMeas μ).aestronglyMeasurable (hDom ((hsmall.trans_le (min_le_right _ _)).le))

end DropFormation.Similarity
