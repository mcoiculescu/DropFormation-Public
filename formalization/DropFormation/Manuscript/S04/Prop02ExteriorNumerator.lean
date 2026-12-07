import DropFormation.Manuscript.S04.Lemma01Decay
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# The off-neck contribution in Proposition 4.2

The chart slope and the initial small-data condition place the initial minimum
below the off-neck lower bound. The minimum stays below that bound while the
scalar modulation estimate holds. The exterior numerator is then bounded by
the third inverse power of the height ratio on one period.
-/

open Filter MeasureTheory Set

noncomputable section

namespace DropFormation.Manuscript.S04.Prop02ExteriorNumerator

open Similarity

theorem initial_mass_lt_exteriorHeight {S l m c a L : ℝ}
    (hl : 0 < l) (hm : 0 < m) (hc : 0 < c) (ha : 0 < a) (hL : 1 ≤ L)
    (hSpan : 2 * a * L ≤ S / l) (hSmall : S * m ^ 3 / (l * c ^ 3) < 2 * a) : m < c := by
  by_contra! hmc
  have hA : 0 ≤ 2 * a := by positivity
  have hL' : 2 * a ≤ S / l := by
    exact (le_mul_of_one_le_right hA hL).trans hSpan
  have hM : 1 ≤ m / c := (le_div_iff₀ hc).mpr (by simpa only [one_mul] using hmc)
  have hCube : 1 ≤ (m / c) ^ (3 : ℕ) := one_le_pow₀ hM
  have hBound : 2 * a ≤ S * m ^ 3 / (l * c ^ 3) := by
    calc
      2 * a ≤ 2 * a * (m / c) ^ (3 : ℕ) := le_mul_of_one_le_right hA hCube
      _ ≤ (S / l) * (m / c) ^ (3 : ℕ) := mul_le_mul_of_nonneg_right hL' (by positivity)
      _ = _ := by field_simp [hl.ne', hc.ne']
  exact (not_lt_of_ge hBound) hSmall

/-- The slope lower bound integrated over the initial signed core gives its
minimum physical span. -/
theorem initial_chart_span_le {L a : ℝ} {S : ℝ → ℝ} (hL : 0 ≤ L)
    (hCont : ContinuousOn S (Icc (-L) L))
    (hDiff : ∀ y ∈ Ioo (-L) L, HasDerivAt S (deriv S y) y)
    (hSlope : ∀ y ∈ Ioo (-L) L, a ≤ deriv S y) :
    2 * a * L ≤ S L - S (-L) := by
  let F (y : ℝ) := S y - a * y
  have hF : ContinuousOn F (Icc (-L) L) :=
    hCont.sub (continuous_const.mul continuous_id).continuousOn
  have hD (y : ℝ) (hy : y ∈ Ioo (-L) L) : HasDerivAt F (deriv S y - a) y := by
    have hLinear : HasDerivAt (fun t : ℝ => a * t) a y := by
      simpa only [id_eq, mul_one] using (hasDerivAt_id y).const_mul a
    exact (hDiff y hy).sub hLinear
  have hMono : MonotoneOn F (Icc (-L) L) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) hF
    · rw [interior_Icc]
      exact fun y hy => (hD y hy).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro y hy
      rw [(hD y hy).deriv]
      exact sub_nonneg.mpr (hSlope y hy)
  have hEnds : -L ≤ L := by linarith
  have h := hMono (left_mem_Icc.mpr hEnds) (right_mem_Icc.mpr hEnds) hEnds
  dsimp [F] at h
  linarith only [h]

private theorem qOfDelta_sub_one_gt_quarter {δ : ℝ} (hδ : 2 < δ) (hδ' : δ < 3) :
    1 / 4 < qOfDelta δ - 1 := by
  have hDen : 0 < 2 * (δ - 1) := by linarith
  rw [show qOfDelta δ - 1 = 1 / (2 * (δ - 1)) by
    unfold qOfDelta
    field_simp [show δ - 1 ≠ 0 by linarith]
    ring]
  exact (lt_div_iff₀ hDen).mpr (by linarith)

/-- The minimum does not increase on an interval of provisional scalar control. -/
theorem mass_le_initial_of_provisional_tension {δ μ η σ : ℝ} (hδ : 2 < δ) (hδ' : δ < 3)
    (hμ : 0 < μ) (hμC : μ ≤ 1 / 100) (hη : η ≤ 3 * μ / 20) (hσ : 0 ≤ σ)
    {m p : ℝ → ℝ} (hm : ∀ t ∈ Icc 0 σ, 0 < m t) (hc : ContinuousOn m (Icc 0 σ))
    (hlog : ∀ t ∈ Ioo 0 σ, HasDerivAt (fun r => Real.log (m r)) (-(qOfDelta δ - 1) - p t) t)
    (hp : ∀ t ∈ Icc 0 σ, |p t| ≤ η * Real.exp (-μ * t)) : m σ ≤ m 0 := by
  have hχ := qOfDelta_sub_one_gt_quarter hδ hδ'
  have hη₀ : 0 ≤ η := by
    have ht := hp 0 (left_mem_Icc.mpr hσ)
    simp only [mul_zero, Real.exp_zero, mul_one] at ht
    exact (abs_nonneg _).trans ht
  have hA : AntitoneOn (fun t => Real.log (m t)) (Icc (0 : ℝ) σ) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) (hc.log fun t ht => (hm t ht).ne')
    · rw [interior_Icc]
      exact fun t ht => (hlog t ht).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro t ht
      rw [(hlog t ht).deriv]
      have hExp := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr hμ.le) (le_of_lt ht.1))
      have hP := (hp t (Ioo_subset_Icc_self ht)).trans (mul_le_of_le_one_right hη₀ hExp)
      linarith only [hχ, hμC, hη, hP, neg_abs_le (p t)]
  have h := hA (left_mem_Icc.mpr hσ) (right_mem_Icc.mpr hσ) hσ
  exact (Real.log_le_log_iff (hm σ (right_mem_Icc.mpr hσ)) (hm 0 (left_mem_Icc.mpr hσ))).mp h

private theorem qOfDelta_le_two {δ : ℝ} (hδ : 2 < δ) : qOfDelta δ ≤ 2 := by
  unfold qOfDelta
  exact (div_le_iff₀ (by linarith : 0 < 2 * (δ - 1))).mpr (by linarith)

private theorem qOfDelta_nonneg {δ : ℝ} (hδ : 2 < δ) : 0 ≤ qOfDelta δ := by
  unfold qOfDelta
  exact div_nonneg (by linarith) (by linarith)

/-- The actual exterior integrand is bounded by the third inverse height moment. -/
theorem abs_exterior_numerator_integrand_le {δ H m c : ℝ} (hδ : 2 < δ)
    (hm : 0 < m) (hmc : m ≤ c) (hH : c ≤ H) :
    |((H / m) ^ (3 : ℕ))⁻¹ - qOfDelta δ * ((H / m) ^ (4 : ℕ))⁻¹| ≤ m ^ 3 / c ^ 3 := by
  let x := H / m
  have hc : 0 < c := hm.trans_le hmc
  have hx : 1 ≤ x := (le_div_iff₀ hm).mpr (by linarith)
  have hx₀ : 0 < x := zero_lt_one.trans_le hx
  have hPower : (x ^ (4 : ℕ))⁻¹ = (x ^ (3 : ℕ))⁻¹ * x⁻¹ := by rw [pow_succ, mul_inv_rev, mul_comm]
  have hq : 0 ≤ qOfDelta δ / x := div_nonneg (qOfDelta_nonneg hδ) hx₀.le
  have hq' : qOfDelta δ / x ≤ 2 := (div_le_self (qOfDelta_nonneg hδ) hx).trans (qOfDelta_le_two hδ)
  have hAbs : |1 - qOfDelta δ / x| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  change |(x ^ (3 : ℕ))⁻¹ - qOfDelta δ * (x ^ (4 : ℕ))⁻¹| ≤ _
  rw [hPower, show (x ^ (3 : ℕ))⁻¹ - qOfDelta δ * ((x ^ (3 : ℕ))⁻¹ * x⁻¹) =
    (x ^ (3 : ℕ))⁻¹ * (1 - qOfDelta δ / x) by rw [div_eq_mul_inv]; ring,
    abs_mul, abs_of_nonneg (by positivity : 0 ≤ (x ^ (3 : ℕ))⁻¹)]
  calc
    _ ≤ (x ^ (3 : ℕ))⁻¹ * 1 := mul_le_mul_of_nonneg_left hAbs (by positivity)
    _ = m ^ 3 / H ^ 3 := by dsimp [x]; rw [div_pow, inv_div, mul_one]
    _ ≤ _ := by
      apply div_le_div_of_nonneg_left (by positivity : 0 ≤ m ^ 3) (by positivity : 0 < c ^ 3)
      exact pow_le_pow_left₀ hc.le hH _

/-- The integrated and normalized off-neck numerator bound over any measurable
portion of one period. -/
theorem scaled_exterior_numerator_le {δ a S m c l : ℝ} (hδ : 2 < δ) (hS : 0 ≤ S)
    (hm : 0 < m) (hmc : m ≤ c) (hl : 0 < l) {E : Set ℝ}
    (hE : MeasurableSet E) (hEsub : E ⊆ Icc a (a + S)) {H : ℝ → ℝ}
    (hHMeas : AEMeasurable H (volume.restrict E)) (hH : ∀ s ∈ E, c ≤ H s) :
    IntegrableOn (fun s => ((H s / m) ^ (3 : ℕ))⁻¹ - qOfDelta δ * ((H s / m) ^ (4 : ℕ))⁻¹) E ∧
    |∫ s in E, ((H s / m) ^ (3 : ℕ))⁻¹ - qOfDelta δ * ((H s / m) ^ (4 : ℕ))⁻¹| / l ≤
      S * m ^ 3 / (l * c ^ 3) := by
  have hc : 0 < c := hm.trans_le hmc
  have hFinite : volume (Icc a (a + S)) ≠ ⊤ := by simp [Real.volume_Icc]
  let _ : IsFiniteMeasure (volume.restrict E) :=
    isFiniteMeasure_restrict.mpr ((measure_mono hEsub).trans_lt hFinite.lt_top).ne
  have hReal : volume.real E ≤ S := by
    apply (measureReal_mono hEsub hFinite).trans_eq
    rw [measureReal_def, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]
    ring
  let f (s : ℝ) := ((H s / m) ^ (3 : ℕ))⁻¹ - qOfDelta δ * ((H s / m) ^ (4 : ℕ))⁻¹
  have hBound : ∀ᵐ s ∂volume.restrict E, ‖f s‖ ≤ m ^ 3 / c ^ 3 := by
    filter_upwards [ae_restrict_mem hE] with s hs
    rw [Real.norm_eq_abs]
    exact abs_exterior_numerator_integrand_le hδ hm hmc (hH s hs)
  have hfMeas : AEMeasurable f (volume.restrict E) := by
    unfold f
    fun_prop
  have hfInt : IntegrableOn f E :=
    (integrable_const (m ^ 3 / c ^ 3)).mono' hfMeas.aestronglyMeasurable hBound
  refine ⟨hfInt, ?_⟩
  have hInt := norm_integral_le_of_norm_le_const hBound
  rw [Real.norm_eq_abs, measureReal_restrict_apply_univ] at hInt
  change |∫ s in E, f s| / l ≤ _
  calc
    _ ≤ (m ^ 3 / c ^ 3 * volume.real E) / l := div_le_div_of_nonneg_right hInt hl.le
    _ ≤ (m ^ 3 / c ^ 3 * S) / l := by gcongr
    _ = _ := by field_simp [hc.ne', hl.ne']

/-- The error budget in the modulation equation transfers the initial exterior
coefficient to the exponential rate used in the period comparison. -/
theorem exterior_weight_decay {S m m₀ l l₀ c νγ μ σ P M : ℝ}
    (hS : 0 ≤ S) (hm₀ : 0 ≤ m₀) (hl : 0 < l) (hl₀ : 0 < l₀) (hc : 0 < c)
    (hσ : 0 ≤ σ) (hRate : μ ≤ νγ) (hP : |P| ≤ 3 / 20) (hM : |M| ≤ 1 / 2)
    (hLaw : m ^ 3 / l = (m₀ ^ 3 / l₀) * Real.exp (-νγ * σ - 2 * P + M)) :
    S * m ^ 3 / (l * c ^ 3) ≤
      (S * m₀ ^ 3 / (l₀ * c ^ 3)) * Real.exp (4 / 5) * Real.exp (-μ * σ) := by
  have hPLow : -(3 / 20 : ℝ) ≤ P := (neg_le_neg hP).trans (neg_abs_le P)
  have hMUp : M ≤ 1 / 2 := (le_abs_self M).trans hM
  have hExp : -νγ * σ - 2 * P + M ≤ 4 / 5 + -μ * σ := by
    linarith only [hPLow, hMUp, mul_le_mul_of_nonneg_right hRate hσ]
  have hFactor (v d : ℝ) (hd : 0 < d) :
      S * v ^ 3 / (d * c ^ 3) = (S / c ^ 3) * (v ^ 3 / d) := by
    field_simp [hd.ne', hc.ne']
  rw [hFactor m l hl, hLaw, ← mul_assoc, ← hFactor m₀ l₀ hl₀, mul_assoc, ← Real.exp_add]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hExp) (by positivity)

/-- The period constraint expressed in the instantaneous minimum-height units. -/
theorem normalized_tension_ratio {μ : Measure ℝ} {H E : ℝ → ℝ} {T m E₀ q : ℝ}
    (hm : 0 < m) (hH : ∀ᵐ s ∂μ, 0 < H s)
    (h₃ : Integrable (fun s => (H s ^ (3 : ℕ))⁻¹) μ)
    (h₄ : Integrable (fun s => (H s ^ (4 : ℕ))⁻¹) μ)
    (hE : Integrable (fun s => E s * (H s ^ (4 : ℕ))⁻¹) μ)
    (hJ : (∫ s, (H s ^ (4 : ℕ))⁻¹ ∂μ) ≠ 0)
    (hT : T = (∫ s, (H s + E s) * (H s ^ (4 : ℕ))⁻¹ ∂μ) /
      (∫ s, (H s ^ (4 : ℕ))⁻¹ ∂μ)) :
    (T - E₀) / m - q =
      ((∫ s, ((H s / m) ^ (3 : ℕ))⁻¹ - q * ((H s / m) ^ (4 : ℕ))⁻¹ ∂μ) +
        m ^ 3 * (∫ s, (E s - E₀) * (H s ^ (4 : ℕ))⁻¹ ∂μ)) /
        (∫ s, ((H s / m) ^ (4 : ℕ))⁻¹ ∂μ) := by
  let F (k : ℕ) (s : ℝ) := (H s ^ k)⁻¹
  let G (k : ℕ) (s : ℝ) := ((H s / m) ^ k)⁻¹
  let J (k : ℕ) := ∫ s, F k s ∂μ
  let K := ∫ s, E s * F 4 s ∂μ
  have hPow (k : ℕ) (s : ℝ) : G k s = m ^ k * F k s := by
    unfold G F
    rw [div_pow, inv_div, div_eq_mul_inv]
  have hG₃ : Integrable (G 3) μ := (h₃.const_mul _).congr (Eventually.of_forall fun s => (hPow 3 s).symm)
  have hG₄ : Integrable (G 4) μ := (h₄.const_mul _).congr (Eventually.of_forall fun s => (hPow 4 s).symm)
  have hJg (k : ℕ) : (∫ s, G k s ∂μ) = m ^ k * J k := by
    simp only [hPow, integral_const_mul, J]
  have hForcing : (∫ s, (E s - E₀) * F 4 s ∂μ) = K - E₀ * J 4 := by
    have hSplit : (∫ s, (E s - E₀) * F 4 s ∂μ) =
        ∫ s, E s * F 4 s - E₀ * F 4 s ∂μ :=
      integral_congr_ae (Eventually.of_forall fun s => sub_mul (E s) E₀ (F 4 s))
    rw [hSplit, integral_sub hE (h₄.const_mul E₀), integral_const_mul]
  have hRest : (∫ s, (H s + E s) * F 4 s ∂μ) = J 3 + K := by
    have hSplit : (∫ s, (H s + E s) * F 4 s ∂μ) = ∫ s, F 3 s + E s * F 4 s ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [hH] with s hs
      simp only [add_mul]
      have hp : H s * F 4 s = F 3 s := by
        change H s * (H s ^ (3 + 1 : ℕ))⁻¹ = (H s ^ (3 : ℕ))⁻¹
        rw [pow_succ, mul_inv_rev, ← mul_assoc, mul_inv_cancel₀ hs.ne', one_mul]
      rw [hp]
    rw [hSplit, integral_add h₃ hE]
  have hT' : T = (J 3 + K) / J 4 := by
    change T = (∫ s, (H s + E s) * F 4 s ∂μ) / J 4 at hT
    simpa only [hRest] using hT
  have hJ₄ : J 4 ≠ 0 := hJ
  change (T - E₀) / m - q =
    ((∫ s, G 3 s - q * G 4 s ∂μ) + m ^ 3 * (∫ s, (E s - E₀) * F 4 s ∂μ)) /
      (∫ s, G 4 s ∂μ)
  rw [hT', integral_sub hG₃ (hG₄.const_mul q), integral_const_mul, hJg 3, hJg 4, hForcing]
  field_simp [hm.ne', hJ₄]
  ring

end DropFormation.Manuscript.S04.Prop02ExteriorNumerator
