import DropFormation.Manuscript.AppF.Prop01ModelBudgets
import DropFormation.Manuscript.S08.BootstrapForcingBudgets

/-!
# Forcing budgets on a provisional bootstrap interval

The logarithmic-time mass and length equations and the provisional
scalar bounds give the exact neck decay. The initial endpoint bound
then supplies the growing signed weight, and Proposition 6.1 gives the
three time-dependent forcing budgets with one fixed coefficient.
-/

open MeasureTheory Set

noncomputable section

namespace DropFormation.Manuscript.S08.BootstrapForcingPrefix

open Similarity
open S03.Prop01 (deltaZero two_lt_deltaZero deltaZero_bounds)
open S04.Prop02 (Chart)
open S06.Prop01 (Hypotheses exteriorBudget neckParameter signedRadius)
open S06.Prop01Tension (labelBracket)
open BootstrapNeckDecay BootstrapForcingBudgets

private theorem selected_delta_pos : 0 < deltaZero :=
  zero_lt_two.trans two_lt_deltaZero

private theorem selected_delta_lt_three : deltaZero < 3 := by
  linarith only [deltaZero_bounds.2]

private theorem selected_chi_pos : 0 < qOfDelta deltaZero - 1 := by
  apply sub_pos.mpr
  unfold qOfDelta
  apply (lt_div_iff₀ (show 0 < 2 * (deltaZero - 1) by linarith only [two_lt_deltaZero])).2
  linarith

/-- The data used by the scalar forcing argument on a closed time prefix.
The bounds here are the provisional ones, including the accumulated
modulation budget. -/
structure ProvisionalPrefix (C : Chart) (σ μ η : ℝ) : Prop where
  time_nonnegative : 0 ≤ σ
  mass_continuous : ContinuousOn C.m (Icc 0 σ)
  scale_continuous : ContinuousOn C.l (Icc 0 σ)
  tension_continuous : ContinuousOn C.tension (Icc 0 σ)
  modulation_continuous : ContinuousOn C.M₁ (Icc 0 σ)
  mass_law : ∀ u ∈ Ioo 0 σ,
    HasDerivAt C.m ((-(qOfDelta deltaZero - 1) - C.tension u) * C.m u) u
  scale_law : ∀ u ∈ Ioo 0 σ,
    HasDerivAt C.l ((-responseRate deltaZero - C.tension u - C.M₁ u) * C.l u) u
  tension_bound : ∀ u ∈ Icc 0 σ, |C.tension u| ≤ η * Real.exp (-μ * u)
  modulation_integral_bound : ∀ u ∈ Icc 0 σ,
    (∫ r in (0 : ℝ)..u, |C.M₁ r|) ≤ C.εM / (2 * gammaC)
  endpoint_bound : ∀ u ∈ Icc 0 σ, signedRadius C u ≤
    Real.exp (responseRate deltaZero * u + 3 * deltaZero / 20 + 1) * C.Lb

/-- The three forcing hypotheses needed by Proposition 4.2 at the
specified logarithmic time, with the coefficients of §8. -/
def ForcingBounds (C : Chart) (CF ε u : ℝ) : Prop :=
  let v := neckParameter C 0
  (|C.M₀ u| + |C.M₁ u| ≤ CF * v ^ (2 : ℕ) * Real.exp (-(2 * gammaC) * u)) ∧
  (∀ y ∈ C.domain u, |C.W u y| ≤ CF * v ^ (2 : ℕ) * Real.exp (-(2 * gammaC) * u) *
    |y| * min |y| 1 ^ (1 / 2 : ℝ) * labelBracket y ^ ((5 - 2 * deltaZero) / deltaZero)) ∧
  |C.forceMoment u| / C.l u ≤ CF * ε * v * Real.exp (-gammaC * u)

/-- The initial upper endpoint and the curvature scale give the initial
weighted tail bound, with a constant independent of the initial height. -/
theorem initial_weighted_endpoint_le {C : Chart} {ε B CLambda : ℝ}
    (hm : 0 < C.m 0) (hl : 0 < C.l 0) (hB : 0 < B) (hLb : 1 ≤ C.Lb)
    (hScale : (C.m 0) ^ deltaZero / C.l 0 ≤ CLambda * ε)
    (hEnd : C.Lb ≤ B * (C.m 0) ^ (-deltaZero)) :
    neckParameter C 0 * labelBracket C.Lb ^ ((3 - deltaZero) / deltaZero) ≤
      (CLambda * (2 * B) ^ ((3 - deltaZero) / deltaZero)) * ε := by
  let m := C.m 0
  let S := C.l 0 / m ^ deltaZero
  have hmδ : 0 < m ^ deltaZero := Real.rpow_pos_of_pos hm _
  have hS : 0 < S := div_pos hl hmδ
  have hInv : S⁻¹ ≤ CLambda * ε := by simpa only [S, inv_div] using hScale
  have hV : AppF.modelNeckVelocity deltaZero S m = neckParameter C 0 := by
    unfold AppF.modelNeckVelocity neckParameter
    rw [show S * m ^ deltaZero = C.l 0 from div_mul_cancel₀ _ hmδ.ne']
  have hLb₀ := zero_le_one.trans hLb
  have hLbSq : (1 : ℝ) ≤ C.Lb ^ (2 : ℕ) := by
    simpa only [one_pow] using (sq_le_sq₀ zero_le_one hLb₀).2 hLb
  have hBracket : labelBracket C.Lb ≤ 2 * C.Lb := by
    unfold labelBracket
    exact Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith only [hLbSq]⟩
  have hUpper : labelBracket C.Lb ≤ (2 * B) * m ^ (-deltaZero) := by
    calc
      _ ≤ 2 * C.Lb := hBracket
      _ ≤ 2 * (B * m ^ (-deltaZero)) := mul_le_mul_of_nonneg_left hEnd (by norm_num)
      _ = _ := by ring
  have hExp : 3 / deltaZero - 1 = (3 - deltaZero) / deltaZero := by
    rw [sub_div, div_self selected_delta_pos.ne']
  rw [← hV, ← hExp]
  exact AppF.modelNeckVelocity_endpointTail_le two_lt_deltaZero selected_delta_lt_three hm hS
    (show 0 < 2 * B by positivity) (Real.sqrt_nonneg _) hInv hUpper

/-- The provisional scalar estimates give the exact neck parameter decay
at every time in the prefix. -/
theorem neck_decay_of_provisional_prefix {C : Chart} {σ μ η : ℝ}
    (hP : ProvisionalPrefix C σ μ η) (hμ : 0 < μ) (hη : η ≤ 3 * μ / 20)
    (hSmall : C.εM ≤ (2 * gammaC) / 2)
    (hm : ∀ u ∈ Icc 0 σ, 0 < C.m u) (hl : ∀ u ∈ Icc 0 σ, 0 < C.l u)
    {u : ℝ} (hu : u ∈ Icc 0 σ) :
    neckParameter C u ≤ Real.exp (4 / 5) * neckParameter C 0 * Real.exp (-gammaC * u) := by
  have hSub : Icc 0 u ⊆ Icc 0 σ := Icc_subset_Icc_right hu.2
  have hp := hP.tension_continuous.mono hSub
  have hM := hP.modulation_continuous.mono hSub
  have hTension := integral_abs_tension_le_three_twentieths hu.1 hμ hη hp
    (fun r hr => hP.tension_bound r (hSub hr))
  have hκT : 0 < 2 * gammaC := mul_pos (by norm_num) gammaC_pos
  have hModulation : (∫ r in (0 : ℝ)..u, |C.M₁ r|) ≤ 1 / 2 :=
    (hP.modulation_integral_bound u hu).trans ((div_le_iff₀ hκT).2 (by linarith only [hSmall]))
  have hMassLog (r : ℝ) (hr : r ∈ Ioo 0 u) :
      HasDerivAt (fun t => Real.log (C.m t)) (-(qOfDelta deltaZero - 1) - C.tension r) r := by
    have hr' : r ∈ Ioo 0 σ := ⟨hr.1, hr.2.trans_le hu.2⟩
    have hm₀ := hm r ⟨hr.1.le, hr'.2.le⟩
    exact ((hP.mass_law r hr').log hm₀.ne').congr_deriv (mul_div_cancel_right₀ _ hm₀.ne')
  have hScaleLog (r : ℝ) (hr : r ∈ Ioo 0 u) :
      HasDerivAt (fun t => Real.log (C.l t))
        (-(deltaZero * (qOfDelta deltaZero - 1)) - C.tension r - C.M₁ r) r := by
    have hr' : r ∈ Ioo 0 σ := ⟨hr.1, hr.2.trans_le hu.2⟩
    have hl₀ := hl r ⟨hr.1.le, hr'.2.le⟩
    exact ((hP.scale_law r hr').log hl₀.ne').congr_deriv (mul_div_cancel_right₀ _ hl₀.ne')
  exact neck_parameter_decay hu.1 selected_delta_pos (fun r hr => hm r (hSub hr))
    (fun r hr => hl r (hSub hr)) (hP.mass_continuous.mono hSub) (hP.scale_continuous.mono hSub)
    hMassLog hScaleLog (hp.intervalIntegrable_of_Icc hu.1) (hM.intervalIntegrable_of_Icc hu.1)
    hTension hModulation

/-- The natural signed radius grows at the endpoint-weight rate under the
provisional endpoint estimate, including its fixed additive margin. -/
theorem endpoint_weight_of_provisional_prefix {C : Chart} {σ μ η ε Cinitial : ℝ}
    (hP : ProvisionalPrefix C σ μ η) (hLb : 0 ≤ C.Lb) (hv : 0 ≤ neckParameter C 0)
    (hInitial : neckParameter C 0 * labelBracket C.Lb ^ ((3 - deltaZero) / deltaZero) ≤ Cinitial * ε)
    {u : ℝ} (hu : u ∈ Icc 0 σ) :
    neckParameter C 0 * labelBracket (signedRadius C u) ^ ((3 - deltaZero) / deltaZero) ≤
      (Cinitial * Real.exp ((3 * deltaZero / 20 + 1) * ((3 - deltaZero) / deltaZero))) *
        ε * Real.exp (gammaC * u) := by
  have hNonneg : 0 ≤ signedRadius C u := (abs_nonneg (C.left u)).trans (le_max_left _ _)
  have hMargin : 0 ≤ 3 * deltaZero / 20 + 1 := by linarith only [selected_delta_pos]
  have hBound : signedRadius C u ≤ Real.exp
      (deltaZero * (qOfDelta deltaZero - 1) * u + (3 * deltaZero / 20 + 1)) * C.Lb := by
    simpa only [responseRate, add_assoc] using hP.endpoint_bound u hu
  exact weighted_endpoint_growth_with_margin selected_delta_pos selected_delta_lt_three
    selected_chi_pos.le hu.1 hMargin hNonneg hLb hv hBound hInitial

private theorem centre_mem_period {C : Chart} {u B : ℝ}
    (H : Hypotheses C u B (1 / 2) (1 / 4) 4) : C.centre u ∈ C.periodSet := by
  apply H.neck_in_period
  rw [← H.chart_range]
  exact ⟨0, H.core_in_domain (by norm_num), by simp only [Chart.coordinate,
    H.centre_value, mul_zero, add_zero]⟩

/-- One fixed coefficient supplies the three forcing budgets throughout
the provisional prefix and the exact improved integrated modulation budget. -/
theorem exists_decaying_budgets_on_prefix {B Bbulk Cinitial c₀ L₁ Hout : ℝ}
    (hB : 0 ≤ B) (hBbulk : 0 ≤ Bbulk) (hCinitial : 0 ≤ Cinitial)
    (hc₀ : 0 < c₀) (hL₁ : 0 < L₁) (hHout : 0 < Hout) :
    ∃ CF : ℝ, 0 < CF ∧ ∀ (C : Chart) {σ μ η ε : ℝ},
      ProvisionalPrefix C σ μ η → 0 < μ → η ≤ 3 * μ / 20 → 0 < ε →
      C.εM ≤ (2 * gammaC) / 2 → C.c₀ = c₀ → 0 ≤ C.Lb →
      (∀ u ∈ Icc 0 σ, Hypotheses C u B (1 / 2) (1 / 4) 4) →
      neckParameter C 0 * labelBracket C.Lb ^ ((3 - deltaZero) / deltaZero) ≤ Cinitial * ε →
      L₁ / ε = (∫ s in C.periodStart..C.periodStart + C.period, (C.H 0 s ^ (2 : ℕ))⁻¹) →
      (∀ u ∈ Icc 0 σ, ∀ s ∈ C.periodSet, C.H u s ≤ Hout) →
      (∀ u ∈ Icc 0 σ, ∀ s ∈ C.periodSet, |C.E u s / C.H u s| ≤ Bbulk * ε ^ (2 : ℕ)) →
      (∀ u ∈ Icc 0 σ, ForcingBounds C CF ε u) ∧
      (∫ u in (0 : ℝ)..σ, |C.M₁ u|) ≤
        (1 - Real.exp (-(2 * gammaC) * σ)) * ((CF * neckParameter C 0 ^ (2 : ℕ)) / (2 * gammaC)) := by
  let Ctail := Cinitial * Real.exp ((3 * deltaZero / 20 + 1) * ((3 - deltaZero) / deltaZero))
  let CExterior := 2 * (c₀ ^ (4 : ℕ))⁻¹ * Bbulk * L₁ * Hout ^ (3 : ℕ)
  obtain ⟨CF, hCF, hBound⟩ := exists_decaying_forcing_coefficient (Ctail := Ctail)
    (Cexterior := CExterior) hB (mul_nonneg hCinitial (Real.exp_nonneg _)) (by positivity)
  refine ⟨CF, hCF, ?_⟩
  intro C σ μ η ε hPrefix hμ hη hε hSmall hC0 hLb H hInitial hLength hCap hError
  have H₀ := H 0 ⟨le_rfl, hPrefix.time_nonnegative⟩
  have hv : 0 ≤ neckParameter C 0 := (div_pos (pow_pos H₀.mass_pos 3) H₀.scale_pos).le
  have hPeriod := period_le_of_inverse_square_integral H₀.period_pos.le H₀.height_continuous
    H₀.height_pos (hCap 0 ⟨le_rfl, hPrefix.time_nonnegative⟩) hLength
  have hForcing (u : ℝ) (hu : u ∈ Icc 0 σ) : ForcingBounds C CF ε u := by
    have hDecay := neck_decay_of_provisional_prefix hPrefix hμ hη hSmall
      (fun r hr => (H r hr).mass_pos) (fun r hr => (H r hr).scale_pos) hu
    have hTail := endpoint_weight_of_provisional_prefix hPrefix hLb hv hInitial hu
    have hExt : exteriorBudget C u ≤ CExterior * ε := by
      simpa only [CExterior, hC0] using exterior_forcing_budget_le (H u hu).period_pos
        (H u hu).exterior_height_pos hBbulk hε hPeriod (centre_mem_period (H u hu))
        (H u hu).height_pos (hCap u hu) (hError u hu)
    exact hBound C u ε hε.le (H u hu) hv hDecay hTail hExt
  refine ⟨hForcing, ?_⟩
  exact integral_abs_modulation_one_le hPrefix.time_nonnegative
    (mul_pos (by norm_num) gammaC_pos) hPrefix.modulation_continuous (fun u hu => (hForcing u hu).1)

end DropFormation.Manuscript.S08.BootstrapForcingPrefix

end
