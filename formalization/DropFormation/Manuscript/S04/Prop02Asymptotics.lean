import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The modulation asymptotics in Proposition 4.2

These statements apply after the scalar stability estimate on the whole
half-line. The physical scalar-time remainder is the tail integral of the
minimum height with respect to the logarithmic clock.
-/

namespace DropFormation.Manuscript.S04.Prop02Asymptotics

open Asymptotics Filter MeasureTheory Set
open scoped Topology

/-- The terminal time in the rescaled physical clock of §3. -/
noncomputable def scalarTerminalTime (m : ℝ → ℝ) : ℝ := ∫ σ in Ioi (0 : ℝ), m σ

/-- The physical time remaining, as a function of logarithmic time. -/
noncomputable def scalarTimeRemaining (m : ℝ → ℝ) (σ : ℝ) : ℝ := ∫ t in Ioi σ, m t

theorem scalarTimeRemaining_eq_sub {m : ℝ → ℝ} (hm : IntegrableOn m (Ioi (0 : ℝ)))
    {σ : ℝ} (hσ : 0 ≤ σ) :
    scalarTimeRemaining m σ = scalarTerminalTime m - ∫ t in (0 : ℝ)..σ, m t := by
  rw [scalarTerminalTime, scalarTimeRemaining, ← intervalIntegral.integral_Ioi_sub_Ioi hm hσ]
  ring

private theorem rescaled_log_eq_integral {f e : ℝ → ℝ} {a σ : ℝ}
    (hσ : 0 ≤ σ) (hf : ∀ t ∈ Icc 0 σ, 0 < f t) (hc : ContinuousOn f (Icc 0 σ))
    (hlog : ∀ t ∈ Ioo 0 σ, HasDerivAt (fun t => Real.log (f t)) (-a - e t) t)
    (hInt : IntervalIntegrable e volume 0 σ) :
    Real.log (f σ) + a * σ = Real.log (f 0) - ∫ t in (0 : ℝ)..σ, e t := by
  have hLogCont : ContinuousOn (fun t => Real.log (f t)) (Icc (0 : ℝ) σ) :=
    hc.log fun t ht => (hf t ht).ne'
  have hCont : ContinuousOn (fun s => Real.log (f s) + a * s) (Icc (0 : ℝ) σ) :=
    hLogCont.add (continuous_const.mul continuous_id).continuousOn
  have hd (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) σ) :
      HasDerivAt (fun t => Real.log (f t) + a * t) (-e t) t := by
    have hRate : HasDerivAt (fun s : ℝ => a * s) a t := by
      simpa using (hasDerivAt_id t).const_mul a
    exact ((hlog t ht).add hRate).congr_deriv (by ring)
  have hFtc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hσ hCont hd hInt.neg
  rw [intervalIntegral.integral_neg, mul_zero, add_zero] at hFtc
  linarith only [hFtc]

private theorem modulation_identity {f e : ℝ → ℝ} {a σ : ℝ}
    (hσ : 0 ≤ σ) (hf : ∀ t ≥ 0, 0 < f t) (hc : ContinuousOn f (Ici (0 : ℝ)))
    (hlog : ∀ t > 0, HasDerivAt (fun t => Real.log (f t)) (-a - e t) t)
    (he : IntegrableOn e (Ioi (0 : ℝ))) :
    f σ * Real.exp (a * σ) = f 0 * Real.exp (-(∫ t in (0 : ℝ)..σ, e t)) := by
  have hInt : IntervalIntegrable e volume 0 σ :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hσ).mpr (he.mono_set Ioc_subset_Ioi_self)
  have hEq := rescaled_log_eq_integral hσ (fun t ht => hf t ht.1) (hc.mono Icc_subset_Ici_self)
    (fun t ht => hlog t ht.1) hInt
  rw [sub_eq_add_neg (Real.log (f 0))] at hEq
  simpa only [Real.exp_add, Real.exp_log (hf σ hσ), Real.exp_log (hf 0 le_rfl)] using
    congrArg Real.exp hEq

/-- Along a provisional time interval the exterior weight (m^3/l) evolves
by the exact exponential identity in the proof of Proposition 4.2. -/
theorem mass_cubed_div_length {m l p M₁ : ℝ → ℝ} {χ δ σ : ℝ}
    (hσ : 0 ≤ σ) (hδ : δ ≠ 0)
    (hm : ∀ t ∈ Icc 0 σ, 0 < m t) (hl : ∀ t ∈ Icc 0 σ, 0 < l t)
    (hmc : ContinuousOn m (Icc (0 : ℝ) σ)) (hlc : ContinuousOn l (Icc (0 : ℝ) σ))
    (hmlog : ∀ t ∈ Ioo 0 σ, HasDerivAt (fun u => Real.log (m u)) (-χ - p t) t)
    (hllog : ∀ t ∈ Ioo 0 σ, HasDerivAt (fun u => Real.log (l u)) (-(δ * χ) - p t - M₁ t) t)
    (hp : IntervalIntegrable p volume 0 σ) (hM₁ : IntervalIntegrable M₁ volume 0 σ) :
    m σ ^ 3 / l σ = (m 0 ^ 3 / l 0) * Real.exp
      (-(3 / δ - 1) * (δ * χ) * σ - 2 * (∫ t in (0 : ℝ)..σ, p t) + ∫ t in (0 : ℝ)..σ, M₁ t) := by
  have hmEq := rescaled_log_eq_integral hσ hm hmc hmlog hp
  have hlLog (t : ℝ) (ht : t ∈ Ioo 0 σ) :
      HasDerivAt (fun u => Real.log (l u)) (-(δ * χ) - (p t + M₁ t)) t := by
    rw [sub_add_eq_sub_sub]
    exact hllog t ht
  have hlEq := rescaled_log_eq_integral hσ hl hlc hlLog (hp.add hM₁)
  rw [intervalIntegral.integral_add hp hM₁] at hlEq
  let exponent := -(3 / δ - 1) * (δ * χ) * σ -
    2 * (∫ t in (0 : ℝ)..σ, p t) + ∫ t in (0 : ℝ)..σ, M₁ t
  have hRate : -(3 / δ - 1) * (δ * χ) = (δ - 3) * χ := by
    field_simp [hδ]
    ring
  have hLin : 3 * Real.log (m σ) - Real.log (l σ) =
      (3 * Real.log (m 0) - Real.log (l 0)) + exponent := by
    dsimp only [exponent]
    rw [hRate]
    linarith only [hmEq, hlEq]
  have ht : σ ∈ Icc 0 σ := ⟨hσ, le_rfl⟩
  have hz : 0 ∈ Icc (0 : ℝ) σ := ⟨le_rfl, hσ⟩
  have h := congrArg Real.exp hLin
  change m σ ^ 3 / l σ = (m 0 ^ 3 / l 0) * Real.exp exponent
  simpa only [Real.exp_add, Real.exp_sub, ← Nat.cast_ofNat (R := ℝ) (n := 3), Real.exp_nat_mul,
    Real.exp_log (hm σ ht), Real.exp_log (hl σ ht), Real.exp_log (hm 0 hz), Real.exp_log (hl 0 hz)] using h

theorem modulation_exponential_limit {f e : ℝ → ℝ} {a : ℝ}
    (hf : ∀ σ ≥ 0, 0 < f σ) (hc : ContinuousOn f (Ici (0 : ℝ)))
    (hlog : ∀ σ > 0, HasDerivAt (fun t => Real.log (f t)) (-a - e σ) σ)
    (he : IntegrableOn e (Ioi (0 : ℝ))) :
    ∃ F > 0, Tendsto (fun σ => f σ * Real.exp (a * σ)) atTop (𝓝 F) := by
  refine ⟨f 0 * Real.exp (-(∫ t in Ioi (0 : ℝ), e t)),
    mul_pos (hf 0 le_rfl) (Real.exp_pos _), ?_⟩
  have hT := ((Real.continuous_exp.continuousAt.tendsto).comp
    (intervalIntegral_tendsto_integral_Ioi 0 he tendsto_id).neg).const_mul (f 0)
  refine hT.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with σ hσ
  exact (modulation_identity hσ hf hc hlog he).symm

private theorem mul_exp_cancel (b t f : ℝ) :
    f * Real.exp (b * t) * Real.exp (-b * t) = f := by
  rw [mul_assoc, ← Real.exp_add, show b * t + -b * t = 0 by ring, Real.exp_zero, mul_one]

private theorem integral_exp_decay {b : ℝ} (hb : 0 < b) (σ : ℝ) :
    ∫ t in Ioi σ, Real.exp (-b * t) = Real.exp (-b * σ) / b := by
  rw [integral_exp_mul_Ioi (neg_neg_of_pos hb), div_neg, neg_div, neg_neg]

private theorem rescaled_tail_of_exponential_limit {m : ℝ → ℝ} {a M : ℝ} (ha : 0 < a)
    (hm : IntegrableOn m (Ioi (0 : ℝ)))
    (hlim : Tendsto (fun t => m t * Real.exp (a * t)) atTop (𝓝 M)) :
    Tendsto (fun σ => scalarTimeRemaining m σ * Real.exp (a * σ)) atTop (𝓝 (M / a)) := by
  rw [Metric.tendsto_atTop] at hlim ⊢
  intro ε hε
  obtain ⟨S, hS⟩ := hlim (a * (ε / 2)) (mul_pos ha (by linarith))
  refine ⟨max S 0, fun σ hσ => ?_⟩
  have hσ₀ : 0 ≤ σ := (le_max_right S 0).trans hσ
  have hσS : S ≤ σ := (le_max_left S 0).trans hσ
  have hExp := integrableOn_exp_mul_Ioi (neg_neg_of_pos ha) σ
  have hM : IntegrableOn m (Ioi σ) := hm.mono_set (Ioi_subset_Ioi hσ₀)
  let E := fun t : ℝ => Real.exp (-a * t)
  let V := fun t : ℝ => m t * Real.exp (a * t)
  have hNear (t : ℝ) (ht : t ∈ Ioi σ) : |V t - M| < a * (ε / 2) := by
    simpa only [Real.dist_eq, V] using hS t (hσS.trans (le_of_lt ht))
  have hLo := setIntegral_mono_on (hExp.const_mul (M - a * (ε / 2))) hM measurableSet_Ioi
    (fun t ht => (mul_le_mul_of_nonneg_right (show M - a * (ε / 2) ≤ V t by
      linarith only [(abs_lt.mp (hNear t ht)).1]) (Real.exp_nonneg _)).trans_eq (mul_exp_cancel a t (m t)))
  have hHi := setIntegral_mono_on hM (hExp.const_mul (M + a * (ε / 2))) measurableSet_Ioi
    (fun t ht => (mul_exp_cancel a t (m t)).symm.trans_le <|
      mul_le_mul_of_nonneg_right (show V t ≤ M + a * (ε / 2) by
        linarith only [(abs_lt.mp (hNear t ht)).2]) (Real.exp_nonneg _))
  have hScale (C : ℝ) : (∫ t in Ioi σ, C * E t) * Real.exp (a * σ) = C / a := by
    rw [integral_const_mul]
    change C * (∫ t in Ioi σ, Real.exp (-a * t)) * Real.exp (a * σ) = C / a
    rw [integral_exp_decay ha σ]
    calc
      _ = C / a * Real.exp (a * σ) * Real.exp (-a * σ) := by ring
      _ = _ := mul_exp_cancel a σ _
  have hLo' := mul_le_mul_of_nonneg_right hLo (Real.exp_nonneg (a * σ))
  have hHi' := mul_le_mul_of_nonneg_right hHi (Real.exp_nonneg (a * σ))
  rw [hScale] at hLo' hHi'
  rw [sub_div, mul_div_cancel_left₀ _ ha.ne'] at hLo'
  rw [add_div, mul_div_cancel_left₀ _ ha.ne'] at hHi'
  rw [Real.dist_eq, abs_lt]
  unfold scalarTimeRemaining
  constructor <;> linarith only [hLo', hHi', hε]

private theorem exp_bigO_of_positive_scaled_limit {f : ℝ → ℝ} {a F : ℝ}
    (hf : ∀ t ≥ 0, 0 < f t)
    (hlim : Tendsto (fun t => f t * Real.exp (a * t)) atTop (𝓝 F)) :
    f =O[atTop] fun t => Real.exp (-a * t) := by
  refine IsBigO.of_bound (F + 1) ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ), hlim.eventually_lt_const (show F < F + 1 by linarith)]
    with t ht hb
  rw [Real.norm_of_nonneg (hf t ht).le, Real.norm_of_nonneg (Real.exp_nonneg _),
    ← mul_exp_cancel a t (f t)]
  exact mul_le_mul_of_nonneg_right hb.le (Real.exp_nonneg _)

/-- The integrable modulation errors give the two scale limits and the
asymptotic relation between logarithmic and rescaled physical time. -/
theorem scale_limits_of_modulation_laws {m l p M₁ : ℝ → ℝ} {χ δ : ℝ}
    (hχ : 0 < χ) (hm : ∀ σ ≥ 0, 0 < m σ) (hl : ∀ σ ≥ 0, 0 < l σ)
    (hmc : ContinuousOn m (Ici (0 : ℝ))) (hlc : ContinuousOn l (Ici (0 : ℝ)))
    (hmlog : ∀ σ > 0, HasDerivAt (fun t => Real.log (m t)) (-χ - p σ) σ)
    (hllog : ∀ σ > 0, HasDerivAt (fun t => Real.log (l t)) (-(δ * χ) - p σ - M₁ σ) σ)
    (hp : IntegrableOn p (Ioi (0 : ℝ))) (hM₁ : IntegrableOn M₁ (Ioi (0 : ℝ))) :
    IntegrableOn m (Ioi (0 : ℝ)) ∧
    Tendsto (fun σ => m σ / scalarTimeRemaining m σ) atTop (𝓝 χ) ∧
    ∃ lengthScale > 0, Tendsto (fun σ => l σ / (scalarTimeRemaining m σ) ^ δ) atTop (𝓝 lengthScale) := by
  obtain ⟨M, hM, hmLim⟩ := modulation_exponential_limit hm hmc hmlog hp
  have hl' (σ : ℝ) (hσ : 0 < σ) :
      HasDerivAt (fun t => Real.log (l t)) (-(δ * χ) - (p σ + M₁ σ)) σ := by
    rw [sub_add_eq_sub_sub]
    exact hllog σ hσ
  obtain ⟨L, hL, hlLim⟩ := modulation_exponential_limit hl hlc hl' (hp.add hM₁)
  have hmInt : IntegrableOn m (Ioi (0 : ℝ)) :=
    integrable_of_isBigO_exp_neg hχ hmc (exp_bigO_of_positive_scaled_limit hm hmLim)
  have hTail := rescaled_tail_of_exponential_limit hχ hmInt hmLim
  have hTailLim := div_pos hM hχ
  refine ⟨hmInt, ?_, L / (M / χ) ^ δ, div_pos hL (Real.rpow_pos_of_pos hTailLim _), ?_⟩
  · have hDiv := hmLim.div hTail hTailLim.ne'
    rw [div_div_eq_mul_div, mul_div_cancel_left₀ _ hM.ne'] at hDiv
    exact hDiv.congr fun σ => mul_div_mul_right _ _ (Real.exp_pos (χ * σ)).ne'
  · have hDiv := hlLim.div (hTail.rpow_const (p := δ) (Or.inl hTailLim.ne'))
      (Real.rpow_pos_of_pos hTailLim _).ne'
    refine hDiv.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with σ hσ
    have hNN : 0 ≤ scalarTimeRemaining m σ := by
      apply integral_nonneg_of_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact (hm t (hσ.trans (le_of_lt ht))).le
    change l σ * Real.exp (δ * χ * σ) / (scalarTimeRemaining m σ * Real.exp (χ * σ)) ^ δ = _
    rw [Real.mul_rpow hNN (Real.exp_nonneg _), ← Real.exp_mul,
      show χ * σ * δ = δ * χ * σ by ring, mul_div_mul_right _ _ (Real.exp_pos _).ne']

/-- Integrating the neck-center modulation gives the limiting label and
the drift rate measured relative to the instantaneous neck length. -/
theorem centre_drift_of_modulation {s l M₀ : ℝ → ℝ} {a κ ε L : ℝ}
    (hs : ContinuousOn s (Ici (0 : ℝ))) (hl : ContinuousOn l (Ici (0 : ℝ)))
    (hlPos : ∀ t ≥ 0, 0 < l t) (hM₀ : ContinuousOn M₀ (Ici (0 : ℝ)))
    (ha : 0 < a) (hκ : 0 < κ) (hε : 0 ≤ ε)
    (hBound : ∀ t ≥ 0, |M₀ t| ≤ ε * Real.exp (-κ * t))
    (hDeriv : ∀ t > 0, HasDerivAt s (-(l t * M₀ t)) t)
    (hL : 0 < L) (hLim : Tendsto (fun t => l t * Real.exp (a * t)) atTop (𝓝 L)) :
    ∃ sStar : ℝ, Tendsto s atTop (𝓝 sStar) ∧
      (fun t => s t - sStar) =O[atTop] (fun t => l t * Real.exp (-κ * t)) := by
  let drift := fun t : ℝ => l t * M₀ t
  let C := 2 * L * ε
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hRate : 0 < a + κ := add_pos ha hκ
  have hDrift : ∀ᶠ t in atTop, ‖drift t‖ ≤ C * Real.exp (-(a + κ) * t) := by
    filter_upwards [hLim.eventually_lt_const (show L < 2 * L by linarith),
      eventually_ge_atTop (0 : ℝ)] with t hUpper ht
    have hlUpper : l t ≤ 2 * L * Real.exp (-a * t) :=
      (mul_exp_cancel a t (l t)).symm.le.trans
        (mul_le_mul_of_nonneg_right hUpper.le (Real.exp_nonneg _))
    calc
      ‖drift t‖ = l t * |M₀ t| := by
        rw [Real.norm_eq_abs, show drift t = l t * M₀ t from rfl, abs_mul, abs_of_pos (hlPos t ht)]
      _ ≤ (2 * L * Real.exp (-a * t)) * (ε * Real.exp (-κ * t)) :=
        mul_le_mul hlUpper (hBound t ht) (abs_nonneg _) (by positivity)
      _ = _ := by
        rw [show -(a + κ) * t = -a * t + -κ * t by ring, Real.exp_add]
        dsimp only [C]
        ring
  have hInt : IntegrableOn drift (Ioi (0 : ℝ)) :=
    integrable_of_isBigO_exp_neg hRate (hl.mul hM₀) <| IsBigO.of_bound C <| by
      simpa only [Real.norm_of_nonneg (Real.exp_nonneg _)] using hDrift
  let sStar := s 0 - ∫ t in Ioi (0 : ℝ), drift t
  have hFTC (t : ℝ) (ht : 0 ≤ t) : s t = s 0 - ∫ u in (0 : ℝ)..t, drift u := by
    have hi : IntervalIntegrable drift volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mpr (hInt.mono_set Ioc_subset_Ioi_self)
    have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht
      (hs.mono Icc_subset_Ici_self) (fun u hu => hDeriv u hu.1) hi.neg
    rw [intervalIntegral.integral_neg] at he
    linarith only [he]
  refine ⟨sStar, ?_, ?_⟩
  · refine ((intervalIntegral_tendsto_integral_Ioi 0 hInt tendsto_id).const_sub (s 0)).congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact (hFTC t ht).symm
  · obtain ⟨T, hT⟩ := eventually_atTop.mp hDrift
    apply IsBigO.of_bound ((C / (a + κ)) * (2 / L))
    filter_upwards [eventually_ge_atTop (max (0 : ℝ) T),
      hLim.eventually_const_lt (show L / 2 < L by linarith)] with t ht hLower
    have ht₀ : 0 ≤ t := (le_max_left 0 T).trans ht
    have hTail : s t - sStar = ∫ u in Ioi t, drift u := by
      have he := intervalIntegral.integral_Ioi_sub_Ioi hInt ht₀
      dsimp only [sStar]
      rw [hFTC t ht₀, ← he]
      ring
    have hlLower : (L / 2) * Real.exp (-a * t) ≤ l t :=
      (mul_le_mul_of_nonneg_right hLower.le (Real.exp_nonneg _)).trans_eq (mul_exp_cancel a t (l t))
    rw [hTail]
    calc
      _ ≤ ∫ u in Ioi t, C * Real.exp (-(a + κ) * u) := by
        apply norm_integral_le_of_norm_le ((integrableOn_exp_mul_Ioi (neg_neg_of_pos hRate) t).const_mul C)
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
        exact hT u ((le_max_right 0 T).trans (ht.trans (le_of_lt hu)))
      _ = (C / (a + κ) * (2 / L)) * ((L / 2) * Real.exp (-a * t) * Real.exp (-κ * t)) := by
        rw [integral_const_mul, integral_exp_decay hRate,
          show -(a + κ) * t = -a * t + -κ * t by ring, Real.exp_add]
        field_simp [hL.ne']
      _ ≤ _ := by
        rw [Real.norm_of_nonneg (mul_nonneg (hlPos t ht₀).le (Real.exp_nonneg _))]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hlLower (Real.exp_nonneg _))
          (by positivity)

private theorem integrable_error_of_decay {e : ℝ → ℝ} {a C : ℝ}
    (hc : ContinuousOn e (Ici (0 : ℝ))) (ha : 0 < a)
    (h : ∀ σ ≥ 0, |e σ| ≤ C * Real.exp (-a * σ)) : IntegrableOn e (Ioi (0 : ℝ)) := by
  apply integrable_of_isBigO_exp_neg ha hc
  apply IsBigO.of_bound C
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with σ hσ
  simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)] using h σ hσ

/-- Under the forced-continuation estimates on the half-line, the modulation
laws yield the physical time, scale, and centre limits of Proposition 4.2. -/
theorem asymptotics_of_decay {m l s p M₀ M₁ : ℝ → ℝ} {χ δ μ κ P ε : ℝ}
    (hχ : 0 < χ) (hδ : 0 < δ) (hμ : 0 < μ) (hκ : 0 < κ)
    (hε : 0 ≤ ε) (hm : ∀ σ ≥ 0, 0 < m σ) (hl : ∀ σ ≥ 0, 0 < l σ)
    (hmc : ContinuousOn m (Ici (0 : ℝ))) (hlc : ContinuousOn l (Ici (0 : ℝ)))
    (hsc : ContinuousOn s (Ici (0 : ℝ))) (hpc : ContinuousOn p (Ici (0 : ℝ)))
    (hM₀c : ContinuousOn M₀ (Ici (0 : ℝ))) (hM₁c : ContinuousOn M₁ (Ici (0 : ℝ)))
    (hmlog : ∀ σ > 0, HasDerivAt (fun t => Real.log (m t)) (-χ - p σ) σ)
    (hllog : ∀ σ > 0, HasDerivAt (fun t => Real.log (l t)) (-(δ * χ) - p σ - M₁ σ) σ)
    (hs : ∀ σ > 0, HasDerivAt s (-(l σ * M₀ σ)) σ)
    (hp : ∀ σ ≥ 0, |p σ| ≤ P * Real.exp (-μ * σ))
    (hM : ∀ σ ≥ 0, |M₀ σ| + |M₁ σ| ≤ ε * Real.exp (-κ * σ)) :
    IntegrableOn m (Ioi (0 : ℝ)) ∧
    Tendsto (fun σ => m σ / scalarTimeRemaining m σ) atTop (𝓝 χ) ∧
    (∃ lengthScale > 0, Tendsto (fun σ => l σ / (scalarTimeRemaining m σ) ^ δ) atTop (𝓝 lengthScale)) ∧
    ∃ sStar : ℝ, Tendsto s atTop (𝓝 sStar) ∧
      (fun t => s t - sStar) =O[atTop] (fun t => l t * Real.exp (-κ * t)) := by
  have hpInt := integrable_error_of_decay hpc hμ hp
  have hM₀Bound σ hσ : |M₀ σ| ≤ ε * Real.exp (-κ * σ) :=
    (le_add_of_nonneg_right (abs_nonneg (M₁ σ))).trans (hM σ hσ)
  have hM₁Int := integrable_error_of_decay hM₁c hκ fun σ hσ =>
    (le_add_of_nonneg_left (abs_nonneg (M₀ σ))).trans (hM σ hσ)
  obtain ⟨hmInt, hmLim, hlLim⟩ := scale_limits_of_modulation_laws hχ hm hl hmc hlc hmlog hllog hpInt hM₁Int
  have hl' (σ : ℝ) (hσ : 0 < σ) :
      HasDerivAt (fun t => Real.log (l t)) (-(δ * χ) - (p σ + M₁ σ)) σ := by
    rw [sub_add_eq_sub_sub]
    exact hllog σ hσ
  obtain ⟨L, hL, hLLim⟩ := modulation_exponential_limit hl hlc hl' (hpInt.add hM₁Int)
  exact ⟨hmInt, hmLim, hlLim,
    centre_drift_of_modulation hsc hlc hl hM₀c (mul_pos hδ hχ) hκ hε hM₀Bound hs hL hLLim⟩

end DropFormation.Manuscript.S04.Prop02Asymptotics
