import DropFormation.Manuscript.AppD.Lemma01FrequencyScale
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Normalizing the integrated frequency in Lemma D.1

The time measure can be the restriction of Lebesgue measure to any of the
intervals in the propagator argument. Only integrability of the weight and
an almost-everywhere bound on the positive radius enter these lemmas.
-/

namespace DropFormation.Manuscript.AppD.Lemma01IntegratedScale

open Filter MeasureTheory Set
open scoped Topology
open Lemma01FrequencyScale (phi phi_mul_bounds)

noncomputable section

variable {T : Type*} [MeasurableSpace T] {μ : Measure T} {a r : T → ℝ} {R : ℝ}

/-- The comparison frequency integrated over the prescribed time measure. -/
def integratedScale (μ : Measure T) (a r : T → ℝ) (k : ℝ) : ℝ :=
  ∫ t, a t * phi (r t * k) ∂μ

theorem integratedScale_restrict_Ioc_eq_intervalIntegral (a r : ℝ → ℝ) {s t : ℝ}
    (hst : s ≤ t) (k : ℝ) :
    integratedScale (volume.restrict (Ioc s t)) a r k =
      ∫ u in s..t, a u * phi (r u * k) := by
  simp only [integratedScale, intervalIntegral.integral_of_le hst]

@[simp] theorem integratedScale_zero : integratedScale μ a r 0 = 0 := by
  simp [integratedScale, phi]

private theorem continuous_phi : Continuous phi := by
  unfold phi
  exact (continuous_id.pow 2).min continuous_id

private theorem norm_phi_le (x : ℝ) : ‖phi x‖ ≤ ‖x‖ := by
  unfold phi
  by_cases hx : 0 ≤ x
  · rw [Real.norm_of_nonneg (le_min (sq_nonneg x) hx), Real.norm_of_nonneg hx]
    exact min_le_right _ _
  · rw [min_eq_right ((lt_of_not_ge hx).le.trans (sq_nonneg x))]

private theorem strictMonoOn_phi : StrictMonoOn phi (Ici (0 : ℝ)) := by
  intro x hx y hy hxy
  have hs : x ^ 2 < y ^ 2 := (sq_lt_sq₀ hx hy).mpr hxy
  unfold phi
  exact lt_min ((min_le_left _ _).trans_lt hs) ((min_le_right _ _).trans_lt hxy)

private theorem aestronglyMeasurable_integrand (ha : Integrable a μ)
    (hrm : AEMeasurable r μ) (k : ℝ) :
    AEStronglyMeasurable (fun t ↦ a t * phi (r t * k)) μ :=
  (ha.aemeasurable.mul
    (continuous_phi.measurable.comp_aemeasurable (hrm.mul_const k))).aestronglyMeasurable

private theorem norm_integrand_le {a₀ r₀ k : ℝ} (hr₀ : 0 ≤ r₀) (hR : r₀ ≤ R) :
    ‖a₀ * phi (r₀ * k)‖ ≤ (R * ‖k‖) * ‖a₀‖ := by
  calc
    ‖a₀ * phi (r₀ * k)‖ = ‖a₀‖ * ‖phi (r₀ * k)‖ := norm_mul _ _
    _ ≤ ‖a₀‖ * ‖r₀ * k‖ := mul_le_mul_of_nonneg_left (norm_phi_le _) (norm_nonneg _)
    _ = ‖a₀‖ * (r₀ * ‖k‖) := by rw [norm_mul, Real.norm_of_nonneg hr₀]
    _ ≤ ‖a₀‖ * (R * ‖k‖) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hR (norm_nonneg _)) (norm_nonneg _)
    _ = _ := mul_comm _ _

theorem integrable_integratedScale_integrand (ha : Integrable a μ)
    (hrm : AEMeasurable r μ) (hr₀ : 0 ≤ᵐ[μ] r) (hR : ∀ᵐ t ∂μ, r t ≤ R) (k : ℝ) :
    Integrable (fun t ↦ a t * phi (r t * k)) μ := by
  refine (ha.norm.const_mul (R * ‖k‖)).mono'
    (aestronglyMeasurable_integrand ha hrm k) ?_
  filter_upwards [hr₀, hR] with t ht₀ htR
  exact norm_integrand_le ht₀ htR

theorem continuous_integratedScale (ha : Integrable a μ) (hrm : AEMeasurable r μ)
    (hr₀ : 0 ≤ᵐ[μ] r) (hR : ∀ᵐ t ∂μ, r t ≤ R) (hR₀ : 0 ≤ R) :
    Continuous (integratedScale μ a r) := by
  apply continuous_iff_continuousAt.mpr
  intro k₀
  let B := ‖k₀‖ + 1
  unfold integratedScale
  refine continuousAt_of_dominated (bound := fun t ↦ (R * B) * ‖a t‖) ?_ ?_
    (ha.norm.const_mul (R * B)) ?_
  · exact Eventually.of_forall (aestronglyMeasurable_integrand ha hrm)
  · have hnear : ∀ᶠ k in 𝓝 k₀, ‖k‖ < B :=
      continuous_norm.continuousAt.eventually_lt continuousAt_const (lt_add_one _)
    filter_upwards [hnear] with k hk
    filter_upwards [hr₀, hR] with t ht₀ htR
    exact (norm_integrand_le (a₀ := a t) (k := k) ht₀ htR).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk.le hR₀) (norm_nonneg _))
  · exact Eventually.of_forall fun t ↦
      (continuous_const.mul (continuous_phi.comp (continuous_const.mul continuous_id))).continuousAt

/-- A nonnegative weight of zero total mass gives the zero comparison frequency. -/
theorem integratedScale_eq_zero_of_mass_zero (ha : Integrable a μ) (ha₀ : 0 ≤ᵐ[μ] a)
    (hmass : (∫ t, a t ∂μ) = 0) (k : ℝ) : integratedScale μ a r k = 0 := by
  have heq := (integral_eq_zero_iff_of_nonneg_ae ha₀ ha).mp hmass
  unfold integratedScale
  calc
    _ = ∫ _ : T, (0 : ℝ) ∂μ := by
      apply integral_congr_ae
      filter_upwards [heq] with t ht
      change a t = 0 at ht
      simp [ht]
    _ = _ := integral_zero _ _

/-- Positive mass and a positive radius give strict increase at nonnegative frequencies. -/
theorem strictMonoOn_integratedScale (ha : Integrable a μ) (ha₀ : 0 ≤ᵐ[μ] a)
    (hmass : 0 < ∫ t, a t ∂μ) (hrm : AEMeasurable r μ)
    (hr : ∀ᵐ t ∂μ, 0 < r t) (hR : ∀ᵐ t ∂μ, r t ≤ R) :
    StrictMonoOn (integratedScale μ a r) (Ici 0) := by
  intro k hk l hl hkl
  have hr₀ : 0 ≤ᵐ[μ] r := hr.mono fun _ ht ↦ ht.le
  have hkI := integrable_integratedScale_integrand ha hrm hr₀ hR k
  have hlI := integrable_integratedScale_integrand ha hrm hr₀ hR l
  have hphilt (t : T) (hrt : 0 < r t) : phi (r t * k) < phi (r t * l) :=
    strictMonoOn_phi (mul_nonneg hrt.le hk) (mul_nonneg hrt.le hl)
      (mul_lt_mul_of_pos_left hkl hrt)
  have hle : (fun t ↦ a t * phi (r t * k)) ≤ᵐ[μ] (fun t ↦ a t * phi (r t * l)) := by
    filter_upwards [ha₀, hr] with t hat hrt
    exact mul_le_mul_of_nonneg_left (hphilt t hrt).le hat
  apply (integral_mono_ae hkI hlI hle).lt_of_ne
  intro heq
  have heqae := (integral_eq_iff_of_ae_le hkI hlI hle).mp heq
  have hzero : a =ᵐ[μ] 0 := by
    filter_upwards [ha₀, hr, heqae] with t hat hrt hEq
    by_contra hne
    have hat' : 0 < a t := hat.lt_of_ne (Ne.symm hne)
    exact (ne_of_lt (mul_lt_mul_of_pos_left (hphilt t hrt) hat')) hEq
  exact (ne_of_gt hmass) ((integral_eq_zero_iff_of_nonneg_ae ha₀ ha).mpr hzero)

/-- The pointwise rescaling estimate persists under the time integral. -/
theorem integratedScale_mul_bounds (ha : Integrable a μ) (ha₀ : 0 ≤ᵐ[μ] a)
    (hrm : AEMeasurable r μ) (hr₀ : 0 ≤ᵐ[μ] r) (hR : ∀ᵐ t ∂μ, r t ≤ R)
    {k y : ℝ} (hk : 0 ≤ k) (hy : 0 ≤ y) :
    min y (y ^ 2) * integratedScale μ a r k ≤ integratedScale μ a r (k * y) ∧
      integratedScale μ a r (k * y) ≤ max y (y ^ 2) * integratedScale μ a r k := by
  have hkI := integrable_integratedScale_integrand ha hrm hr₀ hR k
  have hkyI := integrable_integratedScale_integrand ha hrm hr₀ hR (k * y)
  simp only [integratedScale, ← integral_const_mul]
  constructor
  · apply integral_mono_ae (hkI.const_mul _) hkyI
    filter_upwards [ha₀, hr₀] with t hat hrt
    have h := mul_le_mul_of_nonneg_left (phi_mul_bounds (mul_nonneg hrt hk) hy).1 hat
    simpa only [mul_left_comm (a t), ← mul_assoc (r t) k y] using h
  · apply integral_mono_ae hkyI (hkI.const_mul _)
    filter_upwards [ha₀, hr₀] with t hat hrt
    have h := mul_le_mul_of_nonneg_left (phi_mul_bounds (mul_nonneg hrt hk) hy).2 hat
    simpa only [mul_left_comm (a t), ← mul_assoc (r t) k y] using h

theorem tendsto_integratedScale_atTop (ha : Integrable a μ) (ha₀ : 0 ≤ᵐ[μ] a)
    (hmass : 0 < ∫ t, a t ∂μ) (hrm : AEMeasurable r μ)
    (hr : ∀ᵐ t ∂μ, 0 < r t) (hR : ∀ᵐ t ∂μ, r t ≤ R) :
    Tendsto (integratedScale μ a r) atTop atTop := by
  have h1 : 0 < integratedScale μ a r 1 := by
    simpa only [integratedScale_zero] using
      strictMonoOn_integratedScale ha ha₀ hmass hrm hr hR
        (show (0 : ℝ) ∈ Ici 0 from mem_Ici.mpr le_rfl)
        (show (1 : ℝ) ∈ Ici 0 from mem_Ici.mpr zero_le_one) zero_lt_one
  refine tendsto_atTop.2 fun M ↦ ?_
  filter_upwards [eventually_ge_atTop (max 1 (M / integratedScale μ a r 1))] with k hk
  have hk1 : 1 ≤ k := (le_max_left _ _).trans hk
  have hk₀ : 0 ≤ k := zero_le_one.trans hk1
  have hkk : k ≤ k ^ 2 := by
    simpa only [one_mul, pow_two] using mul_le_mul_of_nonneg_right hk1 hk₀
  have hMk : M ≤ k * integratedScale μ a r 1 :=
    (div_le_iff₀ h1).mp ((le_max_right _ _).trans hk)
  apply hMk.trans
  simpa only [min_eq_left hkk, one_mul] using
    (integratedScale_mul_bounds ha ha₀ hrm (hr.mono fun _ ht ↦ ht.le) hR zero_le_one hk₀).1

/-- The normalization in Lemma D.1 and its uniform bounds at rescaled frequencies. -/
theorem exists_normalized_integratedScale (ha : Integrable a μ) (ha₀ : 0 ≤ᵐ[μ] a)
    (hmass : 0 < ∫ t, a t ∂μ) (hrm : AEMeasurable r μ)
    (hr : ∀ᵐ t ∂μ, 0 < r t) (hR : ∀ᵐ t ∂μ, r t ≤ R) (hR₀ : 0 ≤ R) :
    ∃ k₀ > 0, integratedScale μ a r k₀ = 1 ∧
      ∀ y ≥ 0, min y (y ^ 2) ≤ integratedScale μ a r (k₀ * y) ∧
        integratedScale μ a r (k₀ * y) ≤ max y (y ^ 2) := by
  have htop := tendsto_integratedScale_atTop ha ha₀ hmass hrm hr hR
  obtain ⟨K, hK, hYK⟩ :=
    ((eventually_ge_atTop (1 : ℝ)).and ((tendsto_atTop.1 htop) 1)).exists
  have hK₀ : 0 ≤ K := zero_le_one.trans hK
  have hcont := continuous_integratedScale ha hrm (hr.mono fun _ ht ↦ ht.le) hR hR₀
  have hyone : (1 : ℝ) ∈ Icc (integratedScale μ a r 0) (integratedScale μ a r K) :=
    ⟨by simp, hYK⟩
  obtain ⟨k₀, hk₀, hY⟩ := intermediate_value_Icc hK₀ hcont.continuousOn hyone
  have hk₀pos : 0 < k₀ := hk₀.1.lt_of_ne (by
    rintro rfl
    exact zero_ne_one (by simpa only [integratedScale_zero] using hY))
  refine ⟨k₀, hk₀pos, hY, fun y hy ↦ ?_⟩
  simpa only [hY, mul_one] using
    integratedScale_mul_bounds ha ha₀ hrm (hr.mono fun _ ht ↦ ht.le) hR hk₀pos.le hy

end

end DropFormation.Manuscript.AppD.Lemma01IntegratedScale
