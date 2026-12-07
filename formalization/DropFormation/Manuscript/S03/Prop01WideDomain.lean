import DropFormation.Manuscript.S03.Prop01SimilarityRange

/-!
# The full finite-moment domain in Proposition 3.1

The introduction formulates the pinch-off theorem with \(2<\delta_0<3\).
In §3 the unforced particle law starts at any \(q>1\), and finite moments
restrict that domain to \(q>5/4\). This file records uniqueness over this
whole domain, with the same selected exponent and printed brackets.
-/

namespace DropFormation.Manuscript.S03.Prop01

open MeasureTheory Set Similarity
open Prop01Tail (delta)

theorem one_lt_delta {q : ℝ} (hq : 1 < q) : 1 < delta q := by
  unfold delta
  exact lt_add_of_pos_right 1 (one_div_pos.mpr (mul_pos (by norm_num) (sub_pos.mpr hq)))

theorem delta_lt_three_iff {q : ℝ} (hq : 1 < q) : delta q < 3 ↔ 5 / 4 < q := by
  have hden : 0 < 2 * (q - 1) := mul_pos (by norm_num) (sub_pos.mpr hq)
  unfold delta
  constructor
  · intro h
    have hdiv : 1 / (2 * (q - 1)) < 2 := by linarith
    have := (div_lt_iff₀ hden).mp hdiv
    linarith
  · intro h
    have hdiv : 1 / (2 * (q - 1)) < 2 := (div_lt_iff₀ hden).mpr (by linarith)
    linarith

theorem delta_tensionParameter {δ : ℝ} (hδ : 1 < δ) :
    delta (tensionParameter δ) = δ := by
  have hd : δ - 1 ≠ 0 := (sub_pos.mpr hδ).ne'
  have heq : tensionParameter δ - 1 = 1 / (2 * (δ - 1)) := by
    unfold tensionParameter
    field_simp [hd]
    ring
  unfold delta
  rw [heq]
  field_simp [hd]
  ring

private theorem even_moment_integrable_of_half {f : ℝ → ℝ} (hEven : Function.Even f)
    (hf : IntegrableOn f (Ioi (0 : ℝ))) : Integrable f := by
  have hneg : IntegrableOn f (Iic (0 : ℝ)) := by
    rw [← Measure.map_neg_eq_self (volume : Measure ℝ)]
    let neg : MeasurableEmbedding (fun x : ℝ => -x) := (Homeomorph.neg ℝ).measurableEmbedding
    rw [neg.integrableOn_map_iff]
    change IntegrableOn (fun x => f (-x)) _
    rw [show (fun x => f (-x)) = f from funext hEven]
    simp only [neg_preimage, neg_Iic, neg_zero]
    exact Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi hf
  rw [← integrableOn_univ, ← Iic_union_Ioi, integrableOn_union]
  exact ⟨hneg, hf⟩

/-- The integrand \(f_\delta^{-k}\) on the full line. The half-line integral is \(J_k\). -/
noncomputable def tensionMomentIntegrand (q : ℝ) (hq : 1 < q) (k : ℕ) (y : ℝ) : ℝ :=
  (wideProfile (delta q) (one_lt_delta hq) y ^ k)⁻¹

private theorem tensionMomentIntegrand_even (q : ℝ) (hq : 1 < q) (k : ℕ) :
    Function.Even (tensionMomentIntegrand q hq k) := by
  intro y
  simp only [tensionMomentIntegrand, wideProfile_even (delta q) (one_lt_delta hq) y]

theorem tensionMoment_half_integrable_iff (q : ℝ) (hq : 1 < q) (k : ℕ) :
    IntegrableOn (tensionMomentIntegrand q hq k) (Ioi (0 : ℝ)) ↔ delta q < (k : ℝ) := by
  rw [← integrable_inv_wideProfile_pow_iff (delta q) (one_lt_delta hq) k]
  exact ⟨even_moment_integrable_of_half (tensionMomentIntegrand_even q hq k),
    fun h => h.integrableOn⟩

theorem finite_tension_moments_iff (q : ℝ) (hq : 1 < q) :
    (IntegrableOn (tensionMomentIntegrand q hq 3) (Ioi (0 : ℝ)) ∧
      IntegrableOn (tensionMomentIntegrand q hq 4) (Ioi (0 : ℝ))) ↔ 5 / 4 < q := by
  rw [tensionMoment_half_integrable_iff, tensionMoment_half_integrable_iff,
    ← delta_lt_three_iff hq]
  simp only [Nat.cast_ofNat]
  exact ⟨fun h => h.1, fun h => ⟨h, h.trans (by norm_num)⟩⟩

private theorem full_wide_moment_eq_twice_half (δ : ℝ) (hδ : 1 < δ) (k : ℕ) :
    (∫ y : ℝ, (wideProfile δ hδ y ^ k)⁻¹) =
      2 * ∫ y in Ioi (0 : ℝ), (wideProfile δ hδ y ^ k)⁻¹ := by
  have habs (y : ℝ) : wideProfile δ hδ |y| = wideProfile δ hδ y := by
    simp only [wideProfile, abs_abs]
  simpa only [habs] using
    (integral_comp_abs (f := fun y => (wideProfile δ hδ y ^ k)⁻¹))

private theorem full_wide_moment_quotient_eq_half (δ : ℝ) (hδ : 1 < δ) :
    (∫ y : ℝ, (wideProfile δ hδ y ^ (3 : ℕ))⁻¹) /
        (∫ y : ℝ, (wideProfile δ hδ y ^ (4 : ℕ))⁻¹) =
      (∫ y in Ioi (0 : ℝ), (wideProfile δ hδ y ^ (3 : ℕ))⁻¹) /
        (∫ y in Ioi (0 : ℝ), (wideProfile δ hδ y ^ (4 : ℕ))⁻¹) := by
  rw [full_wide_moment_eq_twice_half δ hδ 3, full_wide_moment_eq_twice_half δ hδ 4,
    mul_div_mul_left _ _ two_ne_zero]

/-- Equation (11) for the whole unforced range \(q>1\), with the moment condition. -/
def IsConsistentTension (q : ℝ) (hq : 1 < q) : Prop :=
  IntegrableOn (tensionMomentIntegrand q hq 3) (Ioi (0 : ℝ)) ∧
    IntegrableOn (tensionMomentIntegrand q hq 4) (Ioi (0 : ℝ)) ∧
    q = (∫ y in Ioi (0 : ℝ), tensionMomentIntegrand q hq 3 y) /
      (∫ y in Ioi (0 : ℝ), tensionMomentIntegrand q hq 4 y)

theorem isConsistentTension_iff (q : ℝ) (hq : 1 < q) :
    IsConsistentTension q hq ↔
      delta q < 3 ∧
        (∫ y : ℝ, (wideProfile (delta q) (one_lt_delta hq) y ^ (3 : ℕ))⁻¹) /
          (∫ y : ℝ, (wideProfile (delta q) (one_lt_delta hq) y ^ (4 : ℕ))⁻¹) =
        tensionParameter (delta q) := by
  rw [full_wide_moment_quotient_eq_half]
  change (IntegrableOn (tensionMomentIntegrand q hq 3) (Ioi (0 : ℝ)) ∧
      IntegrableOn (tensionMomentIntegrand q hq 4) (Ioi (0 : ℝ)) ∧ _) ↔
    delta q < 3 ∧ (∫ y in Ioi (0 : ℝ), tensionMomentIntegrand q hq 3 y) /
      (∫ y in Ioi (0 : ℝ), tensionMomentIntegrand q hq 4 y) = tensionParameter (delta q)
  have hqeq : tensionParameter (delta q) = q :=
    (Prop01MomentSeries.tension_eq_delta hq).symm
  rw [tensionMoment_half_integrable_iff, tensionMoment_half_integrable_iff, hqeq]
  simp only [Nat.cast_ofNat]
  constructor
  · rintro ⟨h3, _, hs⟩
    exact ⟨h3, hs.symm⟩
  · rintro ⟨h3, hs⟩
    exact ⟨h3, h3.trans (by norm_num), hs.symm⟩

/-- The consistency equation has a unique solution among all \(q>1\) with finite
moments, together with both printed brackets in Proposition 3.1. -/
theorem result_on_all_finite_moments :
    ∃ q₀ : ℝ, ∃ hq₀ : 1 < q₀, IsConsistentTension q₀ hq₀ ∧
      (∀ (q : ℝ) (hq : 1 < q), IsConsistentTension q hq → q = q₀) ∧
      1.42557838419 < q₀ ∧ q₀ < 1.42557838420 ∧
      2.1748717006384 < delta q₀ ∧ delta q₀ < 2.1748717006661 := by
  obtain ⟨δ, hδ, hs, _, hlo, hhi, hδlo, hδhi⟩ := result_on_similarity_range
  let q₀ := tensionParameter δ
  have hq₀ : 1 < q₀ := by dsimp only [q₀]; linarith
  have heq : delta q₀ = δ := delta_tensionParameter (one_lt_two.trans hδ)
  have hsWide (d : ℝ) (hd : 1 < d) (hEq : d = δ) :
      d < 3 ∧
        (∫ y : ℝ, (wideProfile d hd y ^ (3 : ℕ))⁻¹) /
          (∫ y : ℝ, (wideProfile d hd y ^ (4 : ℕ))⁻¹) = tensionParameter d := by
    subst d
    exact ⟨hs.1, hs.2.2.2⟩
  have hs₀ : IsConsistentTension q₀ hq₀ := by
    exact (isConsistentTension_iff q₀ hq₀).mpr
      (hsWide (delta q₀) (one_lt_delta hq₀) heq)
  refine ⟨q₀, hq₀, hs₀, ?_, hlo, hhi, by rwa [heq], by rwa [heq]⟩
  intro q hq hqsel
  obtain ⟨hδq, hqcons⟩ := (isConsistentTension_iff q hq).mp hqsel
  obtain ⟨hδ₀, hq₀cons⟩ := (isConsistentTension_iff q₀ hq₀).mp hs₀
  have hD := selected_exponent_unique_wide (one_lt_delta hq) (one_lt_delta hq₀)
    hδq hδ₀ hqcons hq₀cons
  exact (Prop01MomentSeries.tension_eq_delta hq).trans <|
    (congrArg tensionParameter hD).trans (Prop01MomentSeries.tension_eq_delta hq₀).symm

end DropFormation.Manuscript.S03.Prop01
