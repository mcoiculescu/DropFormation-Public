import DropFormation.Manuscript.S03.Prop01MomentFormula
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Uniqueness of the selected exponent

The moment ratio in Proposition 3.1 is proportional to the mean height for
the density \(Z_\delta(x)x^{-5}\) on \(x>1\). The derivative of the log
coordinate gives the monotone density tilt. The two-sample covariance
formula gives strict monotonicity of the mean.
-/

namespace DropFormation
namespace Similarity

open Asymptotics Filter MeasureTheory Set

private theorem heightCoordinate_pos {δ x : ℝ} (hδ : 1 < δ) (hx : 1 < x) :
    0 < heightCoordinate δ x := by
  rw [← heightCoordinate_one δ]
  exact strictMonoOn_heightCoordinate_wide hδ self_mem_Ici hx.le hx

private theorem hasDerivAt_log_heightCoordinate {δ x : ℝ} (hδ : 1 < δ) (hx : 1 < x) :
    HasDerivAt (fun y => Real.log (heightCoordinate δ y))
      (1 / (2 * (x - 1)) + (2 * δ - 1) / (2 * (x + (2 * δ - 1)))) x := by
  have hZ₀ := (heightCoordinate_pos hδ hx).ne'
  have h := (hasDerivAt_heightCoordinate hδ hx).log hZ₀
  rwa [mul_comm, mul_div_cancel_right₀ _ hZ₀] at h

theorem strictMonoOn_heightCoordinate_ratio_wide {δ₁ δ₂ : ℝ} (h₁ : 1 < δ₁) (h₁₂ : δ₁ < δ₂) :
    StrictMonoOn (fun x => heightCoordinate δ₂ x / heightCoordinate δ₁ x) (Ioi 1) := by
  have h₂ := h₁.trans h₁₂
  let F := fun x => Real.log (heightCoordinate δ₂ x) - Real.log (heightCoordinate δ₁ x)
  have hcont : ContinuousOn F (Ioi 1) :=
    ((continuous_heightCoordinate_wide h₂).continuousOn.log fun _ hx =>
      (heightCoordinate_pos h₂ hx).ne').sub
    ((continuous_heightCoordinate_wide h₁).continuousOn.log fun _ hx =>
      (heightCoordinate_pos h₁ hx).ne')
  have hmon : StrictMonoOn F (Ioi 1) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioi _) hcont
    intro x hx
    rw [isOpen_Ioi.interior_eq] at hx
    have hx₁ : 1 < x := hx
    have hz : 0 < x := zero_lt_one.trans hx₁
    have hc₁ : 0 < x + (2 * δ₁ - 1) := by linarith
    have hc₂ : 0 < x + (2 * δ₂ - 1) := by linarith
    have hd := ((hasDerivAt_log_heightCoordinate h₂ hx₁).sub
      (hasDerivAt_log_heightCoordinate h₁ hx₁)).deriv
    change deriv F x = _ at hd
    rw [hd]
    have hdiff :
        (1 / (2 * (x - 1)) + (2 * δ₂ - 1) / (2 * (x + (2 * δ₂ - 1)))) -
          (1 / (2 * (x - 1)) + (2 * δ₁ - 1) / (2 * (x + (2 * δ₁ - 1)))) =
          x * (δ₂ - δ₁) / ((x + (2 * δ₂ - 1)) * (x + (2 * δ₁ - 1))) := by
      have hxsub : x - 1 ≠ 0 := (sub_pos.mpr hx₁).ne'
      field_simp [hxsub, hc₁.ne', hc₂.ne']
      ring
    rw [hdiff]
    exact div_pos (mul_pos hz (sub_pos.mpr h₁₂)) (mul_pos hc₂ hc₁)
  intro x hx y hy hxy
  have hlt := hmon hx hy hxy
  dsimp only [F] at hlt
  rw [← Real.log_div (heightCoordinate_pos h₂ hx).ne' (heightCoordinate_pos h₁ hx).ne',
    ← Real.log_div (heightCoordinate_pos h₂ hy).ne' (heightCoordinate_pos h₁ hy).ne'] at hlt
  exact (Real.log_lt_log_iff (div_pos (heightCoordinate_pos h₂ hx) (heightCoordinate_pos h₁ hx))
    (div_pos (heightCoordinate_pos h₂ hy) (heightCoordinate_pos h₁ hy))).mp hlt

private theorem integrableOn_heightCoordinate_mul_rpow {δ p : ℝ}
    (hδ : 1 < δ) (hexp : δ + p < -1) :
    IntegrableOn (fun x => heightCoordinate δ x * x ^ p) (Ioi (1 : ℝ)) := by
  have hcont : ContinuousOn (fun x => heightCoordinate δ x * x ^ p) (Ici (1 : ℝ)) :=
    (continuous_heightCoordinate_wide hδ).continuousOn.mul
      (continuous_id.continuousOn.rpow_const fun x hx =>
        Or.inl (zero_lt_one.trans_le (show 1 ≤ x from hx)).ne')
  have hAsym : (fun x => heightCoordinate δ x * x ^ p) ~[atTop] (fun x : ℝ => x ^ (δ + p)) := by
    refine ((heightCoordinate_isEquivalent_wide δ hδ).mul
      (show (fun x : ℝ => x ^ p) ~[atTop] (fun x : ℝ => x ^ p) from IsEquivalent.refl)).congr_right ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    change x ^ δ * x ^ p = x ^ (δ + p)
    rw [Real.rpow_add hx]
  exact ((hcont.locallyIntegrableOn measurableSet_Ici).integrableOn_of_isBigO_atTop
    hAsym.isBigO (integrableAtFilter_rpow_atTop_iff.mpr hexp)).mono_set Ioi_subset_Ici_self

private noncomputable def density (δ x : ℝ) : ℝ :=
  heightCoordinate δ x * x ^ (-5 : ℝ)

private theorem density_pos {δ x : ℝ} (hδ : 1 < δ) (hx : 1 < x) :
    0 < density δ x :=
  mul_pos (heightCoordinate_pos hδ hx) (Real.rpow_pos_of_pos (zero_lt_one.trans hx) _)

private theorem id_mul_density_eq {δ x : ℝ} (hx : 0 < x) :
    x * density δ x = heightCoordinate δ x * x ^ (-4 : ℝ) := by
  have hpow : x * x ^ (-5 : ℝ) = x ^ (-4 : ℝ) := by
    rw [mul_comm, ← Real.rpow_add_one hx.ne']
    norm_num
  unfold density
  rw [mul_left_comm, hpow]

private theorem integrable_density {δ : ℝ} (hδ : 1 < δ) (hδ' : δ < 3) :
    IntegrableOn (density δ) (Ioi (1 : ℝ)) :=
  integrableOn_heightCoordinate_mul_rpow hδ (by linarith)

private theorem integrable_id_mul_density {δ : ℝ} (hδ : 1 < δ) (hδ' : δ < 3) :
    IntegrableOn (fun x => x * density δ x) (Ioi (1 : ℝ)) := by
  have h := integrableOn_heightCoordinate_mul_rpow (p := -4) hδ (by linarith)
  exact h.congr_fun (fun _ hx => (id_mul_density_eq (zero_lt_one.trans hx)).symm) measurableSet_Ioi

private theorem integral_density_pos {δ : ℝ} (hδ : 1 < δ) (hδ' : δ < 3) :
    0 < ∫ x in Ioi (1 : ℝ), density δ x := by
  have hae : ∀ᵐ x ∂volume.restrict (Ioi (1 : ℝ)), x ∈ Ioi (1 : ℝ) :=
    ae_restrict_mem measurableSet_Ioi
  refine (integral_pos_iff_support_of_nonneg_ae
    (hae.mono fun _ hx => (density_pos hδ hx).le) (integrable_density hδ hδ')).mpr ?_
  have hsubset : Ioo (2 : ℝ) 3 ⊆ Function.support (density δ) := by
    intro x hx
    exact (density_pos hδ ((by norm_num : (1 : ℝ) < 2).trans hx.1)).ne'
  refine lt_of_lt_of_le ?_ (measure_mono hsubset)
  rw [Measure.restrict_apply measurableSet_Ioo, Set.inter_eq_left.mpr]
  · norm_num [Real.volume_Ioo]
  · exact fun _ hx => (by norm_num : (1 : ℝ) < 2).trans hx.1

private theorem density_mean_lt {δ₁ δ₂ : ℝ} (h₁ : 1 < δ₁) (h₁₂ : δ₁ < δ₂) (h₂' : δ₂ < 3) :
    ((∫ x in Ioi (1 : ℝ), x * density δ₁ x) / (∫ x in Ioi (1 : ℝ), density δ₁ x)) <
    ((∫ x in Ioi (1 : ℝ), x * density δ₂ x) / (∫ x in Ioi (1 : ℝ), density δ₂ x)) := by
  have h₂ := h₁.trans h₁₂
  have h₁' := h₁₂.trans h₂'
  let μ : Measure ℝ := volume.restrict (Ioi (1 : ℝ))
  let p₁ := density δ₁
  let p₂ := density δ₂
  let n₁ := fun x : ℝ => x * p₁ x
  let n₂ := fun x : ℝ => x * p₂ x
  let g := fun x => heightCoordinate δ₂ x / heightCoordinate δ₁ x
  have htilt (x : ℝ) (hx : 1 < x) : g x * p₁ x = p₂ x := by
    dsimp only [g, p₁, p₂, density]
    rw [← mul_assoc, div_mul_cancel₀ _ (heightCoordinate_pos h₁ hx).ne']
  have hmon : StrictMonoOn g (Ioi 1) := strictMonoOn_heightCoordinate_ratio_wide h₁ h₁₂
  let K := fun z : ℝ × ℝ => (z.1 - z.2) *
    (p₂ z.1 * p₁ z.2 - p₁ z.1 * p₂ z.2)
  have hK (x y : ℝ) (hx : 1 < x) (hy : 1 < y) :
      K (x, y) = (x - y) * (g x - g y) * (p₁ x * p₁ y) := by
    simp only [K, ← htilt x hx, ← htilt y hy]
    ring
  have hxpos (x : ℝ) (hx : 1 < x) : 0 < p₁ x := density_pos h₁ hx
  have hKn (x y : ℝ) (hx : 1 < x) (hy : 1 < y) : 0 ≤ K (x, y) := by
    rw [hK x y hx hy]
    apply mul_nonneg _ (mul_nonneg (hxpos x hx).le (hxpos y hy).le)
    by_cases hxy : x ≤ y
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hxy)
        (sub_nonpos.mpr (hmon.monotoneOn hx hy hxy))
    · have hyx : y ≤ x := le_of_lt (lt_of_not_ge hxy)
      exact mul_nonneg (sub_nonneg.mpr hyx) (sub_nonneg.mpr (hmon.monotoneOn hy hx hyx))
  have hp₁ : Integrable p₁ μ := integrable_density h₁ h₁'
  have hp₂ : Integrable p₂ μ := integrable_density h₂ h₂'
  have hn₁ : Integrable n₁ μ := integrable_id_mul_density h₁ h₁'
  have hn₂ : Integrable n₂ μ := integrable_id_mul_density h₂ h₂'
  let U := fun z : ℝ × ℝ => n₂ z.1 * p₁ z.2
  let V := fun z : ℝ × ℝ => n₁ z.1 * p₂ z.2
  let W := fun z : ℝ × ℝ => p₂ z.1 * n₁ z.2
  let X := fun z : ℝ × ℝ => p₁ z.1 * n₂ z.2
  have hU : Integrable U (μ.prod μ) := hn₂.mul_prod hp₁
  have hV : Integrable V (μ.prod μ) := hn₁.mul_prod hp₂
  have hW : Integrable W (μ.prod μ) := hp₂.mul_prod hn₁
  have hX : Integrable X (μ.prod μ) := hp₁.mul_prod hn₂
  have hExpand : K = U - V - W + X := by
    funext z
    simp only [K, U, V, W, X, n₁, n₂, Pi.sub_apply, Pi.add_apply]
    ring
  have hKint : Integrable K (μ.prod μ) := by
    rw [hExpand]
    exact ((hU.sub hV).sub hW).add hX
  have hμ : ∀ᵐ x ∂μ, x ∈ Ioi (1 : ℝ) := ae_restrict_mem measurableSet_Ioi
  have hμprod : ∀ᵐ z ∂μ.prod μ, z ∈ Ioi (1 : ℝ) ×ˢ Ioi (1 : ℝ) :=
    (Measure.ae_prod_mem_iff_ae_ae_mem (measurableSet_Ioi.prod measurableSet_Ioi)).mpr <|
      hμ.mono (fun _ hx => hμ.mono (fun _ hy => ⟨hx, hy⟩))
  have hKae : 0 ≤ᵐ[μ.prod μ] K :=
    hμprod.mono (fun z hz => hKn z.1 z.2 hz.1 hz.2)
  have hKpos : 0 < ∫ z, K z ∂μ.prod μ := by
    apply (integral_pos_iff_support_of_nonneg_ae hKae hKint).mpr
    have hsub : Ioo (3 : ℝ) 4 ×ˢ Ioo (2 : ℝ) 3 ⊆ Function.support K := by
      intro z hz
      have hx : 1 < z.1 := (by norm_num : (1 : ℝ) < 3).trans hz.1.1
      have hy : 1 < z.2 := (by norm_num : (1 : ℝ) < 2).trans hz.2.1
      have hyx : z.2 < z.1 := hz.2.2.trans hz.1.1
      apply ne_of_gt
      rw [hK z.1 z.2 hx hy]
      exact mul_pos (mul_pos (sub_pos.mpr hyx) (sub_pos.mpr (hmon hy hx hyx)))
        (mul_pos (hxpos z.1 hx) (hxpos z.2 hy))
    refine lt_of_lt_of_le ?_ (measure_mono hsub)
    rw [Measure.prod_prod]
    have hinterval {a b : ℝ} (ha : 1 ≤ a) (hab : a < b) : 0 < μ (Ioo a b) := by
      rw [show μ = volume.restrict (Ioi (1 : ℝ)) from rfl,
        Measure.restrict_apply measurableSet_Ioo,
        inter_eq_left.mpr (show Ioo a b ⊆ Ioi (1 : ℝ) from fun _ hx => ha.trans_lt hx.1),
        Real.volume_Ioo]
      exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)
    exact ENNReal.mul_pos_iff.mpr
      ⟨hinterval (by norm_num) (by norm_num), hinterval (by norm_num) (by norm_num)⟩
  have hKeval :
      (∫ z, K z ∂μ.prod μ) =
        2 * ((∫ x, n₂ x ∂μ) * (∫ x, p₁ x ∂μ) - (∫ x, n₁ x ∂μ) * (∫ x, p₂ x ∂μ)) := by
    rw [hExpand, integral_add' ((hU.sub hV).sub hW) hX, integral_sub' (hU.sub hV) hW,
      integral_sub' hU hV]
    simp only [U, V, W, X, integral_prod_mul]
    ring
  rw [hKeval] at hKpos
  have hpos₁ : 0 < ∫ x, p₁ x ∂μ := integral_density_pos h₁ h₁'
  have hpos₂ : 0 < ∫ x, p₂ x ∂μ := integral_density_pos h₂ h₂'
  exact (div_lt_div_iff₀ hpos₁ hpos₂).mpr (by linarith)

private theorem integral_inv_profile_pow_eq_twice_half (δ : ℝ) (hδ : 1 < δ) (k : ℕ) :
    (∫ y : ℝ, (wideProfile δ hδ y ^ k)⁻¹) =
      2 * ∫ y in Ioi (0 : ℝ), (wideProfile δ hδ y ^ k)⁻¹ := by
  have habs (y : ℝ) : wideProfile δ hδ |y| = wideProfile δ hδ y := by
    simp only [wideProfile, abs_abs]
  simpa only [habs] using
    (integral_comp_abs (f := fun y => (wideProfile δ hδ y ^ k)⁻¹))

theorem strictMono_selected_momentRatio_wide :
    StrictMono (fun δ : Ioo (1 : ℝ) 3 =>
      (∫ y : ℝ, (wideProfile δ δ.property.1 y ^ (3 : ℕ))⁻¹) /
        (∫ y : ℝ, (wideProfile δ δ.property.1 y ^ (4 : ℕ))⁻¹)) := by
  intro δ₁ δ₂ h₁₂
  have hratio (δ : ℝ) (hδ : 1 < δ) (hδ' : δ < 3) :
      (∫ y : ℝ, (wideProfile δ hδ y ^ (3 : ℕ))⁻¹) /
        (∫ y : ℝ, (wideProfile δ hδ y ^ (4 : ℕ))⁻¹) =
      (3 / 4 : ℝ) *
        ((∫ x in Ioi (1 : ℝ), x * density δ x) /
          (∫ x in Ioi (1 : ℝ), density δ x)) := by
    have hcoord3 := half_moment_eq_integral_heightCoordinate_wide δ hδ 3 (by simpa using hδ')
    have hcoord4 := half_moment_eq_integral_heightCoordinate_wide δ hδ 4 (by norm_num; linarith)
    have hN : (∫ x in Ioi (1 : ℝ), heightCoordinate δ x * x ^ (-4 : ℝ)) =
        ∫ x in Ioi (1 : ℝ), x * density δ x :=
      setIntegral_congr_fun measurableSet_Ioi (fun _ hx =>
        (id_mul_density_eq (zero_lt_one.trans hx)).symm)
    simp only [Nat.cast_ofNat, show (-(3 : ℝ) - 1) = -4 by norm_num] at hcoord3
    simp only [Nat.cast_ofNat, show (-(4 : ℝ) - 1) = -5 by norm_num] at hcoord4
    simp only [integral_inv_profile_pow_eq_twice_half δ hδ, hcoord3, hcoord4]
    rw [hN]
    change (2 * (3 * ∫ x in Ioi (1 : ℝ), x * density δ x)) /
      (2 * (4 * ∫ x in Ioi (1 : ℝ), density δ x)) = _
    field_simp [(integral_density_pos hδ hδ').ne']
  dsimp only
  rw [hratio δ₁ δ₁.property.1 δ₁.property.2, hratio δ₂ δ₂.property.1 δ₂.property.2]
  exact mul_lt_mul_of_pos_left (density_mean_lt δ₁.property.1 h₁₂ δ₂.property.2) (by norm_num)

/-- The consistency equation in the introduction has at most one solution in \((1,3)\). -/
theorem selected_exponent_unique_wide {δ₁ δ₂ : ℝ} (h₁ : 1 < δ₁) (h₂ : 1 < δ₂)
    (h₁' : δ₁ < 3) (h₂' : δ₂ < 3)
    (hs₁ : (∫ y : ℝ, (wideProfile δ₁ h₁ y ^ (3 : ℕ))⁻¹) /
        (∫ y : ℝ, (wideProfile δ₁ h₁ y ^ (4 : ℕ))⁻¹) = (2 * δ₁ - 1) / (2 * (δ₁ - 1)))
    (hs₂ : (∫ y : ℝ, (wideProfile δ₂ h₂ y ^ (3 : ℕ))⁻¹) /
        (∫ y : ℝ, (wideProfile δ₂ h₂ y ^ (4 : ℕ))⁻¹) = (2 * δ₂ - 1) / (2 * (δ₂ - 1))) :
    δ₁ = δ₂ := by
  have hanti : StrictAntiOn (fun δ : ℝ => (2 * δ - 1) / (2 * (δ - 1))) (Ioi 1) := by
    intro a ha b hb hab
    have ha₀ : 0 < 2 * (a - 1) := by have : 1 < a := ha; linarith
    have hb₀ : 0 < 2 * (b - 1) := by have : 1 < b := hb; linarith
    apply (div_lt_div_iff₀ hb₀ ha₀).mpr
    nlinarith
  have hf₁ : δ₁ ∈ Ioo (1 : ℝ) 3 := ⟨h₁, h₁'⟩
  have hf₂ : δ₂ ∈ Ioo (1 : ℝ) 3 := ⟨h₂, h₂'⟩
  let a : Ioo (1 : ℝ) 3 := ⟨δ₁, hf₁⟩
  let b : Ioo (1 : ℝ) 3 := ⟨δ₂, hf₂⟩
  rcases lt_trichotomy δ₁ δ₂ with h | h | h
  · have hh := strictMono_selected_momentRatio_wide (show a < b from h)
    dsimp only [a, b] at hh
    rw [hs₁, hs₂] at hh
    exact ((hanti h₁ h₂ h).not_gt hh).elim
  · exact h
  · have hh := strictMono_selected_momentRatio_wide (show b < a from h)
    dsimp only [a, b] at hh
    rw [hs₂, hs₁] at hh
    exact ((hanti h₂ h₁ h).not_gt hh).elim

theorem strictMonoOn_heightCoordinate_ratio {δ₁ δ₂ : ℝ}
    (h₁ : 2 < δ₁) (h₁₂ : δ₁ < δ₂) :
    StrictMonoOn (fun x => heightCoordinate δ₂ x / heightCoordinate δ₁ x) (Ioi 1) :=
  strictMonoOn_heightCoordinate_ratio_wide (one_lt_two.trans h₁) h₁₂

theorem strictMono_selected_momentRatio :
    StrictMono (fun δ : Ioo (2 : ℝ) 3 =>
      (∫ y : ℝ, (profile δ δ.property.1 y ^ (3 : ℕ))⁻¹) /
        (∫ y : ℝ, (profile δ δ.property.1 y ^ (4 : ℕ))⁻¹)) := by
  intro a b hab
  let a' : Ioo (1 : ℝ) 3 := ⟨a, one_lt_two.trans a.property.1, a.property.2⟩
  let b' : Ioo (1 : ℝ) 3 := ⟨b, one_lt_two.trans b.property.1, b.property.2⟩
  have h := strictMono_selected_momentRatio_wide (show a' < b' from hab)
  simpa only [profile, a', b'] using h

theorem selected_exponent_unique {δ₁ δ₂ : ℝ} (h₁ : 2 < δ₁) (h₂ : 2 < δ₂)
    (h₁' : δ₁ < 3) (h₂' : δ₂ < 3)
    (hs₁ : (∫ y : ℝ, (profile δ₁ h₁ y ^ (3 : ℕ))⁻¹) /
        (∫ y : ℝ, (profile δ₁ h₁ y ^ (4 : ℕ))⁻¹) = (2 * δ₁ - 1) / (2 * (δ₁ - 1)))
    (hs₂ : (∫ y : ℝ, (profile δ₂ h₂ y ^ (3 : ℕ))⁻¹) /
        (∫ y : ℝ, (profile δ₂ h₂ y ^ (4 : ℕ))⁻¹) = (2 * δ₂ - 1) / (2 * (δ₂ - 1))) :
    δ₁ = δ₂ :=
  selected_exponent_unique_wide (one_lt_two.trans h₁) (one_lt_two.trans h₂) h₁' h₂' hs₁ hs₂

end Similarity
end DropFormation
