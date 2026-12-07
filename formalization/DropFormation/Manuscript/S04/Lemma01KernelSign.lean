import DropFormation.Manuscript.S04.Lemma01Covariance
import DropFormation.Manuscript.S04.Lemma01Signed

/-!
# The sign of the response kernel in Lemma 4.1

The selected moment identity centers the signed density at the pivot
\(4q_\infty/3\). Subtraction of the modulation at that pivot makes the
integrand nonpositive pointwise.
-/

namespace DropFormation
namespace Similarity

open Filter MeasureTheory Set
open DropFormation.Manuscript.S04.Lemma01Covariance

theorem monotoneOn_profile (δ : ℝ) (hδ : 2 < δ) : MonotoneOn (profile δ hδ) (Ici 0) := by
  intro y hy z hz hyz
  apply le_of_not_gt
  intro h
  have H := strictMonoOn_heightCoordinate hδ (one_le_profile δ hδ z)
    (one_le_profile δ hδ y) h
  rw [heightCoordinate_profile, heightCoordinate_profile,
    abs_of_nonneg (show 0 ≤ z from hz), abs_of_nonneg (show 0 ≤ y from hy)] at H
  exact (not_lt_of_ge hyz) H

theorem monotoneOn_responseModulation (δ : ℝ) (hδ : 2 < δ) :
    MonotoneOn (responseModulation δ hδ) (Ici 0) := by
  intro y hy z hz hyz
  let a := profile δ hδ y
  let b := profile δ hδ z
  let c : ℝ := 2 * δ - 1
  have ha : 1 ≤ a := one_le_profile δ hδ y
  have hb : 1 ≤ b := one_le_profile δ hδ z
  have hab : a ≤ b := monotoneOn_profile δ hδ hy hz hyz
  have hc : 0 < c := by dsimp only [c]; linarith
  have hac : 0 < a + c := by linarith
  have hbc : 0 < b + c := by linarith
  have hRatio : (a - 1) / (a + c) ≤ (b - 1) / (b + c) := by
    apply (div_le_div_iff₀ hac hbc).mpr
    nlinarith only [mul_nonneg (sub_nonneg.mpr hab) (show 0 ≤ 1 + c by linarith)]
  unfold responseModulation
  simpa only [mul_div_assoc] using mul_le_mul_of_nonneg_left hRatio (show 0 ≤ δ - 1 by linarith)

private theorem responseModulation_le_delta_sub_one (δ : ℝ) (hδ : 2 < δ) (y : ℝ) :
    responseModulation δ hδ y ≤ δ - 1 := by
  have hf : 1 ≤ profile δ hδ y := one_le_profile δ hδ y
  unfold responseModulation
  apply (div_le_iff₀ (show 0 < profile δ hδ y + (2 * δ - 1) by linarith)).mpr
  exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)

theorem signedResponseDensity_eq_heightDensity (δ x : ℝ) :
    signedResponseDensity δ x = (4 * qOfDelta δ - 3 * x) * heightDensity δ x := by
  unfold signedResponseDensity heightDensity
  ring

private theorem signedResponseDensity_split (δ : ℝ) :
    signedResponseDensity δ =
      fun x => (4 * qOfDelta δ) * heightDensity δ x - 3 * (heightDensity δ x * x) := by
  funext x
  rw [signedResponseDensity_eq_heightDensity]
  ring

theorem integrableOn_signedResponseDensity {δ : ℝ} (hδ : 2 < δ) (hδ' : δ < 3) :
    IntegrableOn (signedResponseDensity δ) (Ioi (1 : ℝ)) := by
  rw [signedResponseDensity_split]
  exact ((integrableOn_heightDensity hδ hδ').const_mul _).sub
    ((integrableOn_heightDensity_mul_id hδ hδ').const_mul _)

theorem integral_signedResponseDensity_eq_zero {δ : ℝ} (hδ : 2 < δ)
    (hsel : IsSelectedExponent δ hδ) : ∫ x in Ioi (1 : ℝ), signedResponseDensity δ x = 0 := by
  have hδ' : δ < 3 := hsel.1
  have hMass : 0 < heightMass δ := heightDensity_mass_pos hδ hδ'
  have hMean := heightMean_eq_of_selected hδ hsel
  rw [integral_heightMeasure hδ hδ' (fun x => x)] at hMean
  change (∫ x in Ioi (1 : ℝ), heightDensity δ x * x) / heightMass δ = _ at hMean
  have hPivot : Manuscript.S04.Lemma01GainArithmetic.profileMean (2 * δ - 1) =
      4 * qOfDelta δ / 3 := by
    unfold Manuscript.S04.Lemma01GainArithmetic.profileMean qOfDelta
    rw [show 2 * δ - 1 - 1 = 2 * (δ - 1) by ring]
    field_simp [show δ - 1 ≠ 0 by linarith]
  rw [hPivot] at hMean
  have hMoment := (div_eq_iff hMass.ne').mp hMean
  rw [signedResponseDensity_split,
    integral_sub ((integrableOn_heightDensity hδ hδ').const_mul _)
      ((integrableOn_heightDensity_mul_id hδ hδ').const_mul _), integral_const_mul,
    integral_const_mul, hMoment]
  change (4 * qOfDelta δ) * heightMass δ - 3 * ((4 * qOfDelta δ / 3) * heightMass δ) = 0
  ring

theorem heightResponse_nonpos {δ : ℝ} (hδ : 2 < δ) (hsel : IsSelectedExponent δ hδ) (v : ℝ) :
    heightResponse δ hδ v ≤ 0 := by
  have hδ' : δ < 3 := hsel.1
  let x₀ := 4 * qOfDelta δ / 3
  let b := fun x => responseModulation δ hδ (Real.exp (-responseRate δ * v) * heightCoordinate δ x)
  let D := signedResponseDensity δ
  have hq : 1 < qOfDelta δ := by
    unfold qOfDelta
    exact (lt_div_iff₀ (show 0 < 2 * (δ - 1) by linarith)).mpr (by linarith)
  have hx₀ : 1 < x₀ := by dsimp only [x₀]; linarith
  have hbMono : MonotoneOn b (Ici (1 : ℝ)) := by
    intro a ha c hc hac
    have hScale : 0 ≤ Real.exp (-responseRate δ * v) := Real.exp_nonneg _
    exact monotoneOn_responseModulation δ hδ
      (mul_nonneg hScale (heightCoordinate_nonneg hδ ha))
      (mul_nonneg hScale (heightCoordinate_nonneg hδ hc))
      (mul_le_mul_of_nonneg_left
        ((strictMonoOn_heightCoordinate hδ).monotoneOn ha hc hac) hScale)
  have hD : IntegrableOn D (Ioi (1 : ℝ)) := integrableOn_signedResponseDensity hδ hδ'
  have hDb : IntegrableOn (fun x => D x * b x) (Ioi (1 : ℝ)) := by
    have hCont : Continuous b := (continuous_responseModulation δ hδ).comp
      (continuous_const.mul (continuous_heightCoordinate hδ))
    refine Integrable.mono (hD.norm.mul_const (δ - 1))
      (hD.aestronglyMeasurable.mul hCont.aestronglyMeasurable) ?_
    filter_upwards with x
    rw [norm_mul, Real.norm_eq_abs (b x), abs_of_nonneg (responseModulation_nonneg δ hδ _)]
    exact (mul_le_mul_of_nonneg_left (responseModulation_le_delta_sub_one δ hδ _) (norm_nonneg _)).trans
      (le_abs_self _)
  have hCenter : ∫ x in Ioi (1 : ℝ), D x * (b x - b x₀) =
      ∫ x in Ioi (1 : ℝ), D x * b x := by
    simp only [mul_sub, integral_sub hDb (hD.mul_const _), integral_mul_const,
      show (∫ x in Ioi (1 : ℝ), D x) = 0 from integral_signedResponseDensity_eq_zero hδ hsel,
      zero_mul, sub_zero]
  have hNonpos : (∫ x in Ioi (1 : ℝ), D x * (b x - b x₀)) ≤ 0 := by
    apply integral_nonpos_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    change D x * (b x - b x₀) ≤ 0
    have hx' : 1 < x := hx
    have hDensity : 0 ≤ heightDensity δ x := (heightDensity_pos hδ hx').le
    change signedResponseDensity δ x * (b x - b x₀) ≤ 0
    rw [signedResponseDensity_eq_heightDensity]
    rcases le_total x x₀ with h | h
    · have hDiff : 0 ≤ 4 * qOfDelta δ - 3 * x := by dsimp only [x₀] at h; linarith
      exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hDiff hDensity)
        (sub_nonpos.mpr (hbMono hx'.le hx₀.le h))
    · have hDiff : 4 * qOfDelta δ - 3 * x ≤ 0 := by dsimp only [x₀] at h; linarith
      exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hDiff hDensity)
        (sub_nonneg.mpr (hbMono hx₀.le hx'.le h))
  rw [hCenter] at hNonpos
  have hj : 0 < ∫ y : ℝ, momentIntegrand δ hδ 4 y :=
    integral_inv_profile_pow_pos δ hδ 4 (by norm_num; linarith)
  unfold heightResponse
  exact mul_nonpos_of_nonneg_of_nonpos (div_nonneg (by norm_num) hj.le) hNonpos

theorem signedResponse_nonpos {δ : ℝ} (hδ : 2 < δ) (hsel : IsSelectedExponent δ hδ) (v : ℝ) :
    signedResponse δ hδ v ≤ 0 := by
  rw [signedResponse_eq_heightResponse]
  exact heightResponse_nonpos hδ hsel v

end Similarity
end DropFormation
