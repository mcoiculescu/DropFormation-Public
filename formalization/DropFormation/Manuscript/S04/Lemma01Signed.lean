import DropFormation.Manuscript.S04.Lemma01Decay
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# The signed response kernel of Lemma 4.1

Differentiation of the inverse profile gives the signed-label integrand.
Its symmetry and the monotone height-coordinate change of variables give
the height-kernel representation used for the covariance and tail bounds.
-/

namespace DropFormation
namespace Similarity

open Filter MeasureTheory Set
open scoped Topology

theorem one_lt_profile_of_pos (δ : ℝ) (hδ : 2 < δ) {y : ℝ} (hy : 0 < y) :
    1 < profile δ hδ y := by
  rcases eq_or_lt_of_le (one_le_profile δ hδ y) with he | hl
  · have h := heightCoordinate_profile δ hδ y
    rw [← he, heightCoordinate_one, abs_of_pos hy] at h
    linarith
  · exact hl

theorem hasDerivAt_profile_of_pos (δ : ℝ) (hδ : 2 < δ) {y : ℝ} (hy : 0 < y) :
    let x := profile δ hδ y
    HasDerivAt (profile δ hδ) ((x - 1) * (x + (2 * δ - 1)) / (δ * x * y)) y := by
  let x := profile δ hδ y
  let c : ℝ := 2 * δ - 1
  have hx : 1 < x := one_lt_profile_of_pos δ hδ hy
  have hc : 0 < x + c := by dsimp [c]; linarith
  have hx1 : 0 < x - 1 := sub_pos.mpr hx
  have hδpos : 0 < δ := by linarith
  have hz : heightCoordinate δ x = y := (heightCoordinate_profile δ hδ y).trans (abs_of_pos hy)
  have hZ := hasDerivAt_heightCoordinate (one_lt_two.trans hδ) hx
  have hDeriv : HasDerivAt (heightCoordinate δ) (δ * x * y / ((x - 1) * (x + c))) x := by
    rw [hz] at hZ
    have hval :
        y * (1 / (2 * (x - 1)) + c / (2 * (x + c))) =
          δ * x * y / ((x - 1) * (x + c)) := by
      field_simp [hx1.ne', hc.ne']
      dsimp [c]
      ring
    change HasDerivAt (heightCoordinate δ)
      (y * (1 / (2 * (x - 1)) + c / (2 * (x + c)))) x at hZ
    rwa [hval] at hZ
  have hDpos : 0 < δ * x * y / ((x - 1) * (x + c)) :=
    div_pos (mul_pos (mul_pos hδpos (zero_lt_one.trans hx)) hy) (mul_pos hx1 hc)
  have hInverse : ∀ᶠ v in 𝓝 y, heightCoordinate δ (profile δ hδ v) = v := by
    filter_upwards [lt_mem_nhds hy] with v hv
    exact (heightCoordinate_profile δ hδ v).trans (abs_of_pos hv)
  have h := HasDerivAt.of_local_left_inverse (continuous_profile δ hδ).continuousAt
    hDeriv hDpos.ne' hInverse
  simpa only [inv_div] using h

/-- The function \(\psi=f^{-3}-q_\infty f^{-4}\) in the signed variable. -/
noncomputable def responsePotential (δ : ℝ) (hδ : 2 < δ) (y : ℝ) : ℝ :=
  momentIntegrand δ hδ 3 y - qOfDelta δ * momentIntegrand δ hδ 4 y

/-- The integrand in the manuscript's signed-coordinate definition of \(k(v)\). -/
noncomputable def signedResponseIntegrand (δ : ℝ) (hδ : 2 < δ) (v y : ℝ) : ℝ :=
  y * deriv (responsePotential δ hδ) y *
    responseModulation δ hδ (Real.exp (-responseRate δ * v) * y)

/-- The response kernel in signed volume labels. -/
noncomputable def signedResponse (δ : ℝ) (hδ : 2 < δ) (v : ℝ) : ℝ :=
  (∫ y : ℝ, momentIntegrand δ hδ 4 y)⁻¹ * ∫ y : ℝ, signedResponseIntegrand δ hδ v y

private theorem responsePotential_even (δ : ℝ) (hδ : 2 < δ) :
    Function.Even (responsePotential δ hδ) := by
  intro y
  simp only [responsePotential, momentIntegrand, profile_even δ hδ y]

private theorem responseModulation_even (δ : ℝ) (hδ : 2 < δ) :
    Function.Even (responseModulation δ hδ) := by
  intro y
  simp only [responseModulation, profile_even δ hδ y]

theorem deriv_responsePotential_neg (δ : ℝ) (hδ : 2 < δ) (y : ℝ) :
    deriv (responsePotential δ hδ) (-y) = -deriv (responsePotential δ hδ) y := by
  have hEq : (fun x => responsePotential δ hδ (-x)) = responsePotential δ hδ :=
    funext (responsePotential_even δ hδ)
  have h := deriv_comp_neg (responsePotential δ hδ) y
  rw [hEq] at h
  linarith

private theorem signedResponseIntegrand_even (δ : ℝ) (hδ : 2 < δ) (v : ℝ) :
    Function.Even (signedResponseIntegrand δ hδ v) := by
  intro y
  simp only [signedResponseIntegrand, deriv_responsePotential_neg, mul_neg, neg_mul, neg_neg]
  rw [responseModulation_even]

private theorem integral_eq_twice_half_of_even {f : ℝ → ℝ} (hf : Function.Even f) :
    ∫ y : ℝ, f y = 2 * ∫ y in Ioi (0 : ℝ), f y := by
  have hAbs (y : ℝ) : f |y| = f y := by
    by_cases hy : 0 ≤ y
    · rw [abs_of_nonneg hy]
    · rw [abs_of_neg (lt_of_not_ge hy), hf]
  simpa only [hAbs] using (integral_comp_abs (f := f))

theorem heightCoordinate_pos_of_one_lt (δ : ℝ) (hδ : 2 < δ) {x : ℝ} (hx : 1 < x) :
    0 < heightCoordinate δ x := by
  rw [← heightCoordinate_one δ]
  exact strictMonoOn_heightCoordinate hδ self_mem_Ici hx.le hx

theorem image_heightCoordinate_Ioi (δ : ℝ) (hδ : 2 < δ) :
    heightCoordinate δ '' Ioi 1 = Ioi 0 := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact heightCoordinate_pos_of_one_lt δ hδ hx
  · intro hy
    have hy₀ : 0 < y := hy
    obtain ⟨x, hx, hxy⟩ := exists_heightCoordinate_eq hδ hy₀.le
    have hx' : 1 ≤ x := hx
    rcases eq_or_lt_of_le hx' with h | h
    · rw [← h, heightCoordinate_one] at hxy
      linarith
    · exact ⟨x, h, hxy⟩

private theorem profile_heightCoordinate (δ : ℝ) (hδ : 2 < δ) {x : ℝ} (hx : 1 ≤ x) :
    profile δ hδ (heightCoordinate δ x) = x :=
  (eq_profile_of_heightCoordinate_eq hδ hx (abs_of_nonneg (heightCoordinate_nonneg hδ hx)).symm).symm

private theorem differentiableAt_responsePotential_of_pos (δ : ℝ) (hδ : 2 < δ) {y : ℝ}
    (hy : 0 < y) : DifferentiableAt ℝ (responsePotential δ hδ) y := by
  have hf := (hasDerivAt_profile_of_pos δ hδ hy).differentiableAt
  have hf₀ : profile δ hδ y ≠ 0 := (zero_lt_one.trans_le (one_le_profile δ hδ y)).ne'
  unfold responsePotential momentIntegrand
  exact ((hf.pow 3).inv (pow_ne_zero 3 hf₀)).sub
    ((differentiableAt_const (qOfDelta δ)).mul ((hf.pow 4).inv (pow_ne_zero 4 hf₀)))

theorem deriv_responsePotential_heightCoordinate (δ : ℝ) (hδ : 2 < δ)
    {x : ℝ} (hx : 1 < x) :
    deriv (responsePotential δ hδ) (heightCoordinate δ x) * deriv (heightCoordinate δ) x =
      (4 * qOfDelta δ - 3 * x) * x ^ (-5 : ℝ) := by
  have hx₀ : 0 < x := zero_lt_one.trans hx
  let F := fun X : ℝ => X ^ (-3 : ℝ) - qOfDelta δ * X ^ (-4 : ℝ)
  have h₃ := Real.hasDerivAt_rpow_const (x := x) (p := -3) (Or.inl hx₀.ne')
  have h₄ := Real.hasDerivAt_rpow_const (x := x) (p := -4) (Or.inl hx₀.ne')
  simp only [show (-3 : ℝ) - 1 = -4 by norm_num] at h₃
  simp only [show (-4 : ℝ) - 1 = -5 by norm_num] at h₄
  have hF : HasDerivAt F ((4 * qOfDelta δ - 3 * x) * x ^ (-5 : ℝ)) x := by
    have h := h₃.sub (h₄.const_mul (qOfDelta δ))
    have hp : x ^ (-4 : ℝ) = x ^ (-5 : ℝ) * x := by
      rw [← Real.rpow_add_one hx₀.ne', show (-5 : ℝ) + 1 = -4 by norm_num]
    have hval : (-3 : ℝ) * x ^ (-4 : ℝ) - qOfDelta δ * ((-4 : ℝ) * x ^ (-5 : ℝ)) =
        (4 * qOfDelta δ - 3 * x) * x ^ (-5 : ℝ) := by rw [hp]; ring
    rwa [hval] at h
  have hlocal : (fun X => responsePotential δ hδ (heightCoordinate δ X)) =ᶠ[𝓝 x] F := by
    filter_upwards [lt_mem_nhds hx] with X hX
    dsimp only [responsePotential, F, momentIntegrand]
    rw [profile_heightCoordinate δ hδ hX.le,
      show (-3 : ℝ) = -(3 : ℝ) from rfl, show (-4 : ℝ) = -(4 : ℝ) from rfl,
      Real.rpow_neg (zero_lt_one.trans hX).le, Real.rpow_neg (zero_lt_one.trans hX).le]
    have hX3 : X ^ (3 : ℝ) = X ^ (3 : ℕ) := by
      simpa only [Nat.cast_ofNat] using Real.rpow_natCast X 3
    have hX4 : X ^ (4 : ℝ) = X ^ (4 : ℕ) := by
      simpa only [Nat.cast_ofNat] using Real.rpow_natCast X 4
    rw [hX3, hX4]
  have hs := (differentiableAt_responsePotential_of_pos δ hδ
    (heightCoordinate_pos_of_one_lt δ hδ hx)).hasDerivAt
  have hZ := (hasDerivAt_heightCoordinate (one_lt_two.trans hδ) hx).differentiableAt.hasDerivAt
  exact (hs.comp x hZ).unique (hF.congr_of_eventuallyEq hlocal)

theorem signedResponse_half_integral_eq_height (δ : ℝ) (hδ : 2 < δ) (v : ℝ) :
    (∫ y in Ioi (0 : ℝ), signedResponseIntegrand δ hδ v y) =
      ∫ x in Ioi (1 : ℝ), signedResponseDensity δ x *
        responseModulation δ hδ (Real.exp (-responseRate δ * v) * heightCoordinate δ x) := by
  rw [← image_heightCoordinate_Ioi δ hδ]
  have hD (x : ℝ) (hx : x ∈ Ioi (1 : ℝ)) :
      HasDerivWithinAt (heightCoordinate δ) (deriv (heightCoordinate δ) x) (Ioi 1) x :=
    (hasDerivAt_heightCoordinate (one_lt_two.trans hδ) hx).differentiableAt.hasDerivAt.hasDerivWithinAt
  have hm : MonotoneOn (heightCoordinate δ) (Ioi 1) :=
    ((strictMonoOn_heightCoordinate hδ).mono Ioi_subset_Ici_self).monotoneOn
  rw [integral_image_eq_integral_deriv_smul_of_monotoneOn measurableSet_Ioi hD hm]
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
  simp only [smul_eq_mul, signedResponseIntegrand, signedResponseDensity]
  calc
    _ = heightCoordinate δ x *
        (deriv (responsePotential δ hδ) (heightCoordinate δ x) * deriv (heightCoordinate δ) x) *
        responseModulation δ hδ (Real.exp (-responseRate δ * v) * heightCoordinate δ x) := by ring
    _ = _ := by rw [deriv_responsePotential_heightCoordinate δ hδ hx]; ring

theorem signedResponse_eq_heightResponse (δ : ℝ) (hδ : 2 < δ) (v : ℝ) :
    signedResponse δ hδ v = heightResponse δ hδ v := by
  unfold signedResponse heightResponse
  rw [integral_eq_twice_half_of_even (signedResponseIntegrand_even δ hδ v),
    signedResponse_half_integral_eq_height]
  ring

theorem exists_weighted_signedResponseGain_lt_one {δ : ℝ} (hδ : 2 < δ) (hδ' : δ < 3)
    (hgain : weightedResponseGain (signedResponse δ hδ) 0 < 1) :
    ∃ μ : ℝ, 0 < μ ∧ μ ≤ 1 / 100 ∧ weightedResponseGain (signedResponse δ hδ) μ < 1 := by
  rw [funext (signedResponse_eq_heightResponse δ hδ)] at hgain ⊢
  exact exists_weighted_heightResponseGain_lt_one hδ hδ' hgain

end Similarity
end DropFormation
