import DropFormation.Manuscript.AppF.Prop01ProfileJets
import DropFormation.Manuscript.S04.Prop02Volterra
import DropFormation.Manuscript.S06.Prop01Tension
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
The profile factors in the signed part of the derivative hierarchy. In the
reciprocal height variable z = 1/f, the operator Λ∂Λ is −z Q(z)∂z for a
polynomial Q. Differentiating a factor of the form Λ zᵐ R(z) preserves the
reciprocal power zᵐ after multiplication by the corresponding power of Λ.
-/

noncomputable section

namespace DropFormation.Manuscript.S08.BootstrapSignedProfileJets

open Filter Set Similarity
open scoped BigOperators Topology
open S04
open S06.Prop01Tension (labelBracket)

/-- The signed profile drift in the tension contribution to the label law. -/
def drift (δ : ℝ) (hδ : 2 < δ) (x : ℝ) : ℝ :=
  x * (1 + responseModulation δ hδ x)

private def reciprocalHeight (δ : ℝ) (hδ : 2 < δ) (x : ℝ) : ℝ := (profile δ hδ x)⁻¹

private def profileLaw (δ z : ℝ) : ℝ := (1 - z) * (1 + (2 * δ - 1) * z) / δ

private def driftFactor (δ z : ℝ) : ℝ := 1 + (δ - 1) * (1 - z) / (1 + (2 * δ - 1) * z)

private def inverseFactor (δ z : ℝ) : ℝ := δ / ((1 - z) * (1 + (2 * δ - 1) * z))

private def eulerCoefficient (Q : ℝ → ℝ) (m : ℕ) (R : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0 => R
  | k + 1 => fun z =>
      (1 - (k : ℝ)) * eulerCoefficient Q m R k z -
        Q z * ((m : ℝ) * eulerCoefficient Q m R k z + z * deriv (eulerCoefficient Q m R k) z)

private theorem analyticAt_profileLaw (δ z : ℝ) : AnalyticAt ℝ (profileLaw δ) z := by
  unfold profileLaw
  exact ((analyticAt_const.sub analyticAt_id).mul
    (analyticAt_const.add (analyticAt_const.mul analyticAt_id))).div_const

private theorem analyticAt_reciprocalHeight (δ : ℝ) (hδ : 2 < δ) (x : ℝ) :
    AnalyticAt ℝ (reciprocalHeight δ hδ) x :=
  (analyticAt_profile δ hδ x).inv (zero_lt_one.trans_le (one_le_profile δ hδ x)).ne'

private theorem reciprocal_euler (δ : ℝ) (hδ : 2 < δ) (x : ℝ) :
    x * deriv (reciprocalHeight δ hδ) x =
      -(reciprocalHeight δ hδ x * profileLaw δ (reciprocalHeight δ hδ x)) := by
  let f := profile δ hδ
  have hf : f x ≠ 0 := (zero_lt_one.trans_le (one_le_profile δ hδ x)).ne'
  have hδ₀ : δ ≠ 0 := by linarith
  have hInv : HasDerivAt (reciprocalHeight δ hδ) (-deriv f x / f x ^ 2) x :=
    ((analyticAt_profile δ hδ x).differentiableAt.hasDerivAt).inv hf
  rw [hInv.deriv, show x * (-deriv f x / f x ^ 2) = -(x * deriv f x) / f x ^ 2 by ring]
  have he : x * deriv f x = (f x - 1) * (f x + (2 * δ - 1)) / (δ * f x) :=
    profile_deriv_mul_label δ hδ x
  rw [he]
  change -((f x - 1) * (f x + (2 * δ - 1)) / (δ * f x)) / f x ^ 2 =
    -((f x)⁻¹ * profileLaw δ (f x)⁻¹)
  unfold profileLaw
  field_simp [hf, hδ₀]

private theorem analyticAt_coefficient {Q R : ℝ → ℝ} {z : ℝ}
    (hQ : AnalyticAt ℝ Q z) (hR : AnalyticAt ℝ R z) (m k : ℕ) :
    AnalyticAt ℝ (eulerCoefficient Q m R k) z := by
  induction k with
  | zero => exact hR
  | succ k ih =>
    change AnalyticAt ℝ (fun w => (1 - (k : ℝ)) * eulerCoefficient Q m R k w -
      Q w * ((m : ℝ) * eulerCoefficient Q m R k w + w * deriv (eulerCoefficient Q m R k) w)) z
    exact (analyticAt_const.mul ih).sub (hQ.mul
      ((analyticAt_const.mul ih).add (analyticAt_id.mul ih.deriv)))

private theorem mul_natCast_pow_pred (k : ℕ) (x : ℝ) :
    x * ((k : ℝ) * x ^ (k - 1)) = (k : ℝ) * x ^ k := by
  cases k with
  | zero => simp
  | succ k =>
    rw [Nat.succ_sub_one, pow_succ]
    ring

private theorem scale_div_derivative {G : ℝ → ℝ} {x d : ℝ} (hx : x ≠ 0)
    (hG : HasDerivAt G d x) (k : ℕ) :
    x ^ (k + 1) * deriv (fun t => G t / t ^ k) x = x * d - (k : ℝ) * G x := by
  rw [(hG.fun_div (hasDerivAt_pow k x) (pow_ne_zero k hx)).deriv]
  have hNum : x * (d * x ^ k - G x * ((k : ℝ) * x ^ (k - 1))) =
      x ^ k * (x * d - (k : ℝ) * G x) := by
    calc
      _ = x ^ k * (x * d) - G x * (x * ((k : ℝ) * x ^ (k - 1))) := by ring
      _ = _ := by rw [mul_natCast_pow_pred]; ring
  calc
    _ = (x * (d * x ^ k - G x * ((k : ℝ) * x ^ (k - 1)))) / x ^ k := by
      rw [pow_succ' x k, pow_two (x ^ k)]
      field_simp [pow_ne_zero k hx, hx]
    _ = _ := by rw [hNum, mul_comm (x ^ k), mul_div_cancel_right₀ _ (pow_ne_zero k hx)]

private theorem weightedEulerJets {Q R z : ℝ → ℝ} {Ω : Set ℝ} (hΩ : IsOpen Ω)
    (hQ : ∀ u ∈ Ω, AnalyticAt ℝ Q u) (hR : ∀ u ∈ Ω, AnalyticAt ℝ R u)
    (hz : ∀ x, AnalyticAt ℝ z x) (hEuler : ∀ x, x * deriv z x = -(z x * Q (z x)))
    (m k : ℕ) :
    ∀ x, x ≠ 0 → z x ∈ Ω →
      x ^ k * iteratedDeriv k (fun t => t * z t ^ m * R (z t)) x =
        x * z x ^ m * eulerCoefficient Q m R k (z x) := by
  let f := fun t => t * z t ^ m * R (z t)
  change ∀ x, x ≠ 0 → z x ∈ Ω → x ^ k * iteratedDeriv k f x =
    x * z x ^ m * eulerCoefficient Q m R k (z x)
  induction k with
  | zero => intro x _ _; simp [f, eulerCoefficient]
  | succ k ih =>
    intro x hx hzx
    let Rk := eulerCoefficient Q m R k
    let G := fun t => t * z t ^ m * Rk (z t)
    have hRk := analyticAt_coefficient (hQ (z x) hzx) (hR (z x) hzx) m k
    have hNear : ∀ᶠ t in 𝓝 x, z t ∈ Ω := (hz x).continuousAt.eventually_mem (hΩ.mem_nhds hzx)
    have hEq : iteratedDeriv k f =ᶠ[𝓝 x] (fun t => G t / t ^ k) := by
      filter_upwards [hNear, eventually_ne_nhds hx] with t ht ht₀
      apply (eq_div_iff (pow_ne_zero k ht₀)).mpr
      rw [mul_comm]
      exact ih t ht₀ ht
    have hdZ : HasDerivAt z (deriv z x) x := (hz x).differentiableAt.hasDerivAt
    have hdR : HasDerivAt (fun t => Rk (z t)) (deriv Rk (z x) * deriv z x) x :=
      hRk.differentiableAt.hasDerivAt.comp x hdZ
    have hdG : HasDerivAt G
        ((1 * z x ^ m + x * ((m : ℝ) * z x ^ (m - 1) * deriv z x)) * Rk (z x) +
          x * z x ^ m * (deriv Rk (z x) * deriv z x)) x :=
      ((hasDerivAt_id x).mul (hdZ.pow m)).mul hdR
    rw [iteratedDeriv_succ, hEq.deriv_eq, scale_div_derivative hx hdG k]
    change _ = x * z x ^ m * ((1 - (k : ℝ)) * Rk (z x) -
      Q (z x) * ((m : ℝ) * Rk (z x) + z x * deriv Rk (z x)))
    calc
      _ = x * z x ^ m * ((1 - (k : ℝ)) * Rk (z x)) +
          x * ((m : ℝ) * z x ^ (m - 1) * Rk (z x) + z x ^ m * deriv Rk (z x)) *
            (x * deriv z x) := by dsimp only [G]; ring
      _ = _ := by
        rw [hEuler]
        have hp := mul_natCast_pow_pred m (z x)
        calc
          _ = x * z x ^ m * ((1 - (k : ℝ)) * Rk (z x)) -
              x * Q (z x) * ((z x * ((m : ℝ) * z x ^ (m - 1))) * Rk (z x) +
                z x * z x ^ m * deriv Rk (z x)) := by ring
          _ = _ := by rw [hp]; ring

private theorem exists_coefficient_bound {Q R : ℝ → ℝ} {K Ω : Set ℝ}
    (hK : IsCompact K) (hKΩ : K ⊆ Ω) (hQ : ∀ z ∈ Ω, AnalyticAt ℝ Q z)
    (hR : ∀ z ∈ Ω, AnalyticAt ℝ R z) (m k : ℕ) :
    ∃ C > 0, ∀ z ∈ K, |eulerCoefficient Q m R k z| ≤ C := by
  have hC : ContinuousOn (fun z => |eulerCoefficient Q m R k z|) K := by
    intro z hz
    exact (analyticAt_coefficient (hQ z (hKΩ hz)) (hR z (hKΩ hz)) m k).continuousAt.abs.continuousWithinAt
  obtain ⟨C, hCsup⟩ := hK.bddAbove_image hC
  refine ⟨max 1 C, zero_lt_one.trans_le (le_max_left _ _), ?_⟩
  intro z hz
  exact (hCsup (mem_image_of_mem _ hz)).trans (le_max_right _ _)

private theorem one_add_mul_pos {δ z : ℝ} (hδ : 2 < δ) (hz : -(2 * δ - 1)⁻¹ < z) :
    0 < 1 + (2 * δ - 1) * z := by
  have hC : 0 < 2 * δ - 1 := by linarith
  have h := mul_lt_mul_of_pos_left hz hC
  rw [mul_neg, mul_inv_cancel₀ hC.ne'] at h
  linarith only [h]

private theorem analyticAt_driftFactor {δ z : ℝ} (hδ : 2 < δ) (hz : z ∈ Ioi (-(2 * δ - 1)⁻¹)) :
    AnalyticAt ℝ (driftFactor δ) z := by
  have hden := (one_add_mul_pos hδ hz).ne'
  unfold driftFactor
  exact analyticAt_const.add ((analyticAt_const.mul (analyticAt_const.sub analyticAt_id)).div
    (analyticAt_const.add (analyticAt_const.mul analyticAt_id)) hden)

private theorem analyticAt_inverseFactor {δ z : ℝ} (hδ : 2 < δ)
    (hz : z ∈ Ioo (-(2 * δ - 1)⁻¹) 1) :
    AnalyticAt ℝ (inverseFactor δ) z := by
  have hden := mul_ne_zero (sub_pos.mpr hz.2).ne' (one_add_mul_pos hδ hz.1).ne'
  unfold inverseFactor
  exact analyticAt_const.div ((analyticAt_const.sub analyticAt_id).mul
    (analyticAt_const.add (analyticAt_const.mul analyticAt_id))) hden

private theorem reciprocal_mem_unit (δ : ℝ) (hδ : 2 < δ) (x : ℝ) :
    reciprocalHeight δ hδ x ∈ Icc (0 : ℝ) 1 := by
  have hf := one_le_profile δ hδ x
  exact ⟨inv_nonneg.mpr (zero_le_one.trans hf),
    (inv_le_one₀ (zero_lt_one.trans_le hf)).2 hf⟩

private theorem reciprocalDomain_lt_zero {δ : ℝ} (hδ : 2 < δ) : -(2 * δ - 1)⁻¹ < 0 :=
  neg_neg_of_pos (inv_pos.mpr (by linarith))

private theorem drift_eq_reciprocal (δ : ℝ) (hδ : 2 < δ) :
    drift δ hδ = fun x => x * reciprocalHeight δ hδ x ^ (0 : ℕ) *
      driftFactor δ (reciprocalHeight δ hδ x) := by
  funext x
  let F := profile δ hδ x
  have hF : 0 < F := zero_lt_one.trans_le (one_le_profile δ hδ x)
  have hc : 0 < 2 * δ - 1 := by linarith
  have hFc : 0 < F + (2 * δ - 1) := add_pos hF hc
  have hInv : 0 < 1 + (2 * δ - 1) * F⁻¹ := by positivity
  change x * (1 + (δ - 1) * (F - 1) / (F + (2 * δ - 1))) =
    x * (F⁻¹) ^ (0 : ℕ) * (1 + (δ - 1) * (1 - F⁻¹) / (1 + (2 * δ - 1) * F⁻¹))
  rw [pow_zero, mul_one]
  field_simp [hF.ne', hFc.ne', hInv.ne']

private theorem one_lt_profile_of_label_ne_zero {δ x : ℝ} (hδ : 2 < δ) (hx : x ≠ 0) :
    1 < profile δ hδ x := by
  refine lt_of_le_of_ne (one_le_profile δ hδ x) ?_
  intro h
  have heq := heightCoordinate_profile δ hδ x
  rw [← h, heightCoordinate_one] at heq
  exact hx (abs_eq_zero.mp heq.symm)

private theorem profile_le_of_abs_le {δ u v : ℝ} (hδ : 2 < δ) (h : |u| ≤ |v|) :
    profile δ hδ u ≤ profile δ hδ v := by
  by_contra! hgt
  have hC := strictMonoOn_heightCoordinate hδ (one_le_profile δ hδ v)
    (one_le_profile δ hδ u) hgt
  rw [heightCoordinate_profile, heightCoordinate_profile] at hC
  exact hC.not_ge h

private theorem inverse_denominator_eq_reciprocal {δ x : ℝ} (hδ : 2 < δ) (hx : x ≠ 0) :
    (profile δ hδ x * deriv (profile δ hδ) x)⁻¹ =
      x * reciprocalHeight δ hδ x ^ (2 : ℕ) *
        inverseFactor δ (reciprocalHeight δ hδ x) := by
  let F := profile δ hδ x
  have hF : 0 < F := zero_lt_one.trans (one_lt_profile_of_label_ne_zero hδ hx)
  have hFm : 0 < F - 1 := sub_pos.mpr (one_lt_profile_of_label_ne_zero hδ hx)
  have hc : 0 < 2 * δ - 1 := by linarith
  have hFc : 0 < F + (2 * δ - 1) := add_pos hF hc
  have hδ₀ : 0 < δ := by linarith
  have hInv₁ : 0 < 1 - F⁻¹ := sub_pos.mpr ((inv_lt_one₀ hF).2 (one_lt_profile_of_label_ne_zero hδ hx))
  have hInv₂ : 0 < 1 + (2 * δ - 1) * F⁻¹ := by positivity
  have hDen : F * deriv (profile δ hδ) x = (F - 1) * (F + (2 * δ - 1)) / (δ * x) := by
    have hExact : x * deriv (profile δ hδ) x = (F - 1) * (F + (2 * δ - 1)) / (δ * F) :=
      profile_deriv_mul_label δ hδ x
    calc
      _ = F * (x * deriv (profile δ hδ) x) / x := by field_simp [hx]
      _ = _ := by rw [hExact]; field_simp [hx, hF.ne', hδ₀.ne']
  change (F * deriv (profile δ hδ) x)⁻¹ =
    x * (F⁻¹) ^ (2 : ℕ) * (δ / ((1 - F⁻¹) * (1 + (2 * δ - 1) * F⁻¹)))
  rw [hDen]
  field_simp [hx, hF.ne', hFm.ne', hFc.ne', hδ₀.ne', hInv₁.ne', hInv₂.ne']

private theorem reciprocal_mem_cut {δ r x : ℝ} (hδ : 2 < δ) (hr : 0 < r)
    (hx : r ≤ |x|) :
    reciprocalHeight δ hδ x ∈ Icc (0 : ℝ) (reciprocalHeight δ hδ r) := by
  have hf := one_le_profile δ hδ x
  have hg := one_le_profile δ hδ r
  have hMono : profile δ hδ r ≤ profile δ hδ x :=
    profile_le_of_abs_le hδ (by simpa only [abs_of_pos hr] using hx)
  exact ⟨(reciprocal_mem_unit δ hδ x).1,
    (inv_le_inv₀ (zero_lt_one.trans_le hf) (zero_lt_one.trans_le hg)).2 hMono⟩

private theorem reciprocal_cut_subset {δ r : ℝ} (hδ : 2 < δ) (hr : 0 < r) :
    Icc (0 : ℝ) (reciprocalHeight δ hδ r) ⊆ Ioo (-(2 * δ - 1)⁻¹) 1 := by
  have hR := one_lt_profile_of_label_ne_zero hδ hr.ne'
  have hInv : reciprocalHeight δ hδ r < 1 := (inv_lt_one₀ (zero_lt_one.trans hR)).2 hR
  exact fun _ hz => ⟨(reciprocalDomain_lt_zero hδ).trans_le hz.1, hz.2.trans_lt hInv⟩

/-- The derivative of the signed drift used in the logarithmic slope law. -/
theorem drift_deriv_eq (δ : ℝ) (hδ : 2 < δ) (x : ℝ) :
    deriv (drift δ hδ) x =
      1 + (δ - 1) * (profile δ hδ x - 1) * (profile δ hδ x + 2) /
        (profile δ hδ x * (profile δ hδ x + (2 * δ - 1))) := by
  let F := profile δ hδ x
  have hF : 0 < F := zero_lt_one.trans_le (one_le_profile δ hδ x)
  have hFc : 0 < F + (2 * δ - 1) := by linarith
  have hMod := (Prop02Volterra.responseModulation_analyticAt δ hδ x).differentiableAt.hasDerivAt
  have hD := (hasDerivAt_id x).fun_mul (hMod.const_add 1)
  have hEq : deriv (drift δ hδ) x =
      1 + responseModulation δ hδ x + x * deriv (responseModulation δ hδ) x := by
    change deriv (fun y => y * (1 + responseModulation δ hδ y)) x = _
    simpa only [id_eq, one_mul] using hD.deriv
  rw [hEq, Prop02Volterra.mul_deriv_responseModulation]
  change 1 + (δ - 1) * (F - 1) / (F + (2 * δ - 1)) +
      2 * ((δ - 1) * (F - 1) / (F + (2 * δ - 1))) / F =
    1 + (δ - 1) * (F - 1) * (F + 2) / (F * (F + (2 * δ - 1)))
  field_simp [hF.ne', hFc.ne']
  ring

/-- The signed drift slope lies between one and the selected exponent. -/
theorem drift_deriv_mem_Icc (δ : ℝ) (hδ : 2 < δ) (x : ℝ) :
    deriv (drift δ hδ) x ∈ Icc (1 : ℝ) δ := by
  let F := profile δ hδ x
  have hf : 1 ≤ F := one_le_profile δ hδ x
  have hF : 0 < F := zero_lt_one.trans_le hf
  have hFc : 0 < F + (2 * δ - 1) := by linarith
  have hδ₁ : 0 ≤ δ - 1 := by linarith
  have hRatio : (F - 1) * (F + 2) / (F * (F + (2 * δ - 1))) ≤ 1 := by
    apply (div_le_iff₀ (mul_pos hF hFc)).2
    nlinarith only [mul_nonneg (show 0 ≤ 2 * δ - 2 by linarith) hF.le]
  rw [drift_deriv_eq]
  change 1 + (δ - 1) * (F - 1) * (F + 2) / (F * (F + (2 * δ - 1))) ∈ Icc (1 : ℝ) δ
  rw [mul_assoc (δ - 1), mul_div_assoc]
  constructor
  · exact le_add_of_nonneg_right (mul_nonneg hδ₁ (div_nonneg
      (mul_nonneg (sub_nonneg.mpr hf) (by positivity)) (mul_nonneg hF.le hFc.le)))
  · linarith only [mul_le_of_le_one_right hδ₁ hRatio]

/-- Convert a jet in a fixed affine frame to the corresponding ordinary jet. -/
theorem iteratedDeriv_const_mul_affine (k : ℕ) (G : ℝ → ℝ) (A Λ h : ℝ) (hh : h ≠ 0) :
    iteratedDeriv k (fun y => A * G (Λ + h * y)) 0 =
      A * (h ^ k * iteratedDeriv k G Λ) := by
  let F : ℝ → ℝ := fun x => G (Λ + x)
  let e : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.smulLeft (Units.mk0 h hh)
  have he (x : ℝ) : e x = h * x := by
    simp only [e, ContinuousLinearEquiv.smulLeft_apply_apply, Units.smul_def,
      Units.val_mk0, smul_eq_mul]
  have hcomp : iteratedFDeriv ℝ k (F ∘ e) 0 =
      (iteratedFDeriv ℝ k F (e 0)).compContinuousLinearMap (fun _ => e.toContinuousLinearMap) := by
    simpa only [preimage_univ, iteratedFDerivWithin_univ] using
      e.iteratedFDerivWithin_comp_right F (s := univ) uniqueDiffOn_univ (x := 0) (mem_univ _) k
  have hscale : iteratedDeriv k (F ∘ e) 0 = h ^ k * iteratedDeriv k F 0 := by
    calc
      _ = (iteratedFDeriv ℝ k F (e 0)) (fun _ : Fin k => h) := by
        rw [iteratedDeriv_eq_iteratedFDeriv, hcomp, ContinuousMultilinearMap.compContinuousLinearMap_apply]
        congr 1
        funext i
        change e 1 = h
        rw [he, mul_one]
      _ = _ := by
        rw [e.map_zero, iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod]
        simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hshift : iteratedDeriv k F 0 = iteratedDeriv k G Λ := by
    change iteratedDeriv k (fun y => G (Λ + y)) 0 = _
    simp only [iteratedDeriv_comp_const_add, add_zero]
  have hfun : (fun y => A * G (Λ + h * y)) = fun y => A * (F ∘ e) y := by
    funext y
    simp only [Function.comp_apply, F, he]
  rw [hfun, iteratedDeriv_const_mul_field, hscale, hshift]

/-- On the cut, conversion from label powers to bracket powers has a uniform cost. -/
theorem labelBracket_le_inv_cut_mul_abs {Λc Λ : ℝ} (hc : 0 < Λc) (hΛ : Λc ≤ |Λ|) :
    labelBracket Λ ≤ (1 + Λc⁻¹) * |Λ| := by
  have hcut : 1 ≤ Λc⁻¹ * |Λ| := calc
    1 = Λc⁻¹ * Λc := (inv_mul_cancel₀ hc.ne').symm
    _ ≤ _ := mul_le_mul_of_nonneg_left hΛ (inv_nonneg.mpr hc.le)
  unfold labelBracket
  calc
    _ ≤ 1 + |Λ| := by
      apply (Real.sqrt_le_left (by positivity)).2
      rw [add_sq, sq_abs]
      linarith only [abs_nonneg Λ]
    _ ≤ (1 + Λc⁻¹) * |Λ| := by rw [add_mul, one_mul]; linarith only [hcut]

/-- Bound the affine jet by a jet weighted with powers of the signed label. -/
theorem abs_iteratedDeriv_scaled_le (k : ℕ) {G : ℝ → ℝ} {A B Λc Λ : ℝ}
    (hc : 0 < Λc) (hΛ : Λc ≤ |Λ|)
    (hB : |A| * (|Λ| ^ k * |iteratedDeriv k G Λ|) ≤ B) :
    |iteratedDeriv k (fun y => A * G (Λ + labelBracket Λ * y)) 0| ≤
      (1 + Λc⁻¹) ^ k * B := by
  have hh : 0 < labelBracket Λ := Real.sqrt_pos.2 (by positivity)
  have hK : 0 ≤ 1 + Λc⁻¹ := add_nonneg zero_le_one (inv_nonneg.mpr hc.le)
  have hp : labelBracket Λ ^ k ≤ ((1 + Λc⁻¹) * |Λ|) ^ k :=
    pow_le_pow_left₀ hh.le (labelBracket_le_inv_cut_mul_abs hc hΛ) _
  rw [iteratedDeriv_const_mul_affine k G A Λ (labelBracket Λ) hh.ne', abs_mul,
    abs_mul, abs_pow, abs_of_nonneg hh.le]
  calc
    _ ≤ |A| * (((1 + Λc⁻¹) * |Λ|) ^ k * |iteratedDeriv k G Λ|) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hp (abs_nonneg _)) (abs_nonneg _)
    _ = (1 + Λc⁻¹) ^ k * (|A| * (|Λ| ^ k * |iteratedDeriv k G Λ|)) := by
      rw [mul_pow]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hB (pow_nonneg hK _)

private theorem bracket_pos (x : ℝ) : 0 < labelBracket x := Real.sqrt_pos.2 (by positivity)

private theorem abs_le_bracket (x : ℝ) : |x| ≤ labelBracket x := by
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs]
  linarith

private theorem one_le_bracket (x : ℝ) : 1 ≤ labelBracket x := by
  apply Real.le_sqrt_of_sq_le
  nlinarith [sq_nonneg x]

private theorem bracket_le_one_add_abs (x : ℝ) : labelBracket x ≤ 1 + |x| := by
  apply (Real.sqrt_le_left (by positivity)).2
  rw [add_sq, sq_abs]
  linarith only [abs_nonneg x]

private theorem uniform_order_four {X : Type*} (S : Set X) (G : ℕ → X → ℝ)
    (hG : ∀ k : ℕ, ∃ C > 0, ∀ x ∈ S, G k x ≤ C) :
    ∃ C > 0, ∀ x ∈ S, ∀ k ≤ 4, G k x ≤ C := by
  classical
  choose C hCpos hC using hG
  let B := ∑ j ∈ Finset.range 5, C j
  have hCB {k : ℕ} (hk : k ≤ 4) : C k ≤ B :=
    Finset.single_le_sum (fun j _ => (hCpos j).le) (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
  refine ⟨B, (hCpos 0).trans_le (hCB (by norm_num)), ?_⟩
  exact fun x hx k hk => (hC k x hx).trans (hCB hk)

private theorem weighted_drift_bound_order (δ : ℝ) (hδ : 2 < δ) (k : ℕ) :
    ∃ C > 0, ∀ x : ℝ, labelBracket x ^ k * |iteratedDeriv k (drift δ hδ) x| / labelBracket x ≤ C := by
  let z := reciprocalHeight δ hδ
  let Ω := Ioi (-(2 * δ - 1)⁻¹)
  let R := eulerCoefficient (profileLaw δ) 0 (driftFactor δ) k
  have hΩ : IsOpen Ω := isOpen_Ioi
  have hUnit : Icc (0 : ℝ) 1 ⊆ Ω :=
    fun _ hx => (reciprocalDomain_lt_zero hδ).trans_le hx.1
  have hQ (u : ℝ) (_hu : u ∈ Ω) : AnalyticAt ℝ (profileLaw δ) u := analyticAt_profileLaw δ u
  have hR (u : ℝ) (hu : u ∈ Ω) : AnalyticAt ℝ (driftFactor δ) u := analyticAt_driftFactor hδ hu
  obtain ⟨M, hM, hMbound⟩ := exists_coefficient_bound isCompact_Icc hUnit hQ hR 0 k
  have hSmooth : ContDiff ℝ k (drift δ hδ) := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    exact (analyticAt_id.mul (analyticAt_const.add
      (Prop02Volterra.responseModulation_analyticAt δ hδ x))).contDiffAt
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := -1) (b := 1)).bddAbove_image
    ((hSmooth.continuous_iteratedDeriv' k).abs.continuousOn)
  let B := max M C
  have hB : 0 < B := hM.trans_le (le_max_left _ _)
  refine ⟨(2 : ℝ) ^ k * B, mul_pos (by positivity) hB, ?_⟩
  intro x
  apply (div_le_iff₀ (bracket_pos x)).mpr
  by_cases hx : |x| ≤ 1
  · have hNear : |iteratedDeriv k (drift δ hδ) x| ≤ B :=
      (hC (mem_image_of_mem _ (abs_le.mp hx))).trans (le_max_right _ _)
    have hbr : labelBracket x ≤ 2 := (bracket_le_one_add_abs x).trans (by linarith only [hx])
    calc
      _ ≤ (2 : ℝ) ^ k * B :=
        mul_le_mul (pow_le_pow_left₀ (bracket_pos x).le hbr _) hNear (abs_nonneg _) (by positivity)
      _ ≤ ((2 : ℝ) ^ k * B) * labelBracket x := le_mul_of_one_le_right (by positivity) (one_le_bracket x)
  · have hx₁ : 1 ≤ |x| := (lt_of_not_ge hx).le
    have hx₀ : x ≠ 0 := abs_pos.mp (zero_lt_one.trans_le hx₁)
    have hz : z x ∈ Icc (0 : ℝ) 1 := reciprocal_mem_unit δ hδ x
    have hEq := weightedEulerJets hΩ hQ hR (analyticAt_reciprocalHeight δ hδ)
      (reciprocal_euler δ hδ) 0 k x hx₀ (hUnit hz)
    rw [← drift_eq_reciprocal δ hδ] at hEq
    have hAbs : |x| ^ k * |iteratedDeriv k (drift δ hδ) x| = |x| * |R (z x)| := by
      simpa only [abs_mul, abs_pow, pow_zero, mul_one, R, z] using congrArg abs hEq
    have hbr : labelBracket x ≤ 2 * |x| := (bracket_le_one_add_abs x).trans (by linarith only [hx₁])
    calc
      _ ≤ (2 * |x|) ^ k * |iteratedDeriv k (drift δ hδ) x| :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (bracket_pos x).le hbr _) (abs_nonneg _)
      _ = (2 : ℝ) ^ k * (|x| * |R (z x)|) := by rw [mul_pow, mul_assoc, hAbs]
      _ ≤ (2 : ℝ) ^ k * (labelBracket x * B) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul (abs_le_bracket x) ((hMbound _ hz).trans (le_max_left _ _))
          (abs_nonneg _) (bracket_pos x).le
      _ = _ := by ring

/-- The signed drift's bracket-weighted jet bounds are independent of the
cutoff. Compactness at the centre and the reciprocal recurrence control the
two label regions with a single constant. -/
theorem exists_weighted_drift_jet_bound (δ : ℝ) (hδ : 2 < δ) :
    ∃ B > 0, ∀ x : ℝ, ∀ k ≤ 4,
      labelBracket x ^ k * |iteratedDeriv k (drift δ hδ) x| ≤ B * labelBracket x := by
  obtain ⟨B, hB, hAll⟩ := uniform_order_four (univ : Set ℝ)
    (fun k x => labelBracket x ^ k * |iteratedDeriv k (drift δ hδ) x| / labelBracket x)
    (fun k => by
      obtain ⟨C, hC, hBound⟩ := weighted_drift_bound_order δ hδ k
      exact ⟨C, hC, fun x _ => hBound x⟩)
  exact ⟨B, hB, fun x k hk => (div_le_iff₀ (bracket_pos x)).mp (hAll x (mem_univ x) k hk)⟩

private theorem abs_affine_normalized (k : ℕ) (G : ℝ → ℝ) (A x : ℝ) :
    |iteratedDeriv k (fun y => G (x + labelBracket x * y) / A) 0| =
      labelBracket x ^ k * |iteratedDeriv k G x| / |A| := by
  have hEq : (fun y => G (x + labelBracket x * y) / A) =
      fun y => A⁻¹ * G (x + labelBracket x * y) := by
    funext y
    rw [div_eq_mul_inv, mul_comm]
  rw [hEq, iteratedDeriv_const_mul_affine k G A⁻¹ x (labelBracket x) (bracket_pos x).ne',
    abs_mul, abs_inv, abs_mul, abs_pow, abs_of_pos (bracket_pos x), div_eq_mul_inv, mul_comm]

/-- The affine-rescaled drift has bounded jets without a signed cutoff. -/
theorem exists_scaled_drift_jet_bound (δ : ℝ) (hδ : 2 < δ) :
    ∃ B > 0, ∀ x : ℝ, ∀ k ≤ 4,
      |iteratedDeriv k (fun y => drift δ hδ (x + labelBracket x * y) / labelBracket x) 0| ≤ B := by
  obtain ⟨B, hB, hBound⟩ := exists_weighted_drift_jet_bound δ hδ
  refine ⟨B, hB, fun x k hk => ?_⟩
  rw [abs_affine_normalized, abs_of_pos (bracket_pos x)]
  exact (div_le_iff₀ (bracket_pos x)).mpr (hBound x k hk)

/-- The affine-rescaled height has bounded jets after division by its value
at the base label. The profile polynomial estimates already cover the centre. -/
theorem exists_scaled_height_jet_bound (δ : ℝ) (hδ : 2 < δ) :
    ∃ B > 0, ∀ x : ℝ, ∀ k ≤ 4,
      |iteratedDeriv k (fun y => profile δ hδ (x + labelBracket x * y) / profile δ hδ x) 0| ≤ B := by
  obtain ⟨B, hB, hAll⟩ := uniform_order_four (univ : Set ℝ)
    (fun k x => |iteratedDeriv k
      (fun y => profile δ hδ (x + labelBracket x * y) / profile δ hδ x) 0|)
    (fun k => by
      obtain ⟨D, hD, hBound⟩ := AppF.profile_iteratedDeriv_bound_bracket δ hδ k
      refine ⟨D, hD, fun x _ => ?_⟩
      have hF := zero_lt_one.trans_le (one_le_profile δ hδ x)
      rw [abs_affine_normalized, abs_of_pos hF]
      apply (div_le_iff₀ hF).mpr
      have h := (le_div_iff₀ (pow_pos (bracket_pos x) k)).mp (hBound x)
      simpa only [mul_comm (labelBracket x ^ k)] using h)
  exact ⟨B, hB, fun x => hAll x (mem_univ _)⟩

private theorem scaled_inverse_bound_order (δ : ℝ) (hδ : 2 < δ) {r : ℝ} (hr : 0 < r) (k : ℕ) :
    ∃ B > 0, ∀ x : ℝ, r ≤ |x| →
      |iteratedDeriv k (fun y => profile δ hδ x ^ 2 /
        (labelBracket x * profile δ hδ (x + labelBracket x * y) *
          deriv (profile δ hδ) (x + labelBracket x * y))) 0| ≤ B := by
  let f := profile δ hδ
  let z := reciprocalHeight δ hδ
  let G := fun x => (f x * deriv f x)⁻¹
  let Ω := Ioo (-(2 * δ - 1)⁻¹) 1
  let R := eulerCoefficient (profileLaw δ) 2 (inverseFactor δ) k
  have hΩ : IsOpen Ω := isOpen_Ioo
  have hCut := reciprocal_cut_subset hδ hr
  have hQ (u : ℝ) (_hu : u ∈ Ω) : AnalyticAt ℝ (profileLaw δ) u := analyticAt_profileLaw δ u
  have hR (u : ℝ) (hu : u ∈ Ω) : AnalyticAt ℝ (inverseFactor δ) u := analyticAt_inverseFactor hδ hu
  obtain ⟨C, hC, hBound⟩ := exists_coefficient_bound isCompact_Icc hCut hQ hR 2 k
  have hScale : 0 < 1 + r⁻¹ := add_pos zero_lt_one (inv_pos.mpr hr)
  refine ⟨(1 + r⁻¹) ^ k * C, mul_pos (pow_pos hScale _) hC, ?_⟩
  intro x hx
  have hx₀ : x ≠ 0 := abs_pos.mp (hr.trans_le hx)
  have hz : z x ∈ Icc (0 : ℝ) (z r) := reciprocal_mem_cut hδ hr hx
  have hF : 0 < f x := zero_lt_one.trans_le (one_le_profile δ hδ x)
  have hZ : 0 < z x := inv_pos.mpr hF
  have hEq : G =ᶠ[𝓝 x] (fun t => t * z t ^ (2 : ℕ) * inverseFactor δ (z t)) := by
    filter_upwards [eventually_ne_nhds hx₀] with t ht
    exact inverse_denominator_eq_reciprocal hδ ht
  have hEuler := weightedEulerJets hΩ hQ hR (analyticAt_reciprocalHeight δ hδ)
    (reciprocal_euler δ hδ) 2 k x hx₀ (hCut hz)
  rw [← hEq.iteratedDeriv_eq k] at hEuler
  have hAbs : |x| ^ k * |iteratedDeriv k G x| = |x| * z x ^ 2 * |R (z x)| := by
    simpa only [abs_mul, abs_pow, abs_of_pos hZ, R, z] using congrArg abs hEuler
  have hWeight : |f x ^ 2 / labelBracket x| * (|x| ^ k * |iteratedDeriv k G x|) ≤ C := by
    rw [abs_of_nonneg (div_nonneg (sq_nonneg _) (bracket_pos x).le), hAbs]
    change f x ^ 2 / labelBracket x * (|x| * (f x)⁻¹ ^ 2 * |R (z x)|) ≤ C
    calc
      _ = (|x| / labelBracket x) * |R (z x)| := by
        field_simp [hF.ne', (bracket_pos x).ne']
      _ ≤ 1 * C := mul_le_mul ((div_le_one₀ (bracket_pos x)).2 (abs_le_bracket x))
        (hBound _ hz) (abs_nonneg _) zero_le_one
      _ = C := one_mul _
  have he : (fun y => f x ^ 2 /
      (labelBracket x * f (x + labelBracket x * y) * deriv f (x + labelBracket x * y))) =
      fun y => (f x ^ 2 / labelBracket x) * G (x + labelBracket x * y) := by
    funext y
    rw [mul_assoc, div_mul_eq_div_div, div_eq_mul_inv (f x ^ 2 / labelBracket x)]
  change |iteratedDeriv k (fun y => f x ^ 2 /
      (labelBracket x * f (x + labelBracket x * y) * deriv f (x + labelBracket x * y))) 0| ≤ _
  rw [he]
  exact abs_iteratedDeriv_scaled_le k hr hx hWeight

/-- The inverse derivative denominator has bounded normalized jets on
either signed branch at positive distance from the centre. -/
theorem exists_scaled_inverse_jet_bound (δ : ℝ) (hδ : 2 < δ) {r : ℝ} (hr : 0 < r) :
    ∃ B > 0, ∀ x : ℝ, r ≤ |x| → ∀ k ≤ 4,
      |iteratedDeriv k (fun y => profile δ hδ x ^ 2 /
        (labelBracket x * profile δ hδ (x + labelBracket x * y) *
          deriv (profile δ hδ) (x + labelBracket x * y))) 0| ≤ B := by
  obtain ⟨B, hB, hAll⟩ := uniform_order_four {x : ℝ | r ≤ |x|}
    (fun k x => |iteratedDeriv k (fun y => profile δ hδ x ^ 2 /
      (labelBracket x * profile δ hδ (x + labelBracket x * y) *
        deriv (profile δ hδ) (x + labelBracket x * y))) 0|)
    (scaled_inverse_bound_order δ hδ hr)
  exact ⟨B, hB, hAll⟩

/-- The three rescaled profile factors have one jet bound on the signed
cut, through order four. The base height and bracket are held fixed in
each affine rescaling. -/
theorem exists_scaled_profile_jet_bound (δ : ℝ) (hδ : 2 < δ) {Λc : ℝ} (hΛc : 0 < Λc) :
    ∃ C > 0, ∀ Λ : ℝ, Λc ≤ |Λ| → ∀ k ≤ 4,
      let h := labelBracket Λ
      let f := profile δ hδ
      let F := f Λ
      |iteratedDeriv k (fun y => f (Λ + h * y) / F) 0| ≤ C ∧
      |iteratedDeriv k (fun y =>
        (Λ + h * y) * (1 + responseModulation δ hδ (Λ + h * y)) / h) 0| ≤ C ∧
      |iteratedDeriv k (fun y => F ^ 2 / (h * f (Λ + h * y) * deriv f (Λ + h * y))) 0| ≤ C := by
  obtain ⟨B₁, hB₁, hf⟩ := exists_scaled_height_jet_bound δ hδ
  obtain ⟨B₂, _, hg⟩ := exists_scaled_drift_jet_bound δ hδ
  obtain ⟨B₃, _, hi⟩ := exists_scaled_inverse_jet_bound δ hδ hΛc
  refine ⟨max B₁ (max B₂ B₃), hB₁.trans_le (le_max_left _ _), ?_⟩
  intro Λ hΛ k hk
  exact ⟨(hf Λ k hk).trans (le_max_left _ _),
    (hg Λ k hk).trans ((le_max_left _ _).trans (le_max_right _ _)),
    (hi Λ hΛ k hk).trans ((le_max_right _ _).trans (le_max_right _ _))⟩

end DropFormation.Manuscript.S08.BootstrapSignedProfileJets
