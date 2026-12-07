import DropFormation.Manuscript.AppE.Lemma01PairWeight
import Mathlib.Analysis.Calculus.Deriv.Abs

/-!
# The weighted fourth-jet difference at first contact
-/

namespace DropFormation.Manuscript.AppE.Lemma01FirstContactRate

open Set Lemma01PairQuotient Lemma01PairWeight Lemma01Damping

/-- Subtract the two material laws and multiply by the first label's height
to pass to its clock. The second-label jet belongs to the lower difference. -/
theorem clock_material_difference {H₁ H₂ a₁ a₂ c₁ c₂ P₁ P₂ E₁ E₂ : ℝ}
    (h₁ : H₁ ≠ 0) (h₂ : H₂ ≠ 0) :
    H₁ * ((c₁ * a₁ + P₁ + E₁) / H₁ - (c₂ * a₂ + P₂ + E₂) / H₂) =
      c₁ * (a₁ - a₂) +
        (H₁ * (P₁ / H₁ - P₂ / H₂) + a₂ * (c₁ - (H₁ / H₂) * c₂)) +
        H₁ * (E₁ / H₁ - E₂ / H₂) := by
  field_simp [h₁, h₂]
  ring

/-- At a positive first contact, a damping coefficient at most `-1` makes
the contact level no larger than the two additive rates. -/
theorem firstContact_level_le_error {w Δ : ℝ → ℝ}
    {t₀ t H σ c lower closure L : ℝ}
    (ht : t₀ < t) (hH : 0 < H) (hw : 0 < w t) (hL : 0 < L)
    (hContact : w t * |Δ t| = L)
    (hBefore : ∀ u ∈ Icc t₀ t, w u * |Δ u| ≤ L)
    (hWeight : HasDerivWithinAt w (σ * w t) (Icc t₀ t) t)
    (hMaterial : HasDerivWithinAt Δ ((c * Δ t + lower + closure) / H) (Icc t₀ t) t)
    (hDamping : H * σ + c ≤ -1) :
    L ≤ w t * (|lower| + |closure|) := by
  have hMax u (hu : u ∈ Icc t₀ t) : w u * |Δ u| ≤ w t * |Δ t| :=
    (hBefore u hu).trans_eq hContact.symm
  have hNonzero : Δ t ≠ 0 := by
    intro hZero
    rw [hZero, abs_zero, mul_zero] at hContact
    exact hL.ne' hContact.symm
  let z := (SignType.sign (Δ t) : ℝ)
  have hSigned : z * Δ t = |Δ t| := sign_mul_self _
  have hz : |z| = 1 := by
    rcases hNonzero.lt_or_gt with hNeg | hPos
    · simp [z, sign_neg hNeg]
    · simp [z, sign_pos hPos]
  have hAbs : HasDerivWithinAt (fun u => |Δ u|)
      (z * ((c * Δ t + lower + closure) / H)) (Icc t₀ t) t :=
    (hasDerivAt_abs hNonzero).comp_hasDerivWithinAt t hMaterial
  have hRate := derivative_nonneg_at_firstContact ht hMax (hWeight.fun_mul hAbs)
  have hScaled := mul_nonneg hH.le hRate
  have hIdentity : H * (σ * w t * |Δ t| + w t * (z * ((c * Δ t + lower + closure) / H))) =
      (H * σ + c) * L + w t * (z * (lower + closure)) := by
    rw [← hContact, ← hSigned]
    field_simp [hH.ne']
    ring
  rw [hIdentity] at hScaled
  have hReac := mul_le_mul_of_nonneg_right hDamping hL.le
  have hSignedError : z * (lower + closure) ≤ |lower| + |closure| := by
    calc
      _ ≤ |z * (lower + closure)| := le_abs_self _
      _ = |lower + closure| := by rw [abs_mul, hz, one_mul]
      _ ≤ _ := abs_add_le _ _
  have hAdd := mul_le_mul_of_nonneg_left hSignedError hw.le
  linarith only [hScaled, hReac, hAdd]

/-- The same contact bound in the physical pair variables. The summands
are the lower-jet difference and the leading fourth closure derivative. -/
theorem pair_firstContact_level_le_error {H₁ H₂ m a₁ a₂ : ℝ → ℝ}
    {ε κ q α ell t₀ t Q s e₁ e₂ ec θ₂ P₁ P₂ E₁ E₂ L : ℝ}
    (ht : t₀ < t) (hε : 0 < ε) (hell : 0 < ell) (h₁ : 0 < H₁ t) (h₂ : 0 < H₂ t)
    (hm : 0 < m t) (hMin : m t ≤ H₁ t)
    (hq : q ∈ Icc (1 : ℝ) 3) (hQ : 0 ≤ Q) (hRatio : Q = 1 + s + ec)
    (hs : (4105 : ℝ) / 10000 ≤ s) (he₁ : |e₁| ≤ 1 / 400) (he₂ : |e₂| ≤ 1 / 400)
    (hec : |ec| ≤ 1 / 400) (hr : |H₂ t / H₁ t - 1| ≤ 1 / 100)
    (hθ₂ : θ₂ ∈ Icc (0 : ℝ) (3 / 2)) (hTension : Q * (m t / H₁ t) = θ₂ * (H₂ t / H₁ t))
    (hm' : HasDerivAt m (-s) t)
    (hH₁ : HasDerivAt H₁ (1 - Q * (m t / H₁ t) + e₁) t)
    (hH₂ : HasDerivAt H₂ (1 - θ₂ + e₂) t)
    (ha₁ : HasDerivWithinAt a₁
      (((11 - 10 * (Q * (m t / H₁ t)) + 11 * e₁) * a₁ t + P₁ + E₁) / H₁ t) (Icc t₀ t) t)
    (ha₂ : HasDerivWithinAt a₂
      (((11 - 10 * θ₂ + 11 * e₂) * a₂ t + P₂ + E₂) / H₂ t) (Icc t₀ t) t)
    (hL : 0 < L)
    (hContact : pairFactor ε κ q α ell (m t) (H₁ t) (H₂ t) * |a₁ t - a₂ t| = L)
    (hBefore : ∀ u ∈ Icc t₀ t,
      pairFactor ε κ q α ell (m u) (H₁ u) (H₂ u) * |a₁ u - a₂ u| ≤ L) :
    let c₁ := 11 - 10 * (Q * (m t / H₁ t)) + 11 * e₁
    let c₂ := 11 - 10 * θ₂ + 11 * e₂
    L ≤ (|H₁ t * (P₁ / H₁ t - P₂ / H₂ t) + a₂ t * (c₁ - (H₁ t / H₂ t) * c₂)| +
      H₁ t * |E₁ / H₁ t - E₂ / H₂ t|) / pairScale ε κ q α (H₁ t) (H₂ t) ell := by
  intro c₁ c₂
  let w (u : ℝ) := pairFactor ε κ q α ell (m u) (H₁ u) (H₂ u)
  let G₁ := 1 - Q * (m t / H₁ t) + e₁
  let G₂ := 1 - θ₂ + e₂
  let σ := logWeightRate Q s e₁ (m t / H₁ t) / H₁ t - q * ((G₁ + G₂) / 2) / ((H₁ t + H₂ t) / 2)
  let low := H₁ t * (P₁ / H₁ t - P₂ / H₂ t) + a₂ t * (c₁ - (H₁ t / H₂ t) * c₂)
  let high := H₁ t * (E₁ / H₁ t - E₂ / H₂ t)
  let N := pairScale ε κ q α (H₁ t) (H₂ t) ell
  have hu : m t / H₁ t ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg hm.le h₁.le, (div_le_one h₁).mpr hMin⟩
  have hN : 0 < N :=
    mul_pos (mul_pos (Real.rpow_pos_of_pos hε κ)
      (Real.rpow_pos_of_pos (half_pos (add_pos h₁ h₂)) q)) (Real.rpow_pos_of_pos hell α)
  have hw : 0 < w t := div_pos (Real.exp_pos _) hN
  have hw' : HasDerivAt w (σ * w t) t := hasDerivAt_pairFactor hε hell h₁ h₂ hm' hH₁ hH₂
  have hΔ : HasDerivWithinAt (fun u => a₁ u - a₂ u)
      ((c₁ * (a₁ t - a₂ t) + low + high) / H₁ t) (Icc t₀ t) t := by
    apply (ha₁.fun_sub ha₂).congr_deriv
    exact (eq_div_iff h₁.ne').mpr (by
      rw [mul_comm]
      exact clock_material_difference h₁.ne' h₂.ne')
  have hReaction : H₁ t * σ + c₁ ≤ -1 := by
    rw [show H₁ t * σ + c₁ = _ from pairFactor_reaction_identity h₁ h₂]
    exact (pairReaction_damping q Q s e₁ e₂ ec (m t / H₁ t) (H₂ t / H₁ t) θ₂
      hq hQ hRatio hs he₁ he₂ hec hu hr hθ₂ hTension).le
  have hBound := firstContact_level_le_error ht h₁ hw hL hContact hBefore hw'.hasDerivWithinAt hΔ hReaction
  have hWeight : firstLabelWeight (m t) (H₁ t) ≤ 1 := (weight_bounds _ hu).2
  have hNoWeight : w t ≤ N⁻¹ := by
    change firstLabelWeight (m t) (H₁ t) / N ≤ N⁻¹
    rw [← one_div]
    exact div_le_div_of_nonneg_right hWeight hN.le
  have hAbsHigh : |high| = H₁ t * |E₁ / H₁ t - E₂ / H₂ t| := by
    change |H₁ t * (E₁ / H₁ t - E₂ / H₂ t)| = _
    rw [abs_mul, abs_of_pos h₁]
  refine hBound.trans ((mul_le_mul_of_nonneg_right hNoWeight (add_nonneg (abs_nonneg _) (abs_nonneg _))).trans_eq ?_)
  rw [hAbsHigh]
  exact (div_eq_inv_mul (_ : ℝ) N).symm

end DropFormation.Manuscript.AppE.Lemma01FirstContactRate
