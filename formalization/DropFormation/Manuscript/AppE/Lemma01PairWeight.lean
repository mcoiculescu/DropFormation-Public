import DropFormation.Manuscript.AppE.Lemma01Damping
import DropFormation.Manuscript.AppE.Lemma01PairQuotient
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# The time derivative of the pair weight in Lemma E.1
-/

namespace DropFormation.Manuscript.AppE.Lemma01PairWeight

open Lemma01Damping Lemma01PairQuotient
open Set

noncomputable section

def pairFactor (ε κ q α ell m H₁ H₂ : ℝ) : ℝ :=
  firstLabelWeight m H₁ / pairScale ε κ q α H₁ H₂ ell

theorem hasDerivAt_pairFactor {m H₁ H₂ : ℝ → ℝ} {t ε κ q α ell Q s e G₂ : ℝ}
    (hε : 0 < ε) (hell : 0 < ell) (h₁ : 0 < H₁ t) (h₂ : 0 < H₂ t)
    (hm : HasDerivAt m (-s) t) (hH₁ : HasDerivAt H₁ (1 - Q * (m t / H₁ t) + e) t)
    (hH₂ : HasDerivAt H₂ G₂ t) :
    let G₁ := 1 - Q * (m t / H₁ t) + e
    let σ := logWeightRate Q s e (m t / H₁ t) / H₁ t - q * ((G₁ + G₂) / 2) / ((H₁ t + H₂ t) / 2)
    HasDerivAt (fun u => pairFactor ε κ q α ell (m u) (H₁ u) (H₂ u))
      (σ * pairFactor ε κ q α ell (m t) (H₁ t) (H₂ t)) t := by
  intro G₁ σ
  let mH (u : ℝ) := (H₁ u + H₂ u) / 2
  let A (u : ℝ) := pairScale ε κ q α (H₁ u) (H₂ u) ell
  let W (u : ℝ) := firstLabelWeight (m u) (H₁ u)
  let L := logWeightRate Q s e (m t / H₁ t) / H₁ t
  have hmH : 0 < mH t := half_pos (add_pos h₁ h₂)
  have hA : 0 < A t := by
    exact mul_pos (mul_pos (Real.rpow_pos_of_pos hε κ) (Real.rpow_pos_of_pos hmH q))
      (Real.rpow_pos_of_pos hell α)
  have hWt : HasDerivAt W (W t * L) t := by
    simpa only [W, L, weight, firstLabelWeight, Real.log_exp] using
      (logWeight_hasDerivAt m H₁ t Q s e h₁ hm hH₁).exp
  have hmHt : HasDerivAt mH ((G₁ + G₂) / 2) t := (hH₁.fun_add hH₂).div_const 2
  have hPow := hmHt.rpow_const (p := q) (Or.inl hmH.ne')
  have hAt : HasDerivAt A ((q * ((G₁ + G₂) / 2) / mH t) * A t) t := by
    refine ((hPow.const_mul (ε ^ κ)).mul_const (ell ^ α)).congr_deriv ?_
    rw [Real.rpow_sub hmH, Real.rpow_one]
    change ε ^ κ * (((G₁ + G₂) / 2) * q * (mH t ^ q / mH t)) * ell ^ α =
      (q * ((G₁ + G₂) / 2) / mH t) * (ε ^ κ * mH t ^ q * ell ^ α)
    ring
  refine (hWt.fun_div hAt hA.ne').congr_deriv ?_
  change (W t * L * A t - W t * (q * ((G₁ + G₂) / 2) / mH t * A t)) / A t ^ (2 : ℕ) =
    (L - q * ((G₁ + G₂) / 2) / mH t) * (W t / A t)
  field_simp [hA.ne']

/-- Changing to the first-label clock identifies the damping coefficient. -/
theorem pairFactor_reaction_identity {H₁ H₂ Q s e₁ e₂ m q θ₂ : ℝ}
    (h₁ : 0 < H₁) (h₂ : 0 < H₂) :
    let u := m / H₁
    let G₁ := 1 - Q * u + e₁
    let G₂ := 1 - θ₂ + e₂
    let σ := logWeightRate Q s e₁ u / H₁ - q * ((G₁ + G₂) / 2) / ((H₁ + H₂) / 2)
    H₁ * σ + (11 - 10 * (Q * u) + 11 * e₁) =
      baseReaction q Q s e₁ u + pairAdjustment q (H₂ / H₁) G₁ G₂ := by
  intro u G₁ G₂ σ
  have hSum : 0 < H₁ + H₂ := add_pos h₁ h₂
  have hRatio : 0 < 1 + H₂ / H₁ := add_pos one_pos (div_pos h₂ h₁)
  have hMean : 0 < (H₁ + H₂) / 2 := half_pos hSum
  calc
    _ = (11 - 10 * (Q * u) + 11 * e₁) - q * G₁ + logWeightRate Q s e₁ u +
        pairAdjustment q (H₂ / H₁) G₁ G₂ := by
      dsimp only [σ, pairAdjustment]
      field_simp [h₁.ne', hSum.ne', hMean.ne', hRatio.ne']
      ring
    _ = _ := by rw [show G₁ = 1 - Q * u + e₁ from rfl, reaction_from_weights]

/-- On bounded rescaled label intervals the actual fourth-jet coefficient tends uniformly to its
first-label value as the radius ratio tends to one and the closure tends to zero. -/
theorem reaction_coefficient_sub_center_le {r θ e e₀ E : ℝ}
    (hr : r ∈ Icc (0 : ℝ) 2) (hθ : θ ∈ Icc (0 : ℝ) (3 / 2))
    (he : |e| ≤ E) (he₀ : |e₀| ≤ E) :
    |r * (11 - 10 * (θ * r) + 11 * e) - (11 - 10 * θ + 11 * e₀)| ≤
      56 * |r - 1| + 33 * E := by
  have hθ' : |10 * θ| ≤ 15 := by
    rw [abs_of_nonneg (mul_nonneg (by norm_num) hθ.1)]
    linarith only [hθ.2]
  have hSquare : |r ^ (2 : ℕ) - 1| ≤ 3 * |r - 1| := by
    rw [show r ^ (2 : ℕ) - 1 = (r + 1) * (r - 1) by ring, abs_mul,
      abs_of_nonneg (by linarith only [hr.1] : 0 ≤ r + 1)]
    exact mul_le_mul_of_nonneg_right (by linarith only [hr.2]) (abs_nonneg _)
  have hClosure : |r * e - e₀| ≤ 3 * E := by
    calc
      _ ≤ |r * e| + |e₀| := abs_sub _ _
      _ ≤ 2 * E + E := by
        rw [abs_mul, abs_of_nonneg hr.1]
        exact add_le_add (mul_le_mul hr.2 he (abs_nonneg _) (by norm_num)) he₀
      _ = _ := by ring
  rw [show r * (11 - 10 * (θ * r) + 11 * e) - (11 - 10 * θ + 11 * e₀) =
      11 * (r - 1) - 10 * θ * (r ^ (2 : ℕ) - 1) + 11 * (r * e - e₀) by ring]
  calc
    _ ≤ 11 * |r - 1| + |10 * θ| * |r ^ (2 : ℕ) - 1| + 11 * |r * e - e₀| := by
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · simpa only [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 11)] using
          abs_sub (11 * (r - 1)) (10 * θ * (r ^ (2 : ℕ) - 1))
      · exact (show |11 * (r * e - e₀)| = 11 * |r * e - e₀| by
          rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 11)]).le
    _ ≤ 11 * |r - 1| + 15 * (3 * |r - 1|) + 11 * (3 * E) :=
      add_le_add (add_le_add le_rfl (mul_le_mul hθ' hSquare (abs_nonneg _) (by norm_num)))
        (mul_le_mul_of_nonneg_left hClosure (by norm_num))
    _ = _ := by ring

end

end DropFormation.Manuscript.AppE.Lemma01PairWeight
