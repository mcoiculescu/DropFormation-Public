import DropFormation.Manuscript.AppE.Lemma01PairWeight

/-!
# The fixed-label pair equation on the first-label clock

The denominator in the limiting normalization uses the first height.
Subtracting the two material jet equations gives the scalar reaction,
the frozen closure difference, and the lower-order differences separately.
-/

namespace DropFormation.Manuscript.AppE.Lemma01PairNormalizedEquation

open Lemma01Damping Lemma01PairWeight

noncomputable section

/-- The prefactor of the centered profiles uses the first label height in
the whole-period pair scale. -/
def firstHeightPrefactor (ε κ q α ell b m H₁ : ℝ) : ℝ :=
  pairFactor ε κ q α ell m H₁ H₁ * b ^ κ

/-- The first-label clock multiplies the physical logarithmic derivative
by the first height. -/
theorem hasDerivAt_firstHeightPrefactor {physical m H : ℝ → ℝ} {u ε κ q α ell b Q s e : ℝ}
    (hε : 0 < ε) (hell : 0 < ell) (hH : 0 < H (physical u))
    (hClock : HasDerivAt physical (H (physical u)) u)
    (hm : HasDerivAt m (-s) (physical u))
    (hRadius : HasDerivAt H (1 - Q * (m (physical u) / H (physical u)) + e) (physical u)) :
    let ratio := m (physical u) / H (physical u)
    let rate := logWeightRate Q s e ratio - q * (1 - Q * ratio + e)
    HasDerivAt (fun v => firstHeightPrefactor ε κ q α ell b (m (physical v)) (H (physical v)))
      (rate * firstHeightPrefactor ε κ q α ell b (m (physical u)) (H (physical u))) u := by
  intro ratio rate
  let G := 1 - Q * ratio + e
  let L := logWeightRate Q s e ratio
  let H₁ := H (physical u)
  have hTime := hasDerivAt_pairFactor (H₂ := H) (κ := κ) (q := q) (α := α) hε hell hH hH hm hRadius hRadius
  have hDeriv := (hTime.comp u hClock).mul_const (b ^ κ)
  refine hDeriv.congr_deriv ?_
  change ((L / H₁ - q * ((G + G) / 2) / ((H₁ + H₁) / 2)) *
      pairFactor ε κ q α ell (m (physical u)) H₁ H₁) * H₁ * b ^ κ =
    (L - q * G) * (pairFactor ε κ q α ell (m (physical u)) H₁ H₁ * b ^ κ)
  rw [show (H₁ + H₁) / 2 = H₁ by ring, show (G + G) / 2 = G by ring]
  field_simp [show H₁ ≠ 0 from hH.ne']

/-- In the first-height normalization the reaction at the first label is
the coefficient derived from the exponential weight in Appendix E. -/
theorem firstHeightPrefactor_reaction (q Q s e u : ℝ) :
    logWeightRate Q s e u - q * (1 - Q * u + e) + (11 - 10 * (Q * u) + 11 * e) =
      baseReaction q Q s e u := by
  rw [← reaction_from_weights]
  ring

/-- The centered fourth jet used before taking the difference of labels. -/
def centeredFourth (A : ℝ → ℝ → ℝ) (b κ t y : ℝ) : ℝ :=
  (A t y - A t 0) / b ^ κ

/-- The normalized pair increment differentiated in the rescaled clock.
The coefficient is its fixed first-label value. Its spatial adjustment,
the lower material terms, and the fourth closure jet are explicit. -/
theorem hasDerivWithinAt_normalizedPair {A : ℝ → ℝ → ℝ} {W : ℝ → ℝ} {I : Set ℝ}
    {t y z b κ rate c₀ c₁ c₂ r₁ r₂ p₁ p₂ f₁ f₂ : ℝ}
    (hb : 0 < b)
    (hW : HasDerivWithinAt W (rate * W t) I t)
    (hA₁ : HasDerivWithinAt (fun u => A u y) (r₁ * (c₁ * A t y + p₁ + f₁)) I t)
    (hA₂ : HasDerivWithinAt (fun u => A u z) (r₂ * (c₂ * A t z + p₂ + f₂)) I t) :
    let V := fun u => W u * (centeredFourth A b κ u y - centeredFourth A b κ u z)
    HasDerivWithinAt V ((rate + c₀) * V t + W t / b ^ κ *
      ((r₁ * c₁ - c₀) * (A t y - A t z) +
        (r₁ * c₁ - r₂ * c₂) * A t z + (r₁ * p₁ - r₂ * p₂) + (r₁ * f₁ - r₂ * f₂))) I t := by
  intro V
  have hScale : b ^ κ ≠ 0 := (Real.rpow_pos_of_pos hb _).ne'
  have hEq : V = fun u => W u * ((A u y - A u z) / b ^ κ) := by
    funext u
    unfold V centeredFourth
    rw [sub_div, sub_div]
    ring
  rw [hEq]
  apply (hW.mul ((hA₁.sub hA₂).div_const (b ^ κ))).congr_deriv
  simp only [Pi.sub_apply]
  field_simp [hScale]
  ring

end

end DropFormation.Manuscript.AppE.Lemma01PairNormalizedEquation
