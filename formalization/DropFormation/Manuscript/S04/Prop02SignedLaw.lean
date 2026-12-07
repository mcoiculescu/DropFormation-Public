import DropFormation.Manuscript.S03.ProfileRegularity
import DropFormation.Manuscript.S04.Lemma01Decay

/-!
# The normalized law and signed response velocity

The change to the minimum-height and logarithmic-time variables gives the
normalized particle law. Composing with the signed profile identifies its
tension-dependent velocity away from the minimum.
-/

noncomputable section

namespace DropFormation.Manuscript.S04.Prop02SignedLaw

open Similarity

/-- The logarithmic minimum law at a time where the spatial derivative of the
height vanishes at the minimum. The input is its derivative in logarithmic time. -/
theorem hasDerivAt_log_minimum {m : ℝ → ℝ} {σ T E₀ : ℝ} (hm : 0 < m σ)
    (h : HasDerivAt m (m σ * (1 - (T - E₀) / m σ)) σ) :
    HasDerivAt (fun t => Real.log (m t)) (1 - (T - E₀) / m σ) σ := by
  refine (h.log hm.ne').congr_deriv ?_
  field_simp [hm.ne']

/-- The quotient at a fixed volume label satisfies the normalized height law. -/
theorem hasDerivAt_normalizedHeight {H m : ℝ → ℝ} {σ T E E₀ : ℝ}
    (hH₀ : 0 < H σ) (hm₀ : 0 < m σ)
    (hH : HasDerivAt H (m σ * (1 - (T - E) / H σ)) σ)
    (hm : HasDerivAt m (m σ * (1 - (T - E₀) / m σ)) σ) :
    let x := H σ / m σ
    let q := (T - E₀) / m σ
    HasDerivAt (fun t => H t / m t) ((q - 1) * x + 1 - q / x + (E - E₀) / (m σ * x)) σ := by
  dsimp only
  refine (hH.div hm hm₀.ne').congr_deriv ?_
  field_simp [hm₀.ne', hH₀.ne']
  ring

/-- The normalized particle law at a perturbed tension determines the velocity
of the signed label on the reference profile. -/
theorem particleLaw_eq_deriv_profile_mul_velocity {δ : ℝ} (hδ : 2 < δ) (p y : ℝ) :
    let x := profile δ hδ y
    let q := qOfDelta δ + p
    (q - 1) * x + 1 - q / x =
      deriv (profile δ hδ) y * (responseRate δ * y + p * y * (1 + responseModulation δ hδ y)) := by
  let f := profile δ hδ
  let x := f y
  let q := qOfDelta δ
  let b := responseModulation δ hδ y
  let c := 2 * δ - 1
  have hδ₀ : 0 < δ := by linarith
  have hδ₁ : 0 < δ - 1 := by linarith
  have hx : 0 < x := zero_lt_one.trans_le (one_le_profile δ hδ y)
  have hxc : 0 < x + c := by dsimp [c]; linarith
  have hDer := profile_deriv_mul_label δ hδ y
  change y * deriv f y = (x - 1) * (x + c) / (δ * x) at hDer
  change (q + p - 1) * x + 1 - (q + p) / x =
    deriv f y * (responseRate δ * y + p * y * (1 + b))
  rw [show deriv f y * (responseRate δ * y + p * y * (1 + b)) =
      (y * deriv f y) * (responseRate δ + p * (1 + b)) by ring, hDer]
  change (q + p - 1) * x + 1 - (q + p) / x =
    ((x - 1) * (x + c) / (δ * x)) * (δ * (q - 1) + p * (1 + (δ - 1) * (x - 1) / (x + c)))
  unfold q qOfDelta
  field_simp [hδ₀.ne', hδ₁.ne', hx.ne', hxc.ne']
  unfold c
  ring

private theorem profile_gt_one_off_origin {δ y : ℝ} (hδ : 2 < δ) (hy : y ≠ 0) :
    1 < profile δ hδ y := by
  apply lt_of_le_of_ne (one_le_profile δ hδ y)
  intro h
  have hZ := heightCoordinate_profile δ hδ y
  rw [← h, heightCoordinate_one] at hZ
  exact (abs_pos.mpr hy).ne' hZ.symm

private theorem deriv_profile_ne_zero_off_origin {δ y : ℝ} (hδ : 2 < δ) (hy : y ≠ 0) :
    deriv (profile δ hδ) y ≠ 0 := by
  intro h
  let x := profile δ hδ y
  have hx : 1 < x := profile_gt_one_off_origin hδ hy
  have hx₀ : 0 < x := zero_lt_one.trans hx
  have hδ₀ : 0 < δ := by linarith
  have hxc : 0 < x + (2 * δ - 1) := by linarith
  have hR : 0 < (x - 1) * (x + (2 * δ - 1)) / (δ * x) :=
    div_pos (mul_pos (sub_pos.mpr hx) hxc) (mul_pos hδ₀ hx₀)
  have hP := profile_deriv_mul_label δ hδ y
  change y * deriv (profile δ hδ) y = (x - 1) * (x + (2 * δ - 1)) / (δ * x) at hP
  rw [h, mul_zero] at hP
  exact hR.ne' hP.symm

/-- Division of the normalized law by the derivative of the signed profile
away from the centre gives the pre-modulation label equation in §3. -/
theorem signedLabel_derivative_eq_velocity {δ σ L' p m R : ℝ} (hδ : 2 < δ)
    (hm : 0 < m) {L : ℝ → ℝ} (hL₀ : L σ ≠ 0) (hL : HasDerivAt L L' σ)
    (hH : let x := profile δ hδ (L σ)
      let q := qOfDelta δ + p
      HasDerivAt (fun t => profile δ hδ (L t)) ((q - 1) * x + 1 - q / x + R / (m * x)) σ) :
    L' = responseRate δ * L σ + p * L σ * (1 + responseModulation δ hδ (L σ)) +
      R / (m * profile δ hδ (L σ) * deriv (profile δ hδ) (L σ)) := by
  let x := profile δ hδ (L σ)
  let D := deriv (profile δ hδ) (L σ)
  let V := responseRate δ * L σ + p * L σ * (1 + responseModulation δ hδ (L σ))
  have hD : D ≠ 0 := deriv_profile_ne_zero_off_origin hδ hL₀
  have hx : 0 < x := zero_lt_one.trans_le (one_le_profile δ hδ (L σ))
  have hProf := (analyticAt_profile δ hδ (L σ)).differentiableAt.hasDerivAt
  have hEq := (hProf.comp σ hL).unique hH
  have hVel := particleLaw_eq_deriv_profile_mul_velocity hδ p (L σ)
  change (qOfDelta δ + p - 1) * x + 1 - (qOfDelta δ + p) / x = D * V at hVel
  change D * L' = (qOfDelta δ + p - 1) * x + 1 - (qOfDelta δ + p) / x + R / (m * x) at hEq
  rw [hVel] at hEq
  change L' = V + R / (m * x * D)
  apply (mul_right_inj' hD).mp
  calc
    D * L' = D * V + R / (m * x) := hEq
    _ = D * (V + R / (m * x * D)) := by field_simp [hm.ne', hx.ne', hD]

end DropFormation.Manuscript.S04.Prop02SignedLaw
