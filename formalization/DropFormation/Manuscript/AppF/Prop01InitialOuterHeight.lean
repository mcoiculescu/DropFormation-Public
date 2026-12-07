import DropFormation.Manuscript.AppF.Prop01InitialLabelJets
import DropFormation.Manuscript.AppF.Prop01ModelJetsOpen
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Initial exterior height and period bound

The strict first jet and the level at a neck endpoint control the height
over the entire physical circle. Integrating its square controls the
period factor in the exterior forcing budget.
-/

noncomputable section

namespace DropFormation.Manuscript.AppF.Prop01Model

open Set MeasureTheory
open DropFormation.Manuscript.S02.Prop01Labels (labelPeriod)

/-- A slope bound and one height at level `c₀` bound the radius on the
whole period, using a lift centered at that endpoint. -/
theorem radius_upper_of_slope_and_level {L M c₀ : ℝ} [Fact (0 < L)] (hM : 0 ≤ M)
    (f : AddCircle L → ℝ) (hf : Differentiable ℝ (liftCircle L f))
    (hSlope : ∀ z : ℝ, |deriv (liftCircle L f) z| ≤ M)
    {z₀ : ℝ} (hLevel : liftCircle L f z₀ = c₀) (z : ℝ) :
    liftCircle L f z ≤ c₀ + M * (L / 2) := by
  let a := z₀ - L / 2
  let t : ℝ := (AddCircle.equivIco L a (z : AddCircle L) : ℝ)
  have ht := (AddCircle.equivIco L a (z : AddCircle L)).property
  have htLift : (t : AddCircle L) = (z : AddCircle L) := AddCircle.coe_equivIco
  have hValue : liftCircle L f t = liftCircle L f z := congrArg f htLift
  have hSeparation : |t - z₀| ≤ L / 2 := by
    have hleft : a ≤ t := ht.1
    have hright : t ≤ a + L := ht.2.le
    exact abs_le.mpr ⟨by dsimp only [a] at hleft; linarith,
      by dsimp only [a] at hright; linarith⟩
  have hDiff : |liftCircle L f t - liftCircle L f z₀| ≤ M * |t - z₀| := by
    simpa only [Real.norm_eq_abs] using
      (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
        (fun x _ => hf x) (fun x _ => by simpa only [Real.norm_eq_abs] using hSlope x)
        (mem_univ z₀) (mem_univ t)
  rw [hValue, hLevel] at hDiff
  have h := (le_abs_self (liftCircle L f z - c₀)).trans
    (hDiff.trans (mul_le_mul_of_nonneg_left hSeparation hM))
  linarith only [h]

/-- The height bound used in Proposition F.1 has a strict unit margin;
the same bound gives `S ε² ≤ L₁ ℋ_out² ε`. -/
theorem initial_outer_height_and_volume_period {L₁ s B ε ω κ c₀ : ℝ}
    (hL₁ : 0 < L₁) (hs : 23 / 2 < s) (hε : 0 < ε) (hB : 0 ≤ B) (hω : 0 ≤ ω) :
    let _ : Fact (0 < L₁ / ε) := ⟨div_pos hL₁ hε⟩
    ∀ (f : PeriodicSobolev (L₁ / ε) s), f ∈ strictInitialJetProfiles (L₁ / ε) s B ε ω κ →
      (∃ z₀ : ℝ, liftCircle (L₁ / ε) f.continuousProfile z₀ = c₀) →
      let Hout := c₀ + B * L₁ / 2 + 1
      (∀ z : ℝ, liftCircle (L₁ / ε) f.continuousProfile z < Hout) ∧
        initialLabelPeriod f.continuousProfile * ε ^ (2 : ℕ) ≤ L₁ * Hout ^ (2 : ℕ) * ε := by
  let L := L₁ / ε
  let hL : 0 < L := div_pos hL₁ hε
  let _ : Fact (0 < L) := ⟨hL⟩
  dsimp only
  intro f hf hLevel
  obtain ⟨z₀, hz₀⟩ := hLevel
  let h := liftCircle L f.continuousProfile
  let Hout := c₀ + B * L₁ / 2 + 1
  have hSmooth : ContDiff ℝ 1 h := f.contDiff_continuousProfile_lift 1 (by linarith)
  have hSlope (z : ℝ) : |deriv h z| ≤ B * ε := by
    have hz := hf.2 1 (by norm_num) (by norm_num) z
    simp only [scaledEulerianJet, Nat.reduceSub, pow_zero, one_mul, iteratedDeriv_one,
      initialJetExponent, show (1 : ℕ) ≤ 5 by norm_num, ite_true, Nat.cast_one, Real.rpow_one] at hz
    have hw : (min 1 (h z)) ^ ω ≤ 1 := by
      calc
        _ ≤ (1 : ℝ) ^ ω :=
          Real.rpow_le_rpow (le_min zero_le_one (hf.1 z).le) (min_le_left _ _) hω
        _ = 1 := Real.one_rpow ω
    exact hz.le.trans (by
      simpa only [mul_assoc, mul_one] using
        mul_le_mul_of_nonneg_left hw (mul_nonneg hB hε.le))
  have hCap (z : ℝ) : h z < Hout := by
    have hUpper := radius_upper_of_slope_and_level (mul_nonneg hB hε.le)
      (⇑f.continuousProfile) (hSmooth.differentiable one_ne_zero) hSlope hz₀ z
    have hTerm : B * ε * (L / 2) = B * L₁ / 2 := by
      dsimp only [L]
      field_simp [hε.ne']
    rw [hTerm] at hUpper
    change h z ≤ c₀ + B * L₁ / 2 at hUpper
    exact hUpper.trans_lt (lt_add_one _)
  refine ⟨hCap, ?_⟩
  have hCont := hSmooth.continuous.pow 2
  have hIntegral : (∫ y in (0 : ℝ)..L, h y ^ (2 : ℕ)) ≤ L * Hout ^ (2 : ℕ) := by
    have hBound := intervalIntegral.integral_mono_on (μ := volume) hL.le (hCont.intervalIntegrable 0 L)
      (intervalIntegrable_const (μ := volume) (c := Hout ^ (2 : ℕ)))
      (fun y _ => pow_le_pow_left₀ (hf.1 y).le (hCap y).le 2)
    simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, Pi.pow_apply] using hBound
  have hFin := mul_le_mul_of_nonneg_right hIntegral (sq_nonneg ε)
  change initialLabelPeriod f.continuousProfile * ε ^ (2 : ℕ) ≤ _ at hFin
  refine hFin.trans_eq ?_
  dsimp only [L]
  field_simp [hε.ne']
  ring

end DropFormation.Manuscript.AppF.Prop01Model
