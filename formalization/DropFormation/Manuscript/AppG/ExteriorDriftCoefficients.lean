import DropFormation.Manuscript.S07.Prop01AxialTranslationOrbit
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Coefficients after the exterior drift translation

The norm of the translated displacement is controlled by the spatial
translation orbit and the time displacement of the profile before translation.
-/

namespace DropFormation.Manuscript.AppG.ExteriorDriftCoefficients

open Set
open scoped ContDiff Topology
open DropFormation.Manuscript.S07.Prop01AxialDerivative
open DropFormation.Manuscript.S07.Prop01AxialTranslation
open DropFormation.Manuscript.S07.Prop01AxialTranslationOrbit

/-- Analyticity near the compact family gives a single Lipschitz constant for the
linearized graph velocity on that family. -/
theorem exists_lipschitzOnWith_fderiv_of_analyticAt {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [CompleteSpace Y] {G : X → Y} {profiles : Set X} (hK : IsCompact profiles)
    (hA : ∀ f ∈ profiles, AnalyticAt ℝ G f) :
    ∃ K : NNReal, LipschitzOnWith K (fderiv ℝ G) profiles := by
  apply LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hK
  intro f hf
  have hG : ContDiffAt ℝ ((1 : ℕ∞ω) + 1) G f := (hA f hf).contDiffAt
  obtain ⟨K, V, hV, hLip⟩ := hG.fderiv_right_succ.exists_lipschitzOnWith
  exact ⟨K, V, mem_nhdsWithin_of_mem_nhds hV, hLip⟩

/-- Translation in the lower space has displacement controlled by the
axial derivative of the higher-order lift. -/
theorem norm_translate_lowerAxialOrder_sub_le {L α : ℝ} {k : ℕ}
    (hL : 0 < L) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (f : LittleHolder L (k + 1) α) (a b : ℝ) :
    ‖translateLittleHolder b (lowerAxialOrder hL hα₀ hα₁ f) -
      translateLittleHolder a (lowerAxialOrder hL hα₀ hα₁ f)‖ ≤
      ‖axialDerivative f‖ * |b - a| := by
  rw [translateLittleHolder_sub_eq_integral hL hα₀ hα₁ f a b]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro u _
  exact ((translateLittleHolder u).norm_map (axialDerivative f)).le

/-- Displacement of a translated profile relative to the same profile. -/
theorem norm_translate_lowerAxialOrder_sub_self_le {L α : ℝ} {k : ℕ}
    (hL : 0 < L) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (f : LittleHolder L (k + 1) α) (s : ℝ) :
    ‖translateLittleHolder s (lowerAxialOrder hL hα₀ hα₁ f) -
      lowerAxialOrder hL hα₀ hα₁ f‖ ≤ ‖axialDerivative f‖ * |s| := by
  let g := lowerAxialOrder hL hα₀ hα₁ f
  have hZero : translateLittleHolder 0 g = g := by
    apply Subtype.ext
    apply Subtype.ext
    change axialTranslate 0 g.val.val = g.val.val
    exact axialTranslate_zero_shift g.val.val
  have h := norm_translate_lowerAxialOrder_sub_le hL hα₀ hα₁ f 0 s
  change ‖translateLittleHolder s g - translateLittleHolder 0 g‖ ≤
    ‖axialDerivative f‖ * |s - 0| at h
  simpa only [hZero, sub_zero] using h

/-- The drift displacement on the terminal time interval has size at most
its uniform speed bound times the length of the interval. -/
theorem abs_exterior_drift_shift_le {drift : ℝ → ℝ} {s t d C : ℝ}
    (hs : s ∈ Icc (t - d) t) (hC : 0 ≤ C)
    (hDrift : ∀ u ∈ Icc (t - d) t, |drift u| ≤ C) :
    |-(∫ u in s..t, drift u)| ≤ C * d := by
  rw [abs_neg, ← Real.norm_eq_abs]
  calc
    _ ≤ C * |t - s| := by
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro u hu
      rw [uIoc_of_le hs.2] at hu
      simpa only [Real.norm_eq_abs] using hDrift u ⟨hs.1.trans hu.1.le, hu.2⟩
    _ ≤ C * d := by
      rw [abs_of_nonneg (sub_nonneg.mpr hs.2)]
      exact mul_le_mul_of_nonneg_left (by linarith only [hs.1]) hC

/-- The profile displacement from time `s` to time `t` is bounded by
its spatial-norm time speed. -/
theorem norm_exterior_time_displacement_le {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f fTime : ℝ → X} {s t d V : ℝ} (hs : s ∈ Icc (t - d) t) (hV : 0 ≤ V)
    (hDeriv : ∀ u ∈ Icc (t - d) t,
      HasDerivWithinAt f (fTime u) (Icc (t - d) t) u)
    (hSpeed : ∀ u ∈ Icc (t - d) t, ‖fTime u‖ ≤ V) :
    ‖f s - f t‖ ≤ V * d := by
  have ht : t ∈ Icc (t - d) t := ⟨hs.1.trans hs.2, le_rfl⟩
  have h := (convex_Icc (t - d) t).norm_image_sub_le_of_norm_hasDerivWithin_le
    hDeriv hSpeed ht hs
  rw [Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr hs.2), neg_sub] at h
  exact h.trans (mul_le_mul_of_nonneg_left (by linarith only [hs.1]) hV)

/-- The derivative of the velocity operator changes by at most
\(K(V+CB)d\) at the translated profile. -/
theorem fderiv_translated_profile_sub_le {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {L α : ℝ} {k : ℕ} (hL : 0 < L) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (G : LittleHolder L k α → Y) (fHigher : LittleHolder L (k + 1) α)
    (fFinal : LittleHolder L k α) {s K V C B d : ℝ} (hK : 0 ≤ K) (hB : 0 ≤ B)
    (hAxial : ‖axialDerivative fHigher‖ ≤ B) (hShift : |s| ≤ C * d)
    (hTime : ‖lowerAxialOrder hL hα₀ hα₁ fHigher - fFinal‖ ≤ V * d)
    (hOp : ‖fderiv ℝ G (translateLittleHolder s (lowerAxialOrder hL hα₀ hα₁ fHigher)) -
          fderiv ℝ G fFinal‖ ≤
        K * ‖translateLittleHolder s (lowerAxialOrder hL hα₀ hα₁ fHigher) - fFinal‖) :
    ‖fderiv ℝ G (translateLittleHolder s (lowerAxialOrder hL hα₀ hα₁ fHigher)) -
      fderiv ℝ G fFinal‖ ≤ K * (V + C * B) * d := by
  let f := lowerAxialOrder hL hα₀ hα₁ fHigher
  let g := translateLittleHolder s f
  have hS : ‖g - f‖ ≤ B * (C * d) := by
    calc
      _ ≤ ‖axialDerivative fHigher‖ * |s| :=
        norm_translate_lowerAxialOrder_sub_self_le hL hα₀ hα₁ fHigher s
      _ ≤ B * |s| := mul_le_mul_of_nonneg_right hAxial (abs_nonneg s)
      _ ≤ _ := mul_le_mul_of_nonneg_left hShift hB
  have hProfile : ‖g - fFinal‖ ≤ B * (C * d) + V * d := by
    calc
      ‖g - fFinal‖ = ‖(g - f) + (f - fFinal)‖ := by rw [sub_add_sub_cancel]
      _ ≤ ‖g - f‖ + ‖f - fFinal‖ := norm_add_le _ _
      _ ≤ _ := add_le_add hS hTime
  calc
    _ ≤ K * ‖g - fFinal‖ := hOp
    _ ≤ K * (B * (C * d) + V * d) := mul_le_mul_of_nonneg_left hProfile hK
    _ = K * (V + C * B) * d := by ring

/-- The exterior coefficient bound on a terminal interval. The Lipschitz
estimate for `fderiv` is used at the translated and final profiles. -/
theorem fderiv_exterior_drift_perturbation_le {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {L α : ℝ} {k : ℕ} (hL : 0 < L) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (G : LittleHolder L k α → Y) {f fTime : ℝ → LittleHolder L k α}
    {drift : ℝ → ℝ} (fHigher : LittleHolder L (k + 1) α) {s t d K V C B : ℝ}
    (hs : s ∈ Icc (t - d) t) (hK : 0 ≤ K) (hV : 0 ≤ V) (hC : 0 ≤ C) (hB : 0 ≤ B)
    (hProfile : lowerAxialOrder hL hα₀ hα₁ fHigher = f s)
    (hAxial : ‖axialDerivative fHigher‖ ≤ B)
    (hDeriv : ∀ u ∈ Icc (t - d) t, HasDerivWithinAt f (fTime u) (Icc (t - d) t) u)
    (hSpeed : ∀ u ∈ Icc (t - d) t, ‖fTime u‖ ≤ V)
    (hDrift : ∀ u ∈ Icc (t - d) t, |drift u| ≤ C)
    {profiles : Set (LittleHolder L k α)}
    (hLip : LipschitzOnWith (Real.toNNReal K) (fderiv ℝ G) profiles)
    (hTrans : translateLittleHolder (-(∫ u in s..t, drift u)) (f s) ∈ profiles)
    (hFinal : f t ∈ profiles) :
    ‖fderiv ℝ G (translateLittleHolder (-(∫ u in s..t, drift u)) (f s)) -
      fderiv ℝ G (f t)‖ ≤ K * (V + C * B) * d := by
  let sh : ℝ := -(∫ u in s..t, drift u)
  have hShift : |sh| ≤ C * d := abs_exterior_drift_shift_le hs hC hDrift
  have hTime : ‖f s - f t‖ ≤ V * d := norm_exterior_time_displacement_le hs hV hDeriv hSpeed
  have hOp : ‖fderiv ℝ G (translateLittleHolder sh (f s)) - fderiv ℝ G (f t)‖ ≤
      K * ‖translateLittleHolder sh (f s) - f t‖ := by
    simpa only [dist_eq_norm, Real.coe_toNNReal _ hK] using
      hLip.dist_le_mul (translateLittleHolder sh (f s)) hTrans (f t) hFinal
  have h := fderiv_translated_profile_sub_le hL hα₀ hα₁ G fHigher (f t) hK hB hAxial hShift
    (by simpa only [hProfile] using hTime) (by simpa only [hProfile] using hOp)
  simpa only [hProfile, sh] using h

end DropFormation.Manuscript.AppG.ExteriorDriftCoefficients
