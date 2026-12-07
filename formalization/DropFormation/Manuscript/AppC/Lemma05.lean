import DropFormation.Definitions.LineHolder
import DropFormation.Manuscript.AppC.Lemma05BandSymbol
import DropFormation.Manuscript.AppC.Lemma05DistributionDilation
import DropFormation.Manuscript.AppC.Lemma05Homogeneous
import DropFormation.Manuscript.AppC.Lemma05WindowData
import Mathlib.Tactic.IntervalCases

/-!
# Lemma C.5

Measurable strain determines the spatial dilation and cancels the linear
transport. The exact dilated cylinder propagator preserves bounded
spatial Hölder norms of orders σ and 1 + σ, and its Duhamel integral
gains one spatial derivative. See the reference manuscript, Appendix C,
Lemma C.5.
-/

namespace DropFormation.Manuscript.AppC.Lemma05

open Filter MeasureTheory Set
open scoped BigOperators ContDiff ENNReal FourierTransform SchwartzMap
open Lemma04AngularKernelBounds Lemma04DyadicMultiplier Lemma04LineReconstruction Lemma04Strip
open Lemma05BandSymbol Lemma05CylinderAnalytic Lemma05CylinderPropagator Lemma05CylinderSymbol
open Lemma05Dilation Lemma05DistributionDilation Lemma05Duhamel Lemma05ForcingInput
open Lemma05Homogeneous Lemma05RealDuhamel Lemma05TimeMultiplier Lemma05WindowData

noncomputable section

/-- The actual homogeneous operator after the measurable strain dilation. -/
def homogeneous {a K : ℝ} (W : WindowData a K) (r s : ℝ) (f : ℝ → ℝ) : ℝ → ℂ :=
  cylindricalWindowHomogeneous W.radiusOnLine W.strainOnLine W.scale r s f

/-- The forcing is extended by zero outside the time interval. -/
def extendForcing {a σ : ℝ} (F : Icc a 0 → LineHolderProfile 0 σ) : ℝ → ℝ → ℝ :=
  Function.extend (Subtype.val : Icc a 0 → ℝ) (fun r => (F r).onReal) (fun _ => 0)

/-- The actual Duhamel operator after the measurable strain dilation. -/
def inhomogeneous {a K σ : ℝ} (W : WindowData a K) (r s : ℝ) (F : Icc a 0 → LineHolderProfile 0 σ) :
    ℝ → ℂ :=
  cylindricalWindowDuhamel W.radiusOnLine W.strainOnLine W.scale r s (extendForcing F)

/-- The propagator symbol in the manuscript's angular frequency. -/
def propagator {a K : ℝ} (W : WindowData a K) (r s k : ℝ) : ℂ :=
  cylindricalWindowPropagator W.radiusOnLine W.strainOnLine W.scale r s k

/-- The supremum of the spatial forcing norms over the time window. -/
def forcingNorm {a σ : ℝ} (F : Icc a 0 → LineHolderProfile 0 σ) : ℝ :=
  sSup (range fun r => ‖F r‖)

private theorem exists_profile_of_uniform_bounds {k : ℕ} {σ B : ℝ} {v : ℝ → ℝ}
    (hv : ContDiff ℝ k v) (hB : 0 ≤ B) (hJet : ∀ j ≤ k, ∀ x, ‖iteratedDeriv j v x‖ ≤ B)
    (hInc : ∀ x y, ‖iteratedDeriv k v x - iteratedDeriv k v y‖ ≤ B * |x - y| ^ σ) :
    ∃ g : LineHolderProfile k σ, g.onReal = v ∧ ‖g‖ ≤ ((k : ℝ) + 2) * B := by
  have hJet' : ∀ j ≤ k, ∀ x, |iteratedDeriv j v x| ≤ B :=
    fun j hj x => by simpa only [Real.norm_eq_abs] using hJet j hj x
  have hInc' : ∀ x y, |iteratedDeriv k v x - iteratedDeriv k v y| ≤ B * |x - y| ^ σ :=
    fun x y => by simpa only [Real.norm_eq_abs] using hInc x y
  let g : LineHolderProfile k σ := LineHolderProfile.ofBounds (B := fun _ => B) hv hB hJet' hInc'
  refine ⟨g, rfl, ?_⟩
  calc
    _ ≤ (∑ _j ∈ Finset.range (k + 1), B) + B :=
      LineHolderProfile.norm_ofBounds_le hv hB hJet' hInc'
    _ = _ := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
      ring

private theorem dilateDistribution_inverse {b : ℝ} (hb : 0 < b) (U : 𝓢'(ℝ, ℂ)) :
    dilateDistribution b hb (dilateDistribution b⁻¹ (inv_pos.mpr hb) U) = U := by
  ext1 φ
  have hTest : dilateTest b hb (dilateTest b⁻¹ (inv_pos.mpr hb) φ) = φ := by
    ext1 x
    rw [dilateTest_apply, dilateTest_apply, ← mul_assoc, inv_mul_cancel₀ hb.ne', one_mul]
  simp only [dilateDistribution_apply, Complex.ofReal_inv, inv_inv, smul_smul,
    inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hb.ne'), one_smul, hTest]

private theorem forcing_extension_properties {a σ : ℝ} (ha : a ≤ 0)
    (F : Icc a 0 → LineHolderProfile 0 σ)
    (hMeas : ∀ x, Measurable (fun r : Icc a 0 => (F r).onReal x))
    (hBound : BddAbove (range fun r => ‖F r‖)) :
    0 ≤ forcingNorm F ∧
      (∀ x, Measurable (fun r : ℝ => extendForcing F r x)) ∧
      (∀ r x, |extendForcing F r x| ≤ forcingNorm F) ∧
      (∀ r x y, |extendForcing F r x - extendForcing F r y| ≤ forcingNorm F * |x - y| ^ σ) := by
  have hNorm (r : Icc a 0) : ‖F r‖ ≤ forcingNorm F := le_csSup hBound (mem_range_self r)
  have hM : 0 ≤ forcingNorm F := (norm_nonneg _).trans (hNorm ⟨0, ha, le_rfl⟩)
  have hAmp (r : Icc a 0) (x : ℝ) : |(F r).onReal x| ≤ forcingNorm F :=
    ((F r).abs_apply_le x).trans (hNorm r)
  have hInc (r : Icc a 0) (x y : ℝ) :
      |(F r).onReal x - (F r).onReal y| ≤ forcingNorm F * |x - y| ^ σ := by
    have h := (F r).abs_topJet_sub_le x y
    rw [iteratedDeriv_zero] at h
    exact h.trans (mul_le_mul_of_nonneg_right (hNorm r) (Real.rpow_nonneg (abs_nonneg _) _))
  obtain ⟨G, hGJ, hGout, hGMeas, hGAmp, hGInc⟩ :=
    exists_measurable_zero_extension_of_window (J := Icc a 0) measurableSet_Icc hM hMeas hAmp hInc
  have hG : extendForcing F = G := by
    funext r
    by_cases hr : r ∈ Icc a 0
    · exact (Subtype.val_injective.extend_apply _ _ ⟨r, hr⟩).trans (hGJ ⟨r, hr⟩).symm
    · have hOut : ¬∃ u : Icc a 0, (u : ℝ) = r := fun ⟨u, hu⟩ => hr (hu ▸ u.property)
      exact (Function.extend_apply' _ _ r hOut).trans (hGout r hr).symm
  rw [hG]
  exact ⟨hM, hGMeas, hGAmp, hGInc⟩

/-- The conclusions for the measurable moving-window evolution, with the actual real-line Hölder norm. -/
structure MovingWindowEstimates {a K : ℝ} (W : WindowData a K) (σ C : ℝ) : Prop where
  dilation_formula : ∀ s, W.scale s = Real.exp (∫ v in 0..s, W.strainOnLine v)
  dilation_mem : ∀ s ∈ Icc a 0, W.scale s ∈ Icc (Real.exp (-K)) (Real.exp K)
  dilation_derivative : ∀ᵐ s ∂volume.restrict (Icc a 0),
    HasDerivAt W.scale (W.strainOnLine s * W.scale s) s
  transport_cancels : ∀ᵐ s ∂volume.restrict (Icc a 0),
    ∀ {u : ℝ × ℝ → ℝ} {D : (ℝ × ℝ) →L[ℝ] ℝ} {y A : ℝ},
      HasFDerivAt u D (W.scale s * y, s) →
      D (0, 1) = A - (W.strainOnLine s * (W.scale s * y)) • D (1, 0) →
      HasDerivAt (fun t => u (W.scale t * y, t)) A s
  operator_conjugacy : ∀ s ∈ Icc a 0, ∀ U : 𝓢'(ℝ, ℂ),
    dilateDistribution (W.scale s) (W.scale_pos s)
      (lineMultiplier (cylinderAngularSymbol (W.radiusOnLine s) (W.strainOnLine s))
        (dilateDistribution (W.scale s)⁻¹ (inv_pos.mpr (W.scale_pos s)) U)) =
      lineMultiplier
        (fun ξ => dilatedSymbol (W.radiusOnLine s) (W.strainOnLine s) (W.scale s) (2 * Real.pi * ξ)) U
  symbol_formula : ∀ r s k, propagator W r s k =
    Complex.exp (∫ v in r..s, cylinderMultiplier (W.radiusOnLine v) (W.strainOnLine v)
      ((k / W.scale v : ℝ) : ℂ))
  band_realization : ∀ {r s : ℝ}, r ∈ Icc a 0 → s ∈ Icc a 0 → r ≤ s → ∀ n : ℕ,
    ∃ q : 𝓢(ℝ, ℂ), (∀ ξ, q ξ = propagator W r s (2 * Real.pi * ξ) * lineDyadicCutoff n ξ) ∧
      ∀ {f : ℝ → ℝ}, ∀ hf : MemLp (fun x => (f x : ℂ)) ∞ volume,
        let g := cylindricalBandConvolution W.radiusOnLine W.strainOnLine W.scale r s f n
        ∃ hg : MemLp g ∞ volume,
          lineMultiplier (q : ℝ → ℂ) (Lp.toTemperedDistribution (hf.toLp (fun x => (f x : ℂ)))) =
            Lp.toTemperedDistribution (hg.toLp g)
  homogeneous_bound : ∀ {r s : ℝ}, r ∈ Icc a 0 → s ∈ Icc a 0 → r ≤ s →
    ∀ k ≤ (1 : ℕ), ∀ f : LineHolderProfile k σ, ∃ u : LineHolderProfile k σ,
      (∀ x, (u.onReal x : ℂ) = homogeneous W r s f.onReal x) ∧ ‖u‖ ≤ C * ‖f‖
  max_regularity : ∀ {r s : ℝ}, r ∈ Icc a 0 → s ∈ Icc a 0 → r ≤ s →
    ∀ F : Icc a 0 → LineHolderProfile 0 σ, (∀ x, Measurable (fun t => (F t).onReal x)) →
      BddAbove (range fun t => ‖F t‖) →
      ∃ u : LineHolderProfile 1 σ,
        (∀ x, (u.onReal x : ℂ) = inhomogeneous W r s F x) ∧ ‖u‖ ≤ C * forcingNorm F

/-- The actual measurable moving-window operator has uniform homogeneous
Hölder bounds and one derivative of maximal regularity. -/
theorem result {K σ : ℝ} (hK : 0 ≤ K) (hσ : 0 < σ) (hσ₁ : σ < 1) :
    ∃ C > 0, ∀ {a : ℝ}, -1 ≤ a → a ≤ 0 → ∀ W : WindowData a K, MovingWindowEstimates W σ C := by
  obtain ⟨C₀, hC₀, hHom₀⟩ := cylindricalWindowHomogeneous_real_holder hK
    (Real.exp_pos (-K)) (Real.exp_pos K) hσ hσ₁ 0
  obtain ⟨C₁, hC₁, hHom₁⟩ := cylindricalWindowHomogeneous_real_holder hK
    (Real.exp_pos (-K)) (Real.exp_pos K) hσ hσ₁ 1
  obtain ⟨C_D, hCD, hDuhamel⟩ := cylindricalWindowDuhamel_real_holder hK
    (Real.exp_pos (-K)) (Real.exp_pos K) hσ hσ₁
  let C := 3 * (C₀ + C₁ + C_D)
  refine ⟨C, by dsimp only [C]; positivity, ?_⟩
  intro a ha ha₀ W
  have hLag {r s : ℝ} (hr : r ∈ Icc a 0) (hs : s ∈ Icc a 0) : s - r ≤ 1 := by
    linarith only [ha, hr.1, hs.2]
  have hParams {r s : ℝ} (hr : r ∈ Icc a 0) (hs : s ∈ Icc a 0) :
      ∀ t ∈ Icc r s, W.radiusOnLine t ∈ Icc (1 / 2 : ℝ) 2 ∧ |W.strainOnLine t| ≤ K ∧
        W.scale t ∈ Icc (Real.exp (-K)) (Real.exp K) :=
    fun t ht => W.windowParameters_mem hK ha t ⟨hr.1.trans ht.1, ht.2.trans hs.2⟩
  refine ⟨fun _ => rfl, W.scale_mem hK ha, W.ae_hasDerivAt_scale hK ha, ?_, ?_,
    fun _ _ _ => rfl, ?_, ?_, ?_⟩
  · filter_upwards [W.ae_hasDerivAt_scale hK ha] with s hs
    intro u D y A hu hModel
    exact hasDerivAt_dilation_cancels_strain (e := W.strainOnLine) hs hu hModel
  · intro s _ U
    rw [dilateDistribution_cylinderMultiplier hK (W.radiusOnLine_mem s)
      (W.strainOnLine_abs_le hK s) (W.scale s) (W.scale_pos s), dilateDistribution_inverse]
  · intro r s hr hs hrs n
    let μ := volume.restrict (Ioc r s)
    let phase (t : ℝ) := dilatedSymbol (W.radiusOnLine t) (W.strainOnLine t) (W.scale t)
    have hAE : ∀ᵐ t ∂μ, W.radiusOnLine t ∈ Icc (1 / 2 : ℝ) 2 ∧
        |W.strainOnLine t| ≤ K ∧ Real.exp (-K) ≤ W.scale t :=
      (ae_restrict_mem measurableSet_Ioc).mono fun t ht => by
        have h := hParams hr hs t ⟨ht.1.le, ht.2⟩
        exact ⟨h.1, h.2.1, h.2.2.1⟩
    have hp : ContDiff ℝ ∞ (cylindricalBandFrequency W.radiusOnLine W.strainOnLine W.scale r s) := by
      have hEq : cylindricalBandFrequency W.radiusOnLine W.strainOnLine W.scale r s =
          timeMultiplier μ phase ∘ (fun ξ : ℝ => 2 * Real.pi * ξ) := by
        funext ξ
        simp only [cylindricalBandFrequency, cylindricalWindowPropagator, Function.comp_apply,
          timeMultiplier, integratedSymbol, phase, μ, intervalIntegral.integral_of_le hrs]
      rw [hEq]
      exact (contDiff_timeMultiplier_dilatedSymbol (Real.exp_pos (-K))
        W.measurable_radiusOnLine.aemeasurable W.measurable_strainOnLine.aemeasurable
        W.measurable_scale.aemeasurable hAE ∞).comp (contDiff_const.mul contDiff_id)
    refine ⟨cylindricalBandSymbol W.radiusOnLine W.strainOnLine W.scale r s n hp,
      cylindricalBandSymbol_apply W.radiusOnLine W.strainOnLine W.scale r s n hp, ?_⟩
    intro f hf
    exact ⟨memLp_cylindricalBandConvolution hp hf n, lineMultiplier_cylindricalBandSymbol_eq_convolution hp hf n⟩
  · intro r s hr hs hrs k hk f
    have hMeasR := W.measurable_radiusOnLine
    have hMeasE := W.measurable_strainOnLine
    have hMeasScale := W.measurable_scale
    interval_cases k
    · obtain ⟨hReal, hV, hJet, hInc⟩ :=
        hHom₀ hrs (hLag hr hs) hMeasR hMeasE hMeasScale (hParams hr hs) f.contDiff
          (norm_nonneg f) f.abs_apply_le f.abs_topJet_sub_le
      obtain ⟨u, hOn, hN⟩ := exists_profile_of_uniform_bounds (k := 0) (σ := σ)
        hV (mul_nonneg hC₀.le (norm_nonneg f)) hJet hInc
      refine ⟨u, fun x => ?_, hN.trans ?_⟩
      · rw [hOn]
        exact hReal x
      · rw [Nat.cast_zero]
        have hC : 2 * C₀ ≤ C := by dsimp only [C]; linarith only [hC₀, hC₁, hCD]
        exact (by ring : (0 + 2 : ℝ) * (C₀ * ‖f‖) = (2 * C₀) * ‖f‖).le.trans
          (mul_le_mul_of_nonneg_right hC (norm_nonneg f))
    · obtain ⟨hReal, hV, hJet, hInc⟩ :=
        hHom₁ hrs (hLag hr hs) hMeasR hMeasE hMeasScale (hParams hr hs) f.contDiff
          (norm_nonneg f) f.abs_apply_le f.abs_topJet_sub_le
      obtain ⟨u, hOn, hN⟩ := exists_profile_of_uniform_bounds (k := 1) (σ := σ)
        hV (mul_nonneg hC₁.le (norm_nonneg f)) hJet hInc
      refine ⟨u, fun x => ?_, hN.trans ?_⟩
      · rw [hOn]
        exact hReal x
      · rw [Nat.cast_one]
        have hC : 3 * C₁ ≤ C := by dsimp only [C]; linarith only [hC₀, hC₁, hCD]
        exact (by ring : (1 + 2 : ℝ) * (C₁ * ‖f‖) = (3 * C₁) * ‖f‖).le.trans
          (mul_le_mul_of_nonneg_right hC (norm_nonneg f))
  · intro r s hr hs hrs F hFMeas hFBound
    obtain ⟨hH, hMeas, hAmp, hIncF⟩ := forcing_extension_properties ha₀ F hFMeas hFBound
    obtain ⟨hReal, hV, hJet, hInc⟩ := hDuhamel hrs (hLag hr hs)
      W.measurable_radiusOnLine W.measurable_strainOnLine W.measurable_scale (hParams hr hs)
      hH hMeas hAmp hIncF
    obtain ⟨u, hOn, hN⟩ := exists_profile_of_uniform_bounds (k := 1) (σ := σ)
      hV (mul_nonneg hCD.le hH) hJet (by simpa only [iteratedDeriv_one] using hInc)
    refine ⟨u, fun x => ?_, hN.trans ?_⟩
    · rw [hOn]
      exact hReal x
    · rw [Nat.cast_one]
      have hC : 3 * C_D ≤ C := by dsimp only [C]; linarith only [hC₀, hC₁, hCD]
      exact (by ring : (1 + 2 : ℝ) * (C_D * forcingNorm F) = (3 * C_D) * forcingNorm F).le.trans
        (mul_le_mul_of_nonneg_right hC hH)

end

end DropFormation.Manuscript.AppC.Lemma05
