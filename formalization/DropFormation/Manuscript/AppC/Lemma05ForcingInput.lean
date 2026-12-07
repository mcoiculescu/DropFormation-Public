import DropFormation.Manuscript.AppC.Lemma05WindowMeasurable
import DropFormation.Manuscript.S07.Lemma03LineDyadicHolder
import Mathlib.Topology.MetricSpace.Holder

/-!
# Hölder forcing inputs for the moving-window Duhamel estimate

Taylor cancellation bounds the actual normalized high block by the
spatial Hölder norm. This block retains spatial continuity and the
measurability needed for integration in time.
-/

namespace DropFormation.Manuscript.AppC.Lemma05ForcingInput

open MeasureTheory Set
open scoped Convolution ENNReal FourierTransform NNReal
open Lemma04DyadicMultiplier Lemma05CylinderKernel Lemma05WindowMeasurable
open AppD.Lemma01Convolution S07.Lemma03DyadicHolder S07.Lemma03LineDyadicHolder

/-- The actual low block of a real line profile. -/
noncomputable def lineLowBlock (f : ℝ → ℝ) : ℝ → ℂ :=
  convolve (𝓕⁻ (lineLowCutoff : ℝ → ℂ)) (fun x => (f x : ℂ))

theorem integrable_lineLowCutoff_inverse : Integrable (𝓕⁻ (lineLowCutoff : ℝ → ℂ)) := by
  rw [← SchwartzMap.fourierInv_coe]
  exact (𝓕⁻ lineLowCutoff).integrable

/-- The pointwise low block is continuous for bounded continuous data. -/
theorem continuous_lineLowBlock {f : ℝ → ℝ} {H : ℝ}
    (hf : Continuous f) (hbound : ∀ x, |f x| ≤ H) : Continuous (lineLowBlock f) := by
  let u (x : ℝ) := (f x : ℂ)
  have hu : Continuous u := Complex.continuous_ofReal.comp hf
  have hU : BddAbove (range fun x : ℝ => ‖u x‖) := by
    refine ⟨H, ?_⟩
    rintro _ ⟨x, rfl⟩
    simpa only [u, Complex.norm_real, Real.norm_eq_abs] using hbound x
  change Continuous ((𝓕⁻ (lineLowCutoff : ℝ → ℂ)) ⋆[ContinuousLinearMap.mul ℂ ℂ, (volume : Measure ℝ)] u)
  rw [← convolution_flip]
  exact BddAbove.continuous_convolution_left_of_integrable
    (L := (ContinuousLinearMap.mul ℂ ℂ).flip) hU hu integrable_lineLowCutoff_inverse

/-- The fixed low cutoff controls the pointwise and essential suprema. -/
theorem lineLowBlock_bounds {f : ℝ → ℝ} {H : ℝ} (hf : Continuous f)
    (hH : 0 ≤ H) (hbound : ∀ x, |f x| ≤ H) :
    let C := ∫ y : ℝ, ‖𝓕⁻ (lineLowCutoff : ℝ → ℂ) y‖
    MemLp (lineLowBlock f) ∞ volume ∧ lpNorm (lineLowBlock f) ∞ volume ≤ C * H ∧
      ∀ x, ‖lineLowBlock f x‖ ≤ C * H := by
  let u (x : ℝ) := (f x : ℂ)
  have hu : AEStronglyMeasurable u volume := (Complex.continuous_ofReal.comp hf).aestronglyMeasurable
  have hU (x : ℝ) : ‖u x‖ ≤ H := by simpa only [u, Complex.norm_real, Real.norm_eq_abs] using hbound x
  have hM := memLp_top_of_bound hu H (Filter.Eventually.of_forall hU)
  have hNorm : lpNorm u ∞ volume ≤ H := by
    rw [← toReal_eLpNorm hu, eLpNorm_exponent_top]
    exact ENNReal.toReal_le_of_le_ofReal hH (eLpNormEssSup_le_of_ae_bound (Filter.Eventually.of_forall hU))
  let C := ∫ y : ℝ, ‖𝓕⁻ (lineLowCutoff : ℝ → ℂ) y‖
  have hC : 0 ≤ C := integral_nonneg fun _ => norm_nonneg _
  refine ⟨memLp_convolve integrable_lineLowCutoff_inverse hM, ?_, fun x => ?_⟩
  · exact (lpNorm_convolve_le integrable_lineLowCutoff_inverse hM).trans
      (mul_le_mul_of_nonneg_left hNorm hC)
  · exact (convolution_exists_and_point_bound integrable_lineLowCutoff_inverse hM x).2.trans
      (mul_le_mul_of_nonneg_left hNorm hC)

/-- The actual low block is jointly measurable in time and position. -/
theorem measurable_lineLowBlock {F : ℝ → ℝ → ℝ}
    (hSpace : ∀ r, Continuous (F r)) (hTime : ∀ x, Measurable (fun r => F r x)) :
    Measurable (fun p : ℝ × ℝ => lineLowBlock (F p.1) p.2) := by
  have hF : Measurable (fun p : ℝ × ℝ => F p.1 p.2) :=
    (measurable_uncurry_of_continuous_of_measurable
      (u := fun x r : ℝ => F r x) hSpace hTime).comp measurable_swap
  have hK : Measurable (𝓕⁻ (lineLowCutoff : ℝ → ℂ)) := by
    rw [← SchwartzMap.fourierInv_coe]
    exact (𝓕⁻ lineLowCutoff).continuous.measurable
  exact measurable_windowConvolution (U := fun _ => 𝓕⁻ (lineLowCutoff : ℝ → ℂ))
    (F := fun r x => (F r x : ℂ)) (hK.comp measurable_snd)
    (Complex.continuous_ofReal.measurable.comp hF)

theorem continuous_of_spatialHolder {f : ℝ → ℝ} {σ H : ℝ}
    (hσ : 0 < σ) (hH : 0 ≤ H)
    (hHolder : ∀ x y, |f x - f y| ≤ H * |x - y| ^ σ) : Continuous f := by
  let C : ℝ≥0 := ⟨H, hH⟩
  let α : ℝ≥0 := ⟨σ, hσ.le⟩
  have hCoeff : (C : ℝ≥0∞) = ENNReal.ofReal H := ENNReal.coe_nnreal_eq C
  have hα : 0 < α := hσ
  have hf : HolderWith C α f := by
    intro x y
    change edist (f x) (f y) ≤ (C : ℝ≥0∞) * edist x y ^ σ
    rw [edist_dist, edist_dist, hCoeff,
      ENNReal.ofReal_rpow_of_nonneg dist_nonneg hσ.le, ← ENNReal.ofReal_mul hH]
    exact ENNReal.ofReal_le_ofReal (by simpa only [Real.dist_eq] using hHolder x y)
  exact hf.continuous hα

/-- The normalized high block is spatially continuous for a bounded continuous input. -/
theorem continuous_lineHighBlock {f : ℝ → ℝ} {N H : ℝ} (hN : 0 < N)
    (hf : Continuous f) (hbound : ∀ x, |f x| ≤ H) : Continuous (lineHighBlock N f) := by
  let b := lineHighCutoff N hN
  let K := 𝓕⁻ (b : ℝ → ℂ)
  let g : ℝ → ℂ := fun x => (f x : ℂ)
  have hK : Integrable K := by
    change Integrable (𝓕⁻ (b : ℝ → ℂ))
    rw [← SchwartzMap.fourierInv_coe]
    exact (𝓕⁻ b).integrable
  have hg : Continuous g := Complex.continuous_ofReal.comp hf
  have hBound : BddAbove (range (fun x : ℝ => ‖g x‖)) := by
    refine ⟨H, ?_⟩
    rintro _ ⟨x, rfl⟩
    simpa only [g, Complex.norm_real, Real.norm_eq_abs] using hbound x
  have hEq : lineHighBlock N f =
      g ⋆[(ContinuousLinearMap.mul ℂ ℂ).flip, (volume : Measure ℝ)] K := by
    funext x
    rw [convolution_flip]
    exact lineHighBlock_eq_inverseFourier_convolution hN f x
  rw [hEq]
  exact BddAbove.continuous_convolution_left_of_integrable
    (L := (ContinuousLinearMap.mul ℂ ℂ).flip) hBound hg hK

/-- The normalized high block is jointly measurable for a spatially continuous,
pointwise time-measurable family. -/
theorem measurable_lineHighBlock {F : ℝ → ℝ → ℝ} (N : ℝ)
    (hSpace : ∀ r, Continuous (F r)) (hTime : ∀ x, Measurable (fun r => F r x)) :
    Measurable (fun p : ℝ × ℝ => lineHighBlock N (F p.1) p.2) := by
  have hF : Measurable (fun p : ℝ × ℝ => F p.1 p.2) :=
    (measurable_uncurry_of_continuous_of_measurable
      (u := fun x r : ℝ => F r x) hSpace hTime).comp measurable_swap
  have hShift : Measurable (fun q : (ℝ × ℝ) × ℝ => q.1.2 - q.2 / N) :=
    measurable_fst.snd.sub (measurable_snd.div_const N)
  have hForcing : Measurable (fun q : (ℝ × ℝ) × ℝ => (F q.1.1 (q.1.2 - q.2 / N) : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp
      (hF.comp (measurable_fst.fst.prodMk hShift))
  have hKernel : Measurable (fun q : (ℝ × ℝ) × ℝ => highKernel q.2) :=
    highKernel.continuous.measurable.comp measurable_snd
  exact ((hKernel.mul hForcing).stronglyMeasurable.integral_prod_right'
    (ν := volume)).measurable

/-- Taylor cancellation gives the weighted L∞ bound for the actual high block. -/
theorem memLp_and_scaled_lpNorm_lineHighBlock {f : ℝ → ℝ} {N σ H : ℝ}
    (hN : 0 < N) (hσ : 0 < σ) (hH : 0 ≤ H) (hbound : ∀ x, |f x| ≤ H)
    (hHolder : ∀ x y, |f x - f y| ≤ H * |x - y| ^ σ) :
    MemLp (lineHighBlock N f) ∞ volume ∧
      N ^ σ * lpNorm (lineHighBlock N f) ∞ volume ≤ highKernelMoment σ * H := by
  have hf := continuous_of_spatialHolder hσ hH hHolder
  have hBlock := continuous_lineHighBlock hN hf hbound
  let B := N ^ (-σ) * highKernelMoment σ * H
  have hB : 0 ≤ B := mul_nonneg
    (mul_nonneg (Real.rpow_nonneg hN.le _) (highKernelMoment_nonneg _)) hH
  have hHolder' : ∀ x y, |iteratedDeriv 0 f x - iteratedDeriv 0 f y| ≤ H * |x - y| ^ σ := by
    simpa only [iteratedDeriv_zero] using hHolder
  have hPoint (x : ℝ) : ‖lineHighBlock N f x‖ ≤ B := by
    simpa only [B, Nat.cast_zero, zero_add] using
      norm_lineHighBlock_le_holder (k := 0) hN hσ.le hH (contDiff_zero.mpr hf) hbound hHolder' x
  have hEss : eLpNorm (lineHighBlock N f) ∞ volume ≤ ENNReal.ofReal B := by
    rw [eLpNorm_exponent_top]
    exact eLpNormEssSup_le_of_ae_bound (Filter.Eventually.of_forall hPoint)
  refine ⟨⟨hBlock.aestronglyMeasurable, hEss.trans_lt ENNReal.ofReal_lt_top⟩, ?_⟩
  have hNorm : lpNorm (lineHighBlock N f) ∞ volume ≤ B := by
    rw [← toReal_eLpNorm hBlock.aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal hB hEss
  calc
    _ ≤ N ^ σ * B := mul_le_mul_of_nonneg_left hNorm (Real.rpow_nonneg hN.le _)
    _ = (N ^ σ * N ^ (-σ)) * (highKernelMoment σ * H) := by
      dsimp only [B]
      ring
    _ = _ := by rw [← Real.rpow_add hN, add_neg_cancel, Real.rpow_zero, one_mul]

/-- Bounded Hölder forcing supplies every input of the high-block Duhamel estimate. -/
theorem intervalIntegrable_and_weighted_cylindricalWindowHighDuhamel_of_holder {K lo hi : ℝ}
    (hK : 0 ≤ K) (hlo : 0 < lo) (hhi : 0 < hi) :
    ∃ C > 0, ∀ {R e scale : ℝ → ℝ} {s t : ℝ}, s ≤ t → t - s ≤ 1 →
      Measurable R → Measurable e → Measurable scale →
      (∀ r ∈ Icc s t, R r ∈ Icc (1 / 2 : ℝ) 2 ∧ |e r| ≤ K ∧ scale r ∈ Icc lo hi) →
      ∀ {F : ℝ → ℝ → ℝ} {N σ H : ℝ}, 0 < N → 0 < σ → 0 ≤ H →
      (∀ x, Measurable (fun r => F r x)) →
      (∀ r x, |F r x| ≤ H) →
      (∀ r x y, |F r x - F r y| ≤ H * |x - y| ^ σ) →
      ∀ x : ℝ, let G := fun r =>
        convolve (cylindricalWindowHighKernel R e scale r t N) (lineHighBlock N (F r)) x
      IntervalIntegrable G volume s t ∧
        N ^ (σ + 1) * ‖∫ r in s..t, G r‖ ≤ C * (highKernelMoment σ * H) := by
  obtain ⟨C, hC, hDuhamel⟩ := intervalIntegrable_and_weighted_cylindricalWindowHighDuhamel hK hlo hhi
  refine ⟨C, hC, ?_⟩
  intro R e scale s t hst hLength hR he hScale hParams F N σ H hN hσ hH hTime hbound hHolder x
  have hSpace (r : ℝ) : Continuous (F r) := continuous_of_spatialHolder hσ hH (hHolder r)
  have hBlockSpace (r : ℝ) : Continuous (lineHighBlock N (F r)) :=
    continuous_lineHighBlock hN (hSpace r) (hbound r)
  have hBlockTime (x : ℝ) : Measurable (fun r => lineHighBlock N (F r) x) := by
    have hFixed : Measurable (fun r : ℝ => (r, x)) := measurable_id.prodMk measurable_const
    exact (measurable_lineHighBlock N hSpace hTime).comp hFixed
  have hBlockBound (r : ℝ) :
      MemLp (lineHighBlock N (F r)) ∞ volume ∧
        N ^ σ * lpNorm (lineHighBlock N (F r)) ∞ volume ≤ highKernelMoment σ * H :=
    memLp_and_scaled_lpNorm_lineHighBlock hN hσ hH (hbound r) (hHolder r)
  exact hDuhamel hst hLength hR he hScale hParams hN
    (mul_nonneg (highKernelMoment_nonneg _) hH) hBlockSpace hBlockTime
    (fun r _ => hBlockBound r) x

/-- Extending a forcing by zero in time preserves its spatial Hölder bounds. -/
theorem exists_measurable_zero_extension_of_window {J : Set ℝ} (hJ : MeasurableSet J)
    {F : J → ℝ → ℝ} {σ H : ℝ} (hH : 0 ≤ H)
    (hTime : ∀ x, Measurable (fun r : J => F r x))
    (hbound : ∀ r x, |F r x| ≤ H)
    (hHolder : ∀ r x y, |F r x - F r y| ≤ H * |x - y| ^ σ) :
    ∃ G : ℝ → ℝ → ℝ, (∀ r : J, G r = F r) ∧
      (∀ r ∉ J, G r = 0) ∧ (∀ x, Measurable (fun r => G r x)) ∧
      (∀ r x, |G r x| ≤ H) ∧ (∀ r x y, |G r x - G r y| ≤ H * |x - y| ^ σ) := by
  classical
  let G : ℝ → ℝ → ℝ := Function.extend (Subtype.val : J → ℝ) F (fun _ => 0)
  have hIn (r : J) : G r = F r := Subtype.val_injective.extend_apply _ _ r
  have hOut (r : ℝ) (hr : r ∉ J) : G r = 0 := by
    apply Function.extend_apply'
    rintro ⟨z, hz⟩
    exact hr (hz ▸ z.property)
  have hG : Measurable G :=
    (MeasurableEmbedding.subtype_coe hJ).measurable_extend (measurable_pi_lambda _ hTime) measurable_const
  refine ⟨G, hIn, hOut, fun x => (measurable_pi_apply x).comp hG, ?_, ?_⟩
  · intro r x
    by_cases hr : r ∈ J
    · rw [show G r = F ⟨r, hr⟩ from hIn ⟨r, hr⟩]
      exact hbound ⟨r, hr⟩ x
    · simpa only [hOut r hr, Pi.zero_apply, abs_zero] using hH
  · intro r x y
    by_cases hr : r ∈ J
    · rw [show G r = F ⟨r, hr⟩ from hIn ⟨r, hr⟩]
      exact hHolder ⟨r, hr⟩ x y
    · simpa only [hOut r hr, Pi.zero_apply, sub_self, abs_zero] using
        mul_nonneg hH (Real.rpow_nonneg (abs_nonneg (x - y)) σ)

end DropFormation.Manuscript.AppC.Lemma05ForcingInput
