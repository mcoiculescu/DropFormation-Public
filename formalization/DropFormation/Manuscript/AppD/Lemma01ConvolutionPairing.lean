import DropFormation.Manuscript.AppD.Lemma01Convolution
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Tactic.Ring

/-!
# The compact-frequency pairing for convolution by the kernel in D.1

With the bilinear pairing and the forward Fourier transform on the test
function, no conjugation or reflection occurs in the multiplier.
-/

namespace DropFormation.Manuscript.AppD.Lemma01ConvolutionPairing

open MeasureTheory Filter Set
open scoped ENNReal FourierTransform RealInnerProductSpace SchwartzMap
open Lemma01Convolution

private noncomputable def phase (x ξ : ℝ) : ℂ :=
  Complex.exp ((↑(-2 * Real.pi * ξ * x) : ℂ) * Complex.I)

private theorem continuous_phase : Continuous (fun p : ℝ × ℝ => phase p.1 p.2) := by
  unfold phase
  fun_prop

private theorem norm_phase (x ξ : ℝ) : ‖phase x ξ‖ = 1 := by
  simp [phase, Complex.norm_exp, Complex.mul_re]

private theorem phase_add_left (x y ξ : ℝ) :
    phase (x + y) ξ = phase x ξ * phase y ξ := by
  unfold phase
  rw [← Complex.exp_add, ← add_mul, ← Complex.ofReal_add]
  exact congrArg (fun t : ℝ => Complex.exp ((t : ℂ) * Complex.I)) (by ring)

private theorem phase_comm (x ξ : ℝ) : phase x ξ = phase ξ x := by
  unfold phase
  exact congrArg (fun t : ℝ => Complex.exp ((t : ℂ) * Complex.I)) (by ring)

private theorem fourier_phase (f : ℝ → ℂ) (x : ℝ) :
    𝓕 f x = ∫ ξ : ℝ, phase x ξ * f ξ := by
  rw [Real.fourier_eq']
  apply integral_congr_ae
  filter_upwards with y
  rw [smul_eq_mul, phase, Real.inner_apply]
  exact congrArg (fun t : ℝ => Complex.exp ((t : ℂ) * Complex.I) * f y) (by ring)

/-- The Fourier transform of a product with the multiplier is the translated test pairing. -/
theorem integral_fourier_add_eq {K φ : ℝ → ℂ} (hK : Integrable K volume)
    (hφ : Integrable φ volume) (x : ℝ) :
    (∫ y : ℝ, K y * 𝓕 φ (x + y)) = 𝓕 (fun ξ : ℝ => 𝓕 K ξ * φ ξ) x := by
  let G : ℝ × ℝ → ℂ := fun p => K p.1 * (phase (x + p.1) p.2 * φ p.2)
  have hGmeas : AEStronglyMeasurable G ((volume : Measure ℝ).prod volume) :=
    hK.aestronglyMeasurable.comp_fst.mul
      ((continuous_phase.comp (by fun_prop :
        Continuous (fun p : ℝ × ℝ => (x + p.1, p.2)))).aestronglyMeasurable.mul
          hφ.aestronglyMeasurable.comp_snd)
  have hG : Integrable G ((volume : Measure ℝ).prod volume) := by
    refine (hK.norm.mul_prod hφ.norm).mono' hGmeas (.of_forall fun p => ?_)
    dsimp only [G]
    rw [norm_mul, norm_mul, norm_phase, one_mul]
  calc
    _ = ∫ y : ℝ, ∫ ξ : ℝ, G (y, ξ) := by
      apply integral_congr_ae
      filter_upwards with y
      simp only [fourier_phase, G, integral_const_mul]
    _ = ∫ ξ : ℝ, ∫ y : ℝ, G (y, ξ) :=
      integral_integral_swap hG
    _ = 𝓕 (fun ξ : ℝ => 𝓕 K ξ * φ ξ) x := by
      rw [fourier_phase]
      apply integral_congr_ae
      filter_upwards with ξ
      have hfactor (y : ℝ) : G (y, ξ) =
          phase x ξ * ((phase ξ y * K y) * φ ξ) := by
        dsimp only [G]
        rw [phase_add_left, phase_comm y ξ]
        ring
      simp only [hfactor, integral_const_mul, integral_mul_const, ← fourier_phase]

/-- Moving an integrable kernel to a Fourier test multiplies the frequency test by its symbol. -/
theorem integral_convolve_fourier_test {K f φ : ℝ → ℂ} (hK : Integrable K volume)
    (hf : MemLp f ∞ volume) (hφ : Integrable φ volume)
    (hφF : Integrable (𝓕 φ) volume) :
    (∫ x : ℝ, convolve K f x * 𝓕 φ x) =
      ∫ x : ℝ, f x * 𝓕 (fun ξ : ℝ => 𝓕 K ξ * φ ξ) x := by
  let H : ℝ × ℝ → ℂ := fun p => K p.2 * f (p.1 - p.2) * 𝓕 φ p.1
  let J : ℝ × ℝ → ℂ := fun p => K p.2 * f p.1 * 𝓕 φ (p.1 + p.2)
  have hHmeas : AEStronglyMeasurable H ((volume : Measure ℝ).prod volume) :=
    (hK.aestronglyMeasurable.convolution_integrand
      (ContinuousLinearMap.mul ℂ ℂ) hf.aestronglyMeasurable).mul
        hφF.aestronglyMeasurable.comp_fst
  have hbound : ∀ᵐ p : ℝ × ℝ ∂(volume : Measure ℝ).prod volume,
      ‖f (p.1 - p.2)‖ ≤ lpNorm f ∞ volume :=
    (quasiMeasurePreserving_sub_of_right_invariant volume volume).tendsto_ae.eventually
      (ae_le_lpNorm_exponent_top hf)
  have hH : Integrable H ((volume : Measure ℝ).prod volume) := by
    refine ((hφF.norm.mul_prod hK.norm).mul_const (lpNorm f ∞ volume)).mono' hHmeas ?_
    filter_upwards [hbound] with p hp
    simp only [H, norm_mul]
    calc
      ‖K p.2‖ * ‖f (p.1 - p.2)‖ * ‖𝓕 φ p.1‖ ≤
          ‖K p.2‖ * lpNorm f ∞ volume * ‖𝓕 φ p.1‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp (norm_nonneg _)) (norm_nonneg _)
      _ = _ := by ring
  have hJ : Integrable J ((volume : Measure ℝ).prod volume) := by
    have hs := measurePreserving_add_prod (volume : Measure ℝ) (volume : Measure ℝ)
    have hH' := memLp_one_iff_integrable.mp
      ((memLp_one_iff_integrable.mpr hH).comp_measurePreserving hs)
    simpa only [Function.comp_def, H, J, add_sub_cancel_right] using hH'
  calc
    _ = ∫ x : ℝ, ∫ y : ℝ, H (x, y) := by
      apply integral_congr_ae
      filter_upwards with x
      change (∫ y : ℝ, K y * f (x - y)) * 𝓕 φ x = _
      simp only [H, integral_mul_const]
    _ = ∫ y : ℝ, ∫ x : ℝ, H (x, y) := integral_integral_swap hH
    _ = ∫ y : ℝ, ∫ x : ℝ, J (x, y) := by
      apply integral_congr_ae
      filter_upwards with y
      simpa only [H, J, add_sub_cancel_right] using
        (integral_add_right_eq_self (fun x : ℝ => H (x, y)) y (μ := volume)).symm
    _ = ∫ x : ℝ, ∫ y : ℝ, J (x, y) := (integral_integral_swap hJ).symm
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with x
      have hfactor (y : ℝ) : J (x, y) = f x * (K y * 𝓕 φ (x + y)) := by
        dsimp only [J]
        ring
      simp only [hfactor, integral_const_mul, integral_fourier_add_eq hK hφ]

/-- The kernel operator acts on a Schwartz Fourier test by the exact multiplier. -/
theorem integral_convolveLInf_inverseMultiplier {m : ℝ → ℂ} (hmcont : Continuous m)
    (hm : Integrable m volume) (hK : Integrable (𝓕⁻ m) volume)
    (f : LInf) (φ : 𝓢(ℝ, ℂ)) :
    (∫ x : ℝ, (convolveLInf (𝓕⁻ m) hK f) x * 𝓕 (φ : ℝ → ℂ) x) =
      ∫ x : ℝ, f x * 𝓕 (fun ξ : ℝ => m ξ * φ ξ) x := by
  have hco : ⇑(convolveLInf (𝓕⁻ m) hK f) =ᵐ[volume] convolve (𝓕⁻ m) f :=
    coeFn_convolveToLp (𝓕⁻ m) hK f
  have hφF : Integrable (𝓕 (φ : ℝ → ℂ)) volume := by
    rw [← SchwartzMap.fourier_coe]
    exact (𝓕 φ).integrable
  have hmF : Integrable (𝓕 m) volume := by
    have hreflection : (fun x : ℝ => 𝓕⁻ m (-x)) = 𝓕 m := by
      funext x
      simp only [Real.fourierInv_eq_fourier_neg, neg_neg]
    rw [← hreflection]
    exact hK.comp_neg
  have hinv : 𝓕 (𝓕⁻ m) = m := hmcont.fourier_fourierInv_eq hm hmF
  calc
    _ = ∫ x : ℝ, convolve (𝓕⁻ m) f x * 𝓕 (φ : ℝ → ℂ) x := by
      apply integral_congr_ae
      filter_upwards [hco] with x hx
      rw [hx]
    _ = _ := by
      rw [integral_convolve_fourier_test hK (Lp.memLp f) φ.integrable hφF, hinv]

end DropFormation.Manuscript.AppD.Lemma01ConvolutionPairing
