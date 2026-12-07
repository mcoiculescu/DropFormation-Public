import DropFormation.Manuscript.AppC.Lemma04DyadicMultiplier
import DropFormation.Manuscript.S07.Lemma03LineDyadicHolder

/-!
# Bounded Hölder inputs to the line multiplier

The complex L∞ representative of a real Hölder profile has exactly the
same line high block as the normalized Taylor-cancellation convolution.
-/

set_option autoImplicit false

namespace DropFormation.Manuscript.AppC.Lemma04HolderInput

open MeasureTheory Filter
open scoped FourierTransform ENNReal
open DropFormation.Manuscript.AppC.Lemma04DyadicMultiplier
open DropFormation.Manuscript.AppD.Lemma01Convolution
open DropFormation.Manuscript.S07.Lemma03DyadicHolder
open DropFormation.Manuscript.S07.Lemma03LineDyadicHolder

noncomputable section

private theorem realProfile_memLp {f : ℝ → ℝ} {H : ℝ} (hf : Continuous f)
    (hbound : ∀ x : ℝ, |f x| ≤ H) :
    MemLp (fun x : ℝ => (f x : ℂ)) ∞ volume := by
  refine ⟨(Complex.continuous_ofReal.comp hf).aestronglyMeasurable, ?_⟩
  rw [eLpNorm_exponent_top]
  refine (eLpNormEssSup_le_of_ae_bound (C := H)
    (Eventually.of_forall ?_)).trans_lt ENNReal.ofReal_lt_top
  intro x
  simpa only [Complex.norm_real, Real.norm_eq_abs] using hbound x

/-- The L∞ class of the complex-valued lift of a bounded continuous real profile. -/
def realProfileLInf {f : ℝ → ℝ} {H : ℝ} (hf : Continuous f)
    (hbound : ∀ x : ℝ, |f x| ≤ H) : LInf :=
  (realProfile_memLp hf hbound).toLp (fun x : ℝ => (f x : ℂ))

theorem realProfileLInf_ae {f : ℝ → ℝ} {H : ℝ} (hf : Continuous f)
    (hbound : ∀ x : ℝ, |f x| ≤ H) :
    ⇑(realProfileLInf hf hbound) =ᵐ[volume] fun x : ℝ => (f x : ℂ) :=
  (realProfile_memLp hf hbound).coeFn_toLp

theorem norm_LInf_le_of_ae {g : LInf} {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ᵐ x ∂volume, ‖g x‖ ≤ M) : ‖g‖ ≤ M := by
  rw [Lp.norm_def]
  apply le_trans _ (le_of_eq (ENNReal.toReal_ofReal hM))
  apply (ENNReal.toReal_le_toReal (Lp.memLp g).eLpNorm_ne_top ENNReal.ofReal_ne_top).mpr
  rw [eLpNorm_exponent_top]
  exact eLpNormEssSup_le_of_ae_bound h

theorem norm_realProfileLInf_le {f : ℝ → ℝ} {H : ℝ} (hf : Continuous f)
    (hH : 0 ≤ H) (hbound : ∀ x : ℝ, |f x| ≤ H) :
    ‖realProfileLInf hf hbound‖ ≤ H := by
  apply norm_LInf_le_of_ae hH
  filter_upwards [realProfileLInf_ae hf hbound] with x hx
  simpa only [hx, Complex.norm_real, Real.norm_eq_abs] using hbound x

private theorem schwartzInverse_integrable (q : SchwartzMap ℝ ℂ) :
    Integrable (𝓕⁻ (q : ℝ → ℂ)) volume := by
  rw [← SchwartzMap.fourierInv_coe]
  exact (𝓕⁻ q).integrable

/-- The physical high-block L∞ class is represented by the line
Taylor-cancellation formula at any positive scale. -/
theorem realProfileHighBlock_ae {f : ℝ → ℝ} {N H : ℝ} (hN : 0 < N) (hf : Continuous f)
    (hbound : ∀ x : ℝ, |f x| ≤ H) :
    let b := lineHighCutoff N hN
    ⇑(convolveLInf (𝓕⁻ (b : ℝ → ℂ)) (schwartzInverse_integrable b) (realProfileLInf hf hbound))
      =ᵐ[volume] lineHighBlock N f := by
  let b := lineHighCutoff N hN
  let K := 𝓕⁻ (b : ℝ → ℂ)
  let g := realProfileLInf hf hbound
  have hK : Integrable K := schwartzInverse_integrable b
  have hfreq : (b : ℝ → ℂ) = fun ξ : ℝ => highSymbol (ξ / N) := rfl
  have hw := coeFn_convolveToLp K hK g
  have heq : convolve K g = convolve K (fun x : ℝ => (f x : ℂ)) :=
    convolution_congr (ContinuousLinearMap.mul ℂ ℂ) EventuallyEq.rfl (realProfileLInf_ae hf hbound)
  rw [heq] at hw
  filter_upwards [hw] with x hx
  change convolveToLp K hK g x = lineHighBlock N f x
  rw [hx, lineHighBlock_eq_inverseFourier_convolution hN f x]
  change (∫ y : ℝ, K y * (f (x - y) : ℂ)) =
    ∫ y : ℝ, 𝓕⁻ (fun ξ : ℝ => highSymbol (ξ / N)) y * (f (x - y) : ℂ)
  rw [show K = 𝓕⁻ (fun ξ : ℝ => highSymbol (ξ / N)) from congrArg (𝓕⁻ ·) hfreq]

/-- The exact source Hölder block bound in the L∞ convolution class. -/
theorem norm_realProfileHighBlock_le {f : ℝ → ℝ} {N α H : ℝ} {k : ℕ}
    (hN : 0 < N) (hα : 0 ≤ α) (hH : 0 ≤ H) (hf : ContDiff ℝ k f)
    (hbounded : ∀ x : ℝ, |f x| ≤ H)
    (hholder : ∀ x y : ℝ, |iteratedDeriv k f x - iteratedDeriv k f y| ≤ H * |x - y| ^ α) :
    let b := lineHighCutoff N hN
    ‖convolveLInf (𝓕⁻ (b : ℝ → ℂ)) (schwartzInverse_integrable b)
      (realProfileLInf hf.continuous hbounded)‖ ≤
      N ^ (-((k : ℝ) + α)) * highKernelMoment ((k : ℝ) + α) * H := by
  apply norm_LInf_le_of_ae (mul_nonneg
    (mul_nonneg (Real.rpow_nonneg hN.le _) (highKernelMoment_nonneg _)) hH)
  filter_upwards [realProfileHighBlock_ae hN hf.continuous hbounded] with x hx
  simpa only [hx] using norm_lineHighBlock_le_holder hN hα hH hf hbounded hholder x

/-- The low-frequency block uses only the boundedness of the source and the
integral norm of the fixed low kernel. -/
theorem norm_realProfileLowBlock_le {f : ℝ → ℝ} {H : ℝ} (hf : Continuous f)
    (hH : 0 ≤ H) (hbound : ∀ x : ℝ, |f x| ≤ H) :
    let b := lineLowCutoff
    ‖convolveLInf (𝓕⁻ (b : ℝ → ℂ)) (schwartzInverse_integrable b) (realProfileLInf hf hbound)‖ ≤
      (∫ x : ℝ, ‖𝓕⁻ (b : ℝ → ℂ) x‖) * H := by
  let b := lineLowCutoff
  let K := 𝓕⁻ (b : ℝ → ℂ)
  let g := realProfileLInf hf hbound
  have hK : Integrable K := schwartzInverse_integrable b
  change ‖convolveLInf K hK g‖ ≤ (∫ x : ℝ, ‖K x‖) * H
  calc
    _ ≤ ‖convolveLInf K hK‖ * ‖g‖ := (convolveLInf K hK).le_opNorm g
    _ ≤ _ := mul_le_mul (norm_convolveLInf_le K hK) (norm_realProfileLInf_le hf hH hbound)
      (norm_nonneg _) (integral_nonneg fun _ => norm_nonneg _)

end

end DropFormation.Manuscript.AppC.Lemma04HolderInput
