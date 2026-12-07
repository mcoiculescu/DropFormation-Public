import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Fourier.AddCircle

/-!
# Periodic convolution in Lemma 7.3

Convolution on the periodic axial variable uses probability Haar measure.
We record its Fourier multiplier identity and its L¹-to-uniform bound.
-/

open MeasureTheory

namespace DropFormation.Manuscript.S07.Lemma03Convolution

variable {L : ℝ} [Fact (0 < L)]

/-- Convolution with the probability Haar measure on the axial circle. -/
noncomputable def haarConvolution (K f : AddCircle L → ℂ) (x : AddCircle L) : ℂ :=
  ∫ y, K y * f (x - y) ∂AddCircle.haarAddCircle

theorem continuous_haarConvolution {K f : AddCircle L → ℂ}
    (hK : Integrable K AddCircle.haarAddCircle) (hf : Continuous f) :
    Continuous (haarConvolution K f) := by
  change Continuous (convolution K f (ContinuousLinearMap.mul ℂ ℂ) AddCircle.haarAddCircle)
  exact (HasCompactSupport.of_compactSpace f).continuous_convolution_right _ hK.locallyIntegrable hf

theorem norm_haarConvolution_le {K f : AddCircle L → ℂ} {M : ℝ}
    (hK : Integrable K AddCircle.haarAddCircle) (hf : ∀ x, ‖f x‖ ≤ M) (x : AddCircle L) :
    ‖haarConvolution K f x‖ ≤ M * ∫ y, ‖K y‖ ∂AddCircle.haarAddCircle := by
  unfold haarConvolution
  rw [← integral_const_mul]
  refine norm_integral_le_of_norm_le (hK.norm.const_mul M) (Filter.Eventually.of_forall ?_)
  intro y
  rw [norm_mul, mul_comm M]
  exact mul_le_mul_of_nonneg_left (hf (x - y)) (norm_nonneg _)

/-- Young's inequality for a periodic kernel in the uniform norm. -/
theorem norm_haarConvolution_continuousMap_le {K : AddCircle L → ℂ}
    (hK : Integrable K AddCircle.haarAddCircle) (f : C(AddCircle L, ℂ)) :
    ‖(⟨haarConvolution K f, continuous_haarConvolution hK f.continuous⟩ : C(AddCircle L, ℂ))‖ ≤
      ‖f‖ * ∫ y, ‖K y‖ ∂AddCircle.haarAddCircle := by
  exact (ContinuousMap.norm_le_of_nonempty _).mpr (norm_haarConvolution_le hK f.norm_coe_le_norm)

omit [Fact (0 < L)] in
private theorem fourier_apply_add (k : ℤ) (x y : AddCircle L) :
    fourier k (x + y) = fourier k x * fourier k y := by
  simp only [fourier_apply, zsmul_add, AddCircle.toCircle_add, Circle.coe_mul]

theorem fourierCoeff_haarConvolution {K f : AddCircle L → ℂ}
    (hK : Continuous K) (hf : Continuous f) (k : ℤ) :
    fourierCoeff (haarConvolution K f) k = fourierCoeff K k * fourierCoeff f k := by
  let μ : Measure (AddCircle L) := AddCircle.haarAddCircle
  let e : AddCircle L → ℂ := fourier (-k)
  let F (x y : AddCircle L) : ℂ := e x * (K y * f (x - y))
  have he : Continuous e := (fourier (-k)).continuous
  have hF : Continuous (Function.uncurry F) :=
    (he.comp continuous_fst).mul ((hK.comp continuous_snd).mul
      (hf.comp (continuous_fst.sub continuous_snd)))
  have hprod : Integrable (Function.uncurry F) (μ.prod μ) :=
    hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  change (∫ x, e x * (∫ y, K y * f (x - y) ∂μ) ∂μ) =
    (∫ y, e y * K y ∂μ) * (∫ x, e x * f x ∂μ)
  calc
    _ = ∫ x, ∫ y, F x y ∂μ ∂μ := by
      simp only [F, integral_const_mul]
    _ = ∫ y, ∫ x, F x y ∂μ ∂μ := integral_integral_swap hprod
    _ = ∫ y, (e y * K y) * (∫ x, e x * f x ∂μ) ∂μ := by
      refine integral_congr_ae (Filter.Eventually.of_forall ?_)
      intro y
      let g : AddCircle L → ℂ := fun x => e (x + y) * (K y * f x)
      calc
        _ = ∫ x, g (x - y) ∂μ := by simp only [F, g, sub_add_cancel]
        _ = ∫ x, g x ∂μ := integral_sub_right_eq_self (μ := μ) g y
        _ = _ := by
          change (∫ x, g x ∂μ) = (e y * K y) * ∫ x, e x * f x ∂μ
          rw [← integral_const_mul]
          refine integral_congr_ae (Filter.Eventually.of_forall ?_)
          intro x
          simp only [g, e, fourier_apply_add]
          ring
    _ = _ := integral_mul_const _ _

/-- A continuous periodic function is determined by its Fourier coefficients. -/
theorem eq_of_fourierCoeff_eq {f g : AddCircle L → ℂ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ k, fourierCoeff f k = fourierCoeff g k) : f = g := by
  let F : C(AddCircle L, ℂ) := ⟨f, hf⟩
  let G : C(AddCircle L, ℂ) := ⟨g, hg⟩
  suffices hFG : F = G by exact congrArg DFunLike.coe hFG
  apply (ContinuousMap.toLp_inj (𝕜 := ℂ) (p := 2) AddCircle.haarAddCircle).mp
  have hF := hasSum_fourier_series_L2 (ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ F)
  have hG := hasSum_fourier_series_L2 (ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ G)
  simp_rw [fourierCoeff_toLp] at hF hG
  have h' (k : ℤ) : fourierCoeff F k = fourierCoeff G k := h k
  simp_rw [h'] at hF
  exact hF.unique hG

end DropFormation.Manuscript.S07.Lemma03Convolution
