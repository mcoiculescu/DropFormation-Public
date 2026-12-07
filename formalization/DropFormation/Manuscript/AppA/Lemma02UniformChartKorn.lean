import DropFormation.Manuscript.AppA.Lemma02ChartKorn
import DropFormation.Manuscript.AppA.Lemma02JacobianBounds

/-!
# Uniform first Korn bound on chart images

A fixed normalized test on the reference cap is transported by the inverse
Jacobian. The common chart derivative bounds control its norms and the
image volume. A common bound for the zero-trace divergence lifts then gives
one first Korn constant for the family.
-/

open MeasureTheory Set

namespace DropFormation.Manuscript.AppA.Lemma02UniformChartKorn

open Lemma01Piola Lemma02ChartKorn Lemma02JacobianBounds Lemma02TestDensity
  Lemma02WeakKorn Lemma02ZeroTrace Lemma03LocalMollify

set_option maxHeartbeats 2000000 in
/-- The first Korn estimate is uniform on images of a fixed bounded cap when the forward and
inverse charts have common first- and second-derivative bounds and the zero-trace divergence
lifts have a common norm bound. -/
theorem exists_uniform_weak_korn_chart {U : Set Cartesian} [IsFiniteMeasure (volume.restrict U)]
    (hU : IsOpen U) (hUbound : Bornology.IsBounded U) (hUne : U.Nonempty)
    {B R : ℝ} (hB : 0 ≤ B) (hR : 0 ≤ R) :
    ∃ C > 0,
      ∀ (F : Cartesian ≃ₜ Cartesian) [IsFiniteMeasure (volume.restrict (F '' U))],
        ContDiff ℝ 2 F → ContDiff ℝ 2 F.symm →
        (∀ x ∈ U, ‖fderiv ℝ F x‖ ≤ R ∧ ‖fderiv ℝ (fderiv ℝ F) x‖ ≤ R) →
        (∀ y ∈ F '' U, ‖fderiv ℝ F.symm y‖ ≤ R ∧ ‖fderiv ℝ (fderiv ℝ F.symm) y‖ ≤ R) →
        HasZeroTraceDivergenceLift (F '' U) B →
        ∀ {v : Cartesian → Cartesian} {A : Cartesian → Cartesian →L[ℝ] Cartesian},
          WeakDerivative volume (F '' U) v A →
          ∀ (hv : MemLp v 2 (volume.restrict (F '' U))) (hA : MemLp A 2 (volume.restrict (F '' U))),
          ‖hv.toLp v‖ + ‖hA.toLp A‖ ≤ C * (‖strainLp (F '' U) (hA.toLp A)‖ + ‖hv.toLp v‖) := by
  obtain ⟨ψ, hψ, hψc, hψU, hNorm⟩ := exists_normalized_smooth_test hU hUne
  have hψ₁ : ContDiff ℝ 1 ψ := hψ.of_le (by simp)
  let ψSize := fun x : Cartesian => ‖ψ x‖ + ‖fderiv ℝ ψ x‖
  have hψSize : Continuous ψSize :=
    hψ₁.continuous.norm.add (hψ₁.continuous_fderiv one_ne_zero).norm
  obtain ⟨x₀, _, hMax⟩ := hUbound.isCompact_closure.exists_isMaxOn
    (hUne.mono subset_closure) hψSize.continuousOn
  let M := 1 + ψSize x₀
  have hSize : 0 ≤ ψSize x₀ := add_nonneg (norm_nonneg _) (norm_nonneg _)
  have hM : 0 ≤ M := add_nonneg zero_le_one hSize
  have hψValue (x : Cartesian) (hx : x ∈ U) : ‖ψ x‖ ≤ M := by
    have h := hMax (subset_closure hx)
    change ‖ψ x‖ + ‖fderiv ℝ ψ x‖ ≤ ψSize x₀ at h
    dsimp only [M]
    linarith only [h, norm_nonneg (fderiv ℝ ψ x)]
  have hψGrad (x : Cartesian) (hx : x ∈ U) : ‖fderiv ℝ ψ x‖ ≤ M := by
    have h := hMax (subset_closure hx)
    change ‖ψ x‖ + ‖fderiv ℝ ψ x‖ ≤ ψSize x₀ at h
    dsimp only [M]
    linarith only [h, norm_nonneg (ψ x)]
  obtain ⟨J, hJ, hJbounds⟩ := exists_uniform_jacobian_bounds R hR
  let V := J * (volume : Measure Cartesian).real U
  have hV : 0 ≤ V := mul_nonneg hJ.le measureReal_nonneg
  have hVal : 0 ≤ J * M := mul_nonneg hJ.le hM
  have hDer : 0 ≤ J * (M * R) + M * (J * R) :=
    add_nonneg (mul_nonneg hJ.le (mul_nonneg hM hR)) (mul_nonneg hM (mul_nonneg hJ.le hR))
  let C := (1 + 81 * B * (1 + (J * M) * V) + 9 * ((J * (M * R) + M * (J * R)) * V))
  have hFirst : 0 ≤ 81 * B * (1 + (J * M) * V) :=
    mul_nonneg (mul_nonneg (by norm_num) hB) (add_nonneg zero_le_one (mul_nonneg hVal hV))
  have hLast : 0 ≤ 9 * ((J * (M * R) + M * (J * R)) * V) :=
    mul_nonneg (by norm_num) (mul_nonneg hDer hV)
  have hC : 0 < C := by dsimp only [C]; linarith only [hFirst, hLast]
  refine ⟨C, hC, ?_⟩
  intro F hFinite hF hI hForward hInverse hLift v A hWeak hv hA
  have hF₁ : ContDiff ℝ 1 F := hF.of_le (by norm_num)
  have hI₁ : ContDiff ℝ 1 F.symm := hI.of_le (by norm_num)
  have hJac := contDiff_jacobian F.symm hI (show ContDiff ℝ 1 F.symm.symm from hF₁)
  have hForwardJ (x : Cartesian) (hx : x ∈ U) : ‖jacobian F x‖ ≤ J :=
    (hJbounds F hF hI₁ x (hForward x hx).1 (hForward x hx).2).1
  have hInverseJ (y : Cartesian) (hy : y ∈ F '' U) :
      ‖jacobian F.symm y‖ ≤ J ∧ ‖fderiv ℝ (jacobian F.symm) y‖ ≤ J * R :=
    hJbounds F.symm hI (show ContDiff ℝ 1 F.symm.symm from hF₁) y (hInverse y hy).1 (hInverse y hy).2
  have hVolume : (volume : Measure Cartesian).real (F '' U) ≤ V :=
    image_volume_le_of_jacobian_bound F hF₁ hU.measurableSet hForwardJ
  have hTest := pushTestDensity_uniform_bounds F hI₁ hJac hψ₁ hJ.le hM hM hψValue hψGrad
    (fun y hy => (hInverseJ y hy).1) (fun y hy => (hInverseJ y hy).2) (fun y hy => (hInverse y hy).1)
  exact weak_korn_of_transported_test F hI₁ hJac hU hB hVal hDer hV hLift hψ₁ hψc hψU hNorm
    hVolume (fun y hy => (hTest y hy).1) (fun y hy => (hTest y hy).2) hWeak hv hA

end DropFormation.Manuscript.AppA.Lemma02UniformChartKorn
