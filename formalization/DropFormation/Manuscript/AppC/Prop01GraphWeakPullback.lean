import DropFormation.Manuscript.AppC.Prop01GraphChange
import DropFormation.Manuscript.AppC.Prop01GraphDivergenceTest
import DropFormation.Manuscript.AppC.Prop01GraphVectorTest

/-!
# Weak chain rule on the fixed cylinder

The Piola pushforward of a scalar test times a fixed coordinate vector
transports the integration by parts. The transported geometric factor
cancels in the ordinary velocity pullback.
-/

namespace DropFormation.Manuscript.AppC.Prop01GraphWeakPullback

open ContinuousLinearMap MeasureTheory Set
open Prop01GraphChange Prop01GraphDivergenceTest Prop01GraphVectorTest
open AppA.Lemma01Piola
open AppA.Lemma03LocalMollify (WeakDerivative)
open scoped ContDiff

noncomputable section

private theorem graphChart_contDiff_two {R : ℝ} (hR : 0 < R) {h : ℝ → ℝ} (hc : ContDiff ℝ 2 h)
    (hh : ∀ z, 0 < h z) : ContDiff ℝ 2 (graphChart hR hc.continuous hh) :=
  contDiff_radialMap (hc.div_const R)

private theorem divergence_smul_const {φ : Cartesian → ℝ} {x e : Cartesian}
    (hφ : DifferentiableAt ℝ φ x) :
    divergenceOf (fderiv ℝ (fun y => φ y • e) x) = fderiv ℝ φ x e := by
  have he : (∑ i : Fin 3, e i • EuclideanSpace.single i 1) = e := by
    simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using
      (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr e
  have hD := (hφ.hasFDerivAt.smul_const e).fderiv
  rw [hD]
  calc
    _ = ∑ i : Fin 3, e i * fderiv ℝ φ x (EuclideanSpace.single i 1) := by
      simp only [divergenceOf, smulRight_apply, PiLp.smul_apply, smul_eq_mul, mul_comm]
    _ = fderiv ℝ φ x (∑ i : Fin 3, e i • EuclideanSpace.single i 1) := by
      simp only [map_sum, map_smul, smul_eq_mul]
    _ = _ := by rw [he]

private theorem integral_graphChart_vector {R : ℝ} (hR : 0 < R) {h : ℝ → ℝ} (hc : ContDiff ℝ 1 h)
    (hh : ∀ z, 0 < h z) {U : Set Cartesian} (hU : MeasurableSet U) (g : Cartesian → Cartesian) :
    (∫ y in graphChart hR hc.continuous hh '' U, g y) =
      ∫ x in U, jacobian (graphChart hR hc.continuous hh) x • g (graphChart hR hc.continuous hh x) := by
  exact integral_image_eq_integral_abs_det_fderiv_smul volume hU
    (fun x _ => (graphChart_contDiff hR hc hh).differentiable (by norm_num) x
      |>.hasFDerivAt.hasFDerivWithinAt) (graphChart hR hc.continuous hh).injective.injOn g

/-- The weak gradient in reference coordinates is `D(Θ x) DΘ(x)`. -/
def pulledWeakDerivative {R : ℝ} (hR : 0 < R) {h : ℝ → ℝ} (hc : Continuous h)
    (hh : ∀ z, 0 < h z) (D : Cartesian → Cartesian →L[ℝ] Cartesian) (x : Cartesian) :
    Cartesian →L[ℝ] Cartesian := (D (graphChart hR hc hh x)).comp (differential R h x)

/-- Ordinary radial-graph pullback preserves the weak derivative identity on any open cut
domain on which the physical field and its derivative are square integrable. -/
theorem weakDerivative_graphPullback {R : ℝ} (hR : 0 < R) {h : ℝ → ℝ} (hc : ContDiff ℝ 2 h)
    (hh : ∀ z, 0 < h z) {Ω : Set Cartesian} (hΩ : IsOpen Ω)
    {u : Cartesian → Cartesian} {D : Cartesian → Cartesian →L[ℝ] Cartesian}
    (hWeak : WeakDerivative volume Ω u D) (hu : MemLp u 2 (volume.restrict Ω))
    (hD : MemLp D 2 (volume.restrict Ω)) :
    let F := graphChart hR hc.continuous hh
    WeakDerivative volume (F ⁻¹' Ω) (u ∘ F) (pulledWeakDerivative hR hc.continuous hh D) := by
  dsimp only
  intro e φ hφ hφc hφU
  let hC₁ : ContDiff ℝ 1 h := hc.of_le (by norm_num)
  let F := graphChart hR hc.continuous hh
  let U := F ⁻¹' Ω
  let w : Cartesian → Cartesian := fun x => φ x • e
  let W := pushVelocity F w
  let q : Cartesian → ℝ := fun y => (jacobian F (F.symm y))⁻¹ * fderiv ℝ φ (F.symm y) e
  have hU : IsOpen U := hΩ.preimage F.continuous
  have hImage : F '' U = Ω := Set.image_preimage_eq _ F.surjective
  have hF₁ : ContDiff ℝ 1 F := graphChart_contDiff hR hC₁ hh
  have hF₂ : ContDiff ℝ 2 F := graphChart_contDiff_two hR hc hh
  have hI : ContDiff ℝ 1 F.symm := graphChart_symm_contDiff hR hC₁ hh
  have hφ₁ : ContDiff ℝ 1 φ := hφ.of_le (by simp)
  have hw : ContDiff ℝ 1 w := hφ₁.smul contDiff_const
  have hwc : HasCompactSupport w := hφc.smul_right
  have hwU : tsupport w ⊆ U := by
    change tsupport ((fun t : ℝ => t • e) ∘ φ) ⊆ U
    exact (tsupport_comp_subset (g := fun t : ℝ => t • e) (zero_smul ℝ e) φ).trans hφU
  have hJac (x : Cartesian) : 0 < jacobian F x := jacobian_pos F hF₁ hI x
  have hJacC : Continuous (jacobian F) := (contDiff_jacobian F hF₂ hI).continuous
  have hφC : Continuous (fun x => fderiv ℝ φ x e) :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hq : Continuous q :=
    ((hJacC.comp F.symm.continuous).inv₀ fun y => (hJac (F.symm y)).ne').mul
      (hφC.comp F.symm.continuous)
  have hqF (x : Cartesian) : q (F x) = (jacobian F x)⁻¹ * fderiv ℝ φ x e := by
    simp only [q, F.symm_apply_apply]
  have hW : ContDiff ℝ 1 W := contDiff_pushVelocity F hF₂ hI hw
  have hWc : HasCompactSupport W := hasCompactSupport_pushVelocity F hwc
  have hWΩ : tsupport W ⊆ Ω := by
    rw [← hImage]
    exact (tsupport_pushVelocity_subset F w).trans (image_mono hwU)
  have hDen : (fun x => divergenceOf (fderiv ℝ w x)) = pullDensity F q := by
    funext x
    change divergenceOf (fderiv ℝ (fun y => φ y • e) x) = pullDensity F q x
    rw [divergence_smul_const (hφ.differentiable (by simp) x), pullDensity, hqF, ← mul_assoc,
      mul_inv_cancel₀ (hJac x).ne', one_mul]
  have hWeakW : WeakDivergence Ω W q := by
    rw [← hImage]
    apply weakDivergence_pushVelocity F hF₁ hI hU.measurableSet
    rw [← hDen]
    exact weakDivergence_fderiv hU hw
  have hWdiv : EqOn (fun y => divergenceOf (fderiv ℝ W y)) q Ω := by
    have hC : Continuous (fun y => divergenceOf (fderiv ℝ W y)) := by
      unfold divergenceOf
      exact continuous_finsetSum _ fun i _ => (EuclideanSpace.proj i).continuous.comp
        ((hW.continuous_fderiv (by norm_num)).clm_apply continuous_const)
    exact weakDivergence_rhs_eqOn hΩ hC.continuousOn hq.continuousOn
      (weakDivergence_fderiv hΩ hW) hWeakW
  have hWF (x : Cartesian) : W (F x) = (jacobian F x)⁻¹ • (φ x • differential R h x e) := by
    change pushVelocity F w (F x) = _
    rw [pushVelocity_apply_image]
    change (jacobian F x)⁻¹ • fderiv ℝ (graphChart hR hc.continuous hh) x (φ x • e) = _
    rw [(hasFDerivAt_graphChart hR hc.continuous hh
      (hC₁.differentiable_one (x 2))).fderiv, map_smul]
  change (∫ x in U, fderiv ℝ φ x e • u (F x)) =
    -(∫ x in U, φ x • D (F x) (differential R h x e))
  calc
    _ = ∫ y in Ω, q y • u y := by
      rw [← hImage, integral_graphChart_vector hR hC₁ hh hU.measurableSet]
      apply setIntegral_congr_fun hU.measurableSet
      intro x _
      change fderiv ℝ φ x e • u (F x) = jacobian F x • (q (F x) • u (F x))
      rw [hqF, smul_smul, ← mul_assoc, mul_inv_cancel₀ (hJac x).ne', one_mul]
    _ = ∫ y in Ω, divergenceOf (fderiv ℝ W y) • u y := by
      apply setIntegral_congr_fun hΩ.measurableSet
      intro y hy
      change q y • u y = divergenceOf (fderiv ℝ W y) • u y
      exact congrArg (fun s : ℝ => s • u y) (hWdiv hy).symm
    _ = -(∫ y in Ω, D y (W y)) := weakDerivative_vectorTest_c1 hΩ hWeak hu hD hW hWc hWΩ
    _ = _ := by
      rw [← hImage, integral_graphChart_vector hR hC₁ hh hU.measurableSet]
      congr 1
      apply setIntegral_congr_fun hU.measurableSet
      intro x _
      change jacobian F x • D (F x) (W (F x)) = φ x • D (F x) (differential R h x e)
      rw [hWF, map_smul, map_smul, smul_smul, mul_inv_cancel₀ (hJac x).ne', one_smul]

end

end DropFormation.Manuscript.AppC.Prop01GraphWeakPullback
