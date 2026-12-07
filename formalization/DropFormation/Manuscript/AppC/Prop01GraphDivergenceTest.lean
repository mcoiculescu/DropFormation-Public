import DropFormation.Manuscript.AppA.Lemma01Piola
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Classical divergence and its weak tests

Classical divergence satisfies the weak identity on the reference and physical
domains. Continuous divergence data are uniquely determined by that identity.
-/

namespace DropFormation.Manuscript.AppC.Prop01GraphDivergenceTest

open Filter MeasureTheory Set
open DropFormation.Manuscript.AppA.Lemma01Piola (WeakDivergence)
open scoped ContDiff InnerProductSpace

noncomputable section

private def axis (i : Fin 3) : Cartesian := EuclideanSpace.single i 1

theorem weakDivergence_fderiv {U : Set Cartesian} (_hU : IsOpen U)
    {w : Cartesian → Cartesian} (hw : ContDiff ℝ 1 w) :
    WeakDivergence U w (fun x => divergenceOf (fderiv ℝ w x)) := by
  intro φ hφ hφK hφU
  let left (i : Fin 3) (x : Cartesian) : ℝ := w x i * fderiv ℝ φ x (axis i)
  let right (i : Fin 3) (x : Cartesian) : ℝ := (fderiv ℝ w x (axis i)) i * φ x
  have hLeft (i : Fin 3) : Integrable (left i) volume := by
    have hwC : Continuous (fun x => w x i) := (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp hw.continuous
    have hφD : Continuous (fun x => fderiv ℝ φ x (axis i)) :=
      (hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const
    exact (hwC.mul hφD).integrable_of_hasCompactSupport (hφK.fderiv_apply ℝ (axis i)).mul_left
  have hRight (i : Fin 3) : Integrable (right i) volume := by
    have hwD : Continuous (fun x => (fderiv ℝ w x (axis i)) i) :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp
        ((hw.continuous_fderiv one_ne_zero).clm_apply continuous_const)
    exact (hwD.mul hφ.continuous).integrable_of_hasCompactSupport hφK.mul_left
  have hParts (i : Fin 3) : (∫ x, left i x) = -(∫ x, right i x) := by
    let P : Cartesian →L[ℝ] ℝ := EuclideanSpace.proj i
    have hP : ContDiff ℝ 1 (fun x => w x i) := P.contDiff.comp hw
    have hCoord (x : Cartesian) : fderiv ℝ (fun y => w y i) x (axis i) = (fderiv ℝ w x (axis i)) i := by
      have h : HasFDerivAt (fun y => w y i) (P.comp (fderiv ℝ w x)) x :=
        P.hasFDerivAt.comp x (hw.differentiable_one x).hasFDerivAt
      exact congrArg (fun A : Cartesian →L[ℝ] ℝ => A (axis i)) h.fderiv
    have hProd : Integrable (fun x => w x i * φ x) volume :=
      (hP.continuous.mul hφ.continuous).integrable_of_hasCompactSupport hφK.mul_left
    have hParts := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      (μ := volume) (f := fun x => w x i) (g := φ) (v := axis i)
      (by simpa only [hCoord] using hRight i) (hLeft i) hProd
      (fun x _ => hP.differentiable_one x) (fun x _ => hφ.differentiable_one x)
    simpa only [left, right, hCoord] using hParts
  have hGradCoord (x : Cartesian) (i : Fin 3) :
      gradient φ x i = fderiv ℝ φ x (axis i) := by
    have hd : ⟪gradient φ x, axis i⟫_ℝ = fderiv ℝ φ x (axis i) := inner_gradient_left
    simpa only [axis, EuclideanSpace.inner_single_right, RCLike.conj_to_real, one_mul] using hd
  have hGrad (x : Cartesian) : ⟪w x, gradient φ x⟫_ℝ = ∑ i, left i x := by
    simp only [PiLp.inner_apply, Real.inner_apply, left, hGradCoord]
  have hDiv (x : Cartesian) : divergenceOf (fderiv ℝ w x) * φ x = ∑ i, right i x := by
    simp only [divergenceOf, right, axis, Finset.sum_mul]
  have hLeftZero (x : Cartesian) (hx : x ∉ U) : ⟪w x, gradient φ x⟫_ℝ = 0 := by
    have hd : fderiv ℝ φ x = 0 := fderiv_of_notMem_tsupport ℝ (fun ht => hx (hφU ht))
    simp only [hGrad, left, hd, zero_apply, mul_zero, Finset.sum_const_zero]
  have hRightZero (x : Cartesian) (hx : x ∉ U) : divergenceOf (fderiv ℝ w x) * φ x = 0 := by
    rw [image_eq_zero_of_notMem_tsupport (fun ht => hx (hφU ht)), mul_zero]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hLeftZero,
    setIntegral_eq_integral_of_forall_compl_eq_zero hRightZero]
  simp_rw [hGrad, hDiv]
  rw [integral_finsetSum _ (f := left) (fun i _ => hLeft i),
    integral_finsetSum _ (f := right) (fun i _ => hRight i)]
  simp only [hParts, Finset.sum_neg_distrib]

theorem weakDivergence_rhs_eqOn {U : Set Cartesian} (hU : IsOpen U)
    {w : Cartesian → Cartesian} {q₁ q₂ : Cartesian → ℝ}
    (hq₁ : ContinuousOn q₁ U) (hq₂ : ContinuousOn q₂ U)
    (hw₁ : WeakDivergence U w q₁) (hw₂ : WeakDivergence U w q₂) : EqOn q₁ q₂ U := by
  have hZero : ∀ᵐ x ∂(volume : Measure Cartesian), x ∈ U → (q₁ - q₂) x = 0 := by
    apply hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      ((hq₁.sub hq₂).locallyIntegrableOn hU.measurableSet)
    intro φ hφ hφK hφU
    have hφ₁ : ContDiff ℝ 1 φ := hφ.of_le (by simp)
    have hTest : (∫ x in U, q₁ x * φ x) = ∫ x in U, q₂ x * φ x :=
      neg_injective ((hw₁ φ hφ₁ hφK hφU).symm.trans (hw₂ φ hφ₁ hφK hφU))
    have hIntegral (q : Cartesian → ℝ) : (∫ x, φ x * q x) = ∫ x in U, q x * φ x := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero (s := U) (f := fun x => q x * φ x)
        (fun x hx => by rw [image_eq_zero_of_notMem_tsupport (fun ht => hx (hφU ht)), mul_zero])]
      exact integral_congr_ae (Eventually.of_forall fun x => mul_comm (φ x) (q x))
    have hInt (q : Cartesian → ℝ) (hq : ContinuousOn q U) : Integrable (fun x => φ x * q x) volume := by
      have hK : IsCompact (tsupport φ) := hφK
      have hOn : IntegrableOn (fun x => φ x * q x) (tsupport φ) volume :=
        (hφ.continuous.continuousOn.mul (hq.mono hφU)).integrableOn_compact hK
      have heq : (tsupport φ).indicator (fun x => φ x * q x) = fun x => φ x * q x := by
        funext x
        by_cases hx : x ∈ tsupport φ
        · rw [indicator_of_mem hx]
        · rw [indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport hx, zero_mul]
      rw [← heq]
      exact (integrable_indicator_iff hK.measurableSet).2 hOn
    change (∫ x, φ x * (q₁ x - q₂ x)) = 0
    simp_rw [mul_sub]
    rw [integral_sub (hInt q₁ hq₁) (hInt q₂ hq₂), hIntegral q₁, hIntegral q₂, hTest, sub_self]
  have hEq : q₁ =ᵐ[volume.restrict U] q₂ := by
    apply (ae_restrict_iff' hU.measurableSet).2
    filter_upwards [hZero] with x hx hmem
    exact sub_eq_zero.mp (hx hmem)
  exact Measure.eqOn_open_of_ae_eq hEq hU hq₁ hq₂

end

end DropFormation.Manuscript.AppC.Prop01GraphDivergenceTest
