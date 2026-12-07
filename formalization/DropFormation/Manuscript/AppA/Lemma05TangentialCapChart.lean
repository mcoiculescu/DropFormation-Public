import DropFormation.Manuscript.AppA.Lemma05NormalWeakShear
import DropFormation.Manuscript.AppA.Lemma05TangentialShift
import DropFormation.Manuscript.AppA.Lemma05TangentJacobian
import Mathlib.Topology.Algebra.Module.Determinant

/-!
# The moving graph chart of the fixed cap

The cutoff translation preserves the flat cap and is followed by the
graph shear. The shear has unit determinant. The pullback therefore
uses the cutoff determinant and the product of the two inverses.
-/

namespace DropFormation.Manuscript.AppA.Lemma05TangentialCapChart

open Set ContinuousLinearMap
open Lemma05NormalShear Lemma05TangentialShift Lemma05TangentJacobian
open scoped ContDiff NNReal

noncomputable section

variable {a : Transverse → ℝ} {ζ : Cartesian → ℝ} {K : ℝ≥0} {t : ℝ}

def movedCapChart (ha : ContDiff ℝ ∞ a) (hζ : LipschitzWith K ζ)
    (i : Fin 3) (ht : ‖t‖₊ * K < 1) : Cartesian ≃ₜ Cartesian :=
  (cutoffTranslationHomeomorph hζ i ht).trans (shearHomeomorph ha)

@[simp] theorem movedCapChart_apply (ha : ContDiff ℝ ∞ a) (hζ : LipschitzWith K ζ)
    (i : Fin 3) (ht : ‖t‖₊ * K < 1) (x : Cartesian) :
    movedCapChart ha hζ i ht x = shear a (cutoffTranslation ζ i t x) := by
  change shear a (cutoffTranslationHomeomorph hζ i ht x) = _
  rw [cutoffTranslationHomeomorph_apply]

theorem contDiff_movedCapChart (ha : ContDiff ℝ ∞ a) (hζ : LipschitzWith K ζ)
    (hSmooth : ContDiff ℝ ∞ ζ) (i : Fin 3) (ht : ‖t‖₊ * K < 1) :
    ContDiff ℝ ∞ (movedCapChart ha hζ i ht : Cartesian → Cartesian) := by
  rw [show (movedCapChart ha hζ i ht : Cartesian → Cartesian) =
    shear a ∘ cutoffTranslation ζ i t from funext (movedCapChart_apply ha hζ i ht)]
  exact (contDiff_shear ha).comp (contDiff_cutoffTranslation hSmooth i t)

theorem contDiff_movedCapChart_symm (ha : ContDiff ℝ ∞ a) (hζ : LipschitzWith K ζ)
    (hSmooth : ContDiff ℝ ∞ ζ) (i : Fin 3) (ht : ‖t‖₊ * K < 1) :
    ContDiff ℝ ∞ ((movedCapChart ha hζ i ht).symm : Cartesian → Cartesian) :=
  (contDiff_cutoffTranslationHomeomorph_symm hζ hSmooth (by simp) i ht).comp (contDiff_unshear ha)

theorem movedCapChart_image (ha : ContDiff ℝ ∞ a) (hζ : LipschitzWith K ζ)
    {i : Fin 3} (hi : i ≠ 2) (ht : ‖t‖₊ * K < 1) {Q : Set Cartesian}
    (hQ : ∀ x ∈ Q, 0 < x 2) (hOutside : ∀ x, 0 < x 2 → x ∉ Q → ζ x = 0) :
    movedCapChart ha hζ i ht '' Q = shear a '' Q := by
  let T := cutoffTranslationHomeomorph hζ i ht
  have hPre : T ⁻¹' Q = Q := cutoffTranslation_preimage_boundaryCap hζ hi ht hQ hOutside
  have hImage : T '' Q = Q := by
    calc
      T '' Q = T '' (T ⁻¹' Q) := congrArg (fun s => T '' s) hPre.symm
      _ = Q := image_preimage_eq Q T.surjective
  change (shear a ∘ T) '' Q = shear a '' Q
  exact (image_image (shear a) T Q).symm.trans (congrArg (fun s => shear a '' s) hImage)

theorem det_fderiv_shear (ha : ContDiff ℝ ∞ a) (x : Cartesian) :
    (fderiv ℝ (shear a) x).det = 1 := by
  let ℓ := (fderiv ℝ a (horizontal x)).comp horizontal
  have hA := (ha.differentiable (by simp) (horizontal x)).hasFDerivAt
  have hD : HasFDerivAt (shear a) (cutoffDifferential 2 1 ℓ) x := by
    unfold cutoffDifferential
    rw [one_smul]
    exact (hasFDerivAt_id x).add ((hA.comp x horizontal.hasFDerivAt).smul_const (axis 2))
  rw [hD.fderiv, det_cutoffDifferential]
  simp [cutoffDetFactor, ℓ]

theorem det_fderiv_movedCapChart (ha : ContDiff ℝ ∞ a)
    (hζ : LipschitzWith K ζ) (hSmooth : ContDiff ℝ ∞ ζ)
    (i : Fin 3) (ht : ‖t‖₊ * K < 1) (x : Cartesian) :
    (fderiv ℝ (movedCapChart ha hζ i ht : Cartesian → Cartesian) x).det =
      cutoffDetFactor i t (fderiv ℝ ζ x) := by
  have hIn : HasFDerivAt (cutoffTranslation ζ i t) (cutoffDifferential i t (fderiv ℝ ζ x)) x :=
    hasFDerivAt_cutoffDifferential i t (hSmooth.differentiable (by simp) x)
  rw [show (movedCapChart ha hζ i ht : Cartesian → Cartesian) =
    shear a ∘ cutoffTranslation ζ i t from funext (movedCapChart_apply ha hζ i ht)]
  rw [fderiv_comp x (differentiableAt_shear (ha.differentiable (by simp) _)) hIn.differentiableAt,
    hIn.fderiv]
  change LinearMap.det ((fderiv ℝ (shear a) (cutoffTranslation ζ i t x)).toLinearMap.comp
    (cutoffDifferential i t (fderiv ℝ ζ x)).toLinearMap) = _
  rw [LinearMap.det_comp]
  change (fderiv ℝ (shear a) (cutoffTranslation ζ i t x)).det *
    (cutoffDifferential i t (fderiv ℝ ζ x)).det = _
  rw [det_fderiv_shear ha, one_mul, det_cutoffDifferential]

theorem cutoffDetFactor_pos_of_lipschitz (hζ : LipschitzWith K ζ) (i : Fin 3)
    (ht : ‖t‖₊ * K < 1) (x : Cartesian) : 0 < cutoffDetFactor i t (fderiv ℝ ζ x) := by
  let ℓ := fderiv ℝ ζ x
  have hAxis : ‖axis i‖ = 1 := by
    change ‖(PiLp.single 2 i (1 : ℝ) : Cartesian)‖ = 1
    rw [PiLp.norm_single, norm_one]
  have hL : ‖ℓ (axis i)‖ ≤ (K : ℝ) := by
    calc
      ‖ℓ (axis i)‖ ≤ ‖ℓ‖ * ‖axis i‖ := ℓ.le_opNorm (axis i)
      _ = ‖ℓ‖ := by rw [hAxis, mul_one]
      _ ≤ _ := norm_fderiv_le_of_lipschitz ℝ hζ
  have ht' : ‖t‖ * (K : ℝ) < 1 := by exact_mod_cast ht
  have hSmall : |t * ℓ (axis i)| < 1 := by
    rw [← Real.norm_eq_abs, norm_mul]
    exact (mul_le_mul_of_nonneg_left hL (norm_nonneg t)).trans_lt ht'
  exact cutoffDetFactor_pos i t ℓ hSmall

theorem fderiv_cutoffTranslation_symm (hζ : LipschitzWith K ζ) (hSmooth : ContDiff ℝ ∞ ζ)
    (i : Fin 3) (ht : ‖t‖₊ * K < 1) (x : Cartesian) :
    fderiv ℝ ((cutoffTranslationHomeomorph hζ i ht).symm : Cartesian → Cartesian)
        (cutoffTranslation ζ i t x) = cutoffInverseDifferential i t (fderiv ℝ ζ x) := by
  let T := cutoffTranslationHomeomorph hζ i ht
  let ℓ := fderiv ℝ ζ x
  have hDet := (cutoffDetFactor_pos_of_lipschitz hζ i ht x).ne'
  have hF := hasFDerivAt_cutoffDifferential i t (hSmooth.differentiable (by simp) x)
  have hG : DifferentiableAt ℝ (T.symm : Cartesian → Cartesian) (T x) :=
    (contDiff_cutoffTranslationHomeomorph_symm hζ hSmooth (by simp) i ht).differentiable (by simp) (T x)
  have hComp := (hG.hasFDerivAt.comp x hF).fderiv.symm
  have hId : (T.symm : Cartesian → Cartesian) ∘ (T : Cartesian → Cartesian) = id := by
    funext v
    exact T.symm_apply_apply v
  rw [hId, fderiv_id] at hComp
  change (fderiv ℝ (T.symm : Cartesian → Cartesian) (T x)).comp (cutoffDifferential i t ℓ) =
    ContinuousLinearMap.id ℝ Cartesian at hComp
  calc
    _ = (fderiv ℝ (T.symm : Cartesian → Cartesian) (T x)).comp (ContinuousLinearMap.id ℝ Cartesian) :=
      (comp_id _).symm
    _ = (fderiv ℝ (T.symm : Cartesian → Cartesian) (T x)).comp
        ((cutoffDifferential i t ℓ).comp (cutoffInverseDifferential i t ℓ)) := by
      rw [cutoffDifferential_comp_inverse i t ℓ hDet]
    _ = _ := by rw [← comp_assoc, hComp, id_comp]

theorem fderiv_movedCapChart_symm_at_image (ha : ContDiff ℝ ∞ a)
    (hζ : LipschitzWith K ζ) (hSmooth : ContDiff ℝ ∞ ζ)
    (i : Fin 3) (ht : ‖t‖₊ * K < 1) (x : Cartesian) :
    fderiv ℝ ((movedCapChart ha hζ i ht).symm : Cartesian → Cartesian)
        (movedCapChart ha hζ i ht x) =
      (cutoffInverseDifferential i t (fderiv ℝ ζ x)).comp
        (fderiv ℝ (unshear a) (movedCapChart ha hζ i ht x)) := by
  let T := cutoffTranslationHomeomorph hζ i ht
  let y := shear a (cutoffTranslation ζ i t x)
  change fderiv ℝ ((T.symm : Cartesian → Cartesian) ∘ unshear a) y =
    (cutoffInverseDifferential i t (fderiv ℝ ζ x)).comp (fderiv ℝ (unshear a) y)
  have hTy := (contDiff_cutoffTranslationHomeomorph_symm hζ hSmooth (by simp) i ht).differentiable
    (by simp) (unshear a y)
  rw [fderiv_comp y hTy ((contDiff_unshear ha).differentiable (by simp) y),
    show unshear a y = cutoffTranslation ζ i t x from unshear_shear a _,
    fderiv_cutoffTranslation_symm hζ hSmooth i ht]

end

end DropFormation.Manuscript.AppA.Lemma05TangentialCapChart
