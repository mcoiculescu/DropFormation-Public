import DropFormation.Manuscript.AppA.Lemma05CompactCurry
import DropFormation.Manuscript.AppA.Lemma05CompactLinfty
import DropFormation.Manuscript.AppA.Lemma05TangentialCapChart

/-!
# The actual weak coefficients of the moved cap

The graph shear contributes its inverse differential and has unit
determinant. The cutoff translation contributes its inverse and positive
determinant. Restriction from the compact cap gives the essential
supremum norms used by the mixed operator.
-/

namespace DropFormation.Manuscript.AppA.Lemma05MovedCapCoefficients

open MeasureTheory TopologicalSpace ContinuousLinearMap
open Lemma05NormalShear Lemma05TangentialShift Lemma05TangentialCapChart
open Lemma05TangentJacobian Lemma05TangentCoefficients Lemma05CompactCurry Lemma05CompactLinfty
open scoped ContDiff ENNReal NNReal

noncomputable section

variable {a : Transverse → ℝ} {ζ ρ : Cartesian → ℝ} {K : Set Cartesian} [CompactSpace K]

private def graphInverse (a : Transverse → ℝ) (x : Cartesian) : Cartesian →L[ℝ] Cartesian :=
  ContinuousLinearMap.id ℝ Cartesian -
    ((fderiv ℝ a (horizontal x)).comp horizontal).smulRight (axis 2)

private theorem graphInverse_eq (ha : ContDiff ℝ ∞ a) (x : Cartesian) :
    graphInverse a x = fderiv ℝ (unshear a) (shear a x) := by
  rw [(hasFDerivAt_unshear (ha.differentiable (by simp) (horizontal (shear a x)))).fderiv]
  simp only [graphInverse, horizontal_shear]

private theorem contDiff_graphInverse (ha : ContDiff ℝ ∞ a) : ContDiff ℝ ∞ (graphInverse a) :=
  contDiff_const.sub ((((ha.fderiv_right (by simp)).comp horizontal.contDiff).clm_comp
    contDiff_const).smulRight contDiff_const)

def graphInverseOnCap (ha : ContDiff ℝ ∞ a) (hζ : ContDiff ℝ ∞ ζ) (i : Fin 3) :
    ℝ → C(K, Cartesian →L[ℝ] Cartesian) :=
  curryOnCompact (fun p : ℝ × Cartesian => graphInverse a (cutoffTranslation ζ i p.1 p.2))
    ((contDiff_graphInverse ha).comp (contDiff_cutoffTranslation_joint hζ i)).continuous

theorem contDiff_graphInverseOnCap (ha : ContDiff ℝ ∞ a) (hζ : ContDiff ℝ ∞ ζ) (i : Fin 3) :
    ContDiff ℝ ∞ (graphInverseOnCap (K := K) ha hζ i) :=
  contDiff_infty_curryOnCompact
    ((contDiff_graphInverse ha).comp (contDiff_cutoffTranslation_joint hζ i))

def shiftOnCap (ha : ContDiff ℝ ∞ a) (hζ : ContDiff ℝ ∞ ζ)
    (hρ : ContDiff ℝ ∞ ρ) (i : Fin 3) : ℝ → C(K, ℝ) :=
  curryOnCompact (fun p : ℝ × Cartesian => ρ (shear a (cutoffTranslation ζ i p.1 p.2)))
    ((hρ.comp (contDiff_shear ha)).comp (contDiff_cutoffTranslation_joint hζ i)).continuous

theorem contDiff_shiftOnCap (ha : ContDiff ℝ ∞ a) (hζ : ContDiff ℝ ∞ ζ)
    (hρ : ContDiff ℝ ∞ ρ) (i : Fin 3) : ContDiff ℝ ∞ (shiftOnCap (K := K) ha hζ hρ i) :=
  contDiff_infty_curryOnCompact
    ((hρ.comp (contDiff_shear ha)).comp (contDiff_cutoffTranslation_joint hζ i))

def movedInverse (Q : Set Cartesian) (ha : ContDiff ℝ ∞ a) (hζ : ContDiff ℝ ∞ ζ)
    (i : Fin 3) (t : ℝ) : Lp (Cartesian →L[ℝ] Cartesian) ⊤ (volume.restrict Q) :=
  continuousToLinfty Q (inverseJacobianOnCap i (cutoffRowOnCap K hζ) t *
    graphInverseOnCap (K := K) ha hζ i t)

def movedWeight (Q : Set Cartesian) (hζ : ContDiff ℝ ∞ ζ) (i : Fin 3)
    (t : ℝ) : Lp ℝ ⊤ (volume.restrict Q) :=
  cutoffDeterminantLinfty Q i (cutoffRowOnCap K hζ) t

def movedShift (Q : Set Cartesian) (ha : ContDiff ℝ ∞ a) (hζ : ContDiff ℝ ∞ ζ)
    (hρ : ContDiff ℝ ∞ ρ) (i : Fin 3) (t : ℝ) : Lp ℝ ⊤ (volume.restrict Q) :=
  continuousToLinfty Q (determinantOnCap i (cutoffRowOnCap K hζ) t *
    shiftOnCap (K := K) ha hζ hρ i t)

theorem contDiffAt_movedInverse (Q : Set Cartesian) (ha : ContDiff ℝ ∞ a)
    (hζ : ContDiff ℝ ∞ ζ) (i : Fin 3) {t : ℝ}
    (ht : t ∈ cutoffParameters i (cutoffRowOnCap K hζ)) :
    ContDiffAt ℝ ∞ (movedInverse (K := K) Q ha hζ i) t :=
  contDiffAt_composedInverseLinfty Q i (cutoffRowOnCap K hζ) ht
    (contDiff_graphInverseOnCap (K := K) ha hζ i).contDiffAt

theorem contDiff_movedWeight (Q : Set Cartesian) (hζ : ContDiff ℝ ∞ ζ) (i : Fin 3) :
    ContDiff ℝ ∞ (movedWeight (K := K) Q hζ i) :=
  contDiff_cutoffDeterminantLinfty Q i (cutoffRowOnCap K hζ)

theorem contDiff_movedShift (Q : Set Cartesian) (ha : ContDiff ℝ ∞ a)
    (hζ : ContDiff ℝ ∞ ζ) (hρ : ContDiff ℝ ∞ ρ) (i : Fin 3) :
    ContDiff ℝ ∞ (movedShift (K := K) Q ha hζ hρ i) :=
  contDiff_continuousToLinfty Q
    (contDiff_continuousMap_mul (K := K) (A := ℝ) smul_mul_assoc mul_smul_comm
      (contDiff_determinantOnCap i (cutoffRowOnCap K hζ))
      (contDiff_shiftOnCap (K := K) ha hζ hρ i))

variable {Q : Set Cartesian} {L : ℝ≥0} {t : ℝ}

theorem movedInverse_ae (hQ : Q ⊆ K) (ha : ContDiff ℝ ∞ a) (hζ : ContDiff ℝ ∞ ζ)
    (hLip : LipschitzWith L ζ) (i : Fin 3) (ht : ‖t‖₊ * L < 1)
    (hCoeff : t ∈ cutoffParameters i (cutoffRowOnCap K hζ)) :
    movedInverse (K := K) Q ha hζ i t =ᵐ[volume.restrict Q] fun x =>
      fderiv ℝ ((movedCapChart ha hLip i ht).symm : Cartesian → Cartesian)
        (movedCapChart ha hLip i ht x) := by
  filter_upwards [continuousToLinfty_ae_of_subset hQ (inverseJacobianOnCap i (cutoffRowOnCap K hζ) t *
    graphInverseOnCap (K := K) ha hζ i t)] with x hx
  obtain ⟨hxK, hx⟩ := hx
  change movedInverse (K := K) Q ha hζ i t x =
    fderiv ℝ ((movedCapChart ha hLip i ht).symm : Cartesian → Cartesian)
      (movedCapChart ha hLip i ht x)
  rw [fderiv_movedCapChart_symm_at_image ha hLip hζ i ht, movedCapChart_apply]
  refine hx.trans ?_
  change ((inverseJacobianOnCap i (cutoffRowOnCap K hζ) t ⟨x, hxK⟩).comp
    (graphInverse a (cutoffTranslation ζ i t x))) = _
  exact congrArg₂ (fun A B : Cartesian →L[ℝ] Cartesian => A.comp B)
    (inverseJacobianOnCap_apply i (cutoffRowOnCap K hζ) hCoeff ⟨x, hxK⟩)
    (graphInverse_eq ha (cutoffTranslation ζ i t x))

theorem movedWeight_ae (hQ : Q ⊆ K) (ha : ContDiff ℝ ∞ a) (hζ : ContDiff ℝ ∞ ζ)
    (hLip : LipschitzWith L ζ) (i : Fin 3) (ht : ‖t‖₊ * L < 1)
    (hCoeff : t ∈ cutoffParameters i (cutoffRowOnCap K hζ)) :
    movedWeight (K := K) Q hζ i t =ᵐ[volume.restrict Q] fun x =>
      |(fderiv ℝ (movedCapChart ha hLip i ht : Cartesian → Cartesian) x).det| := by
  filter_upwards [cutoffDeterminantLinfty_ae hQ i hζ hCoeff] with x hx
  have hD := hasFDerivAt_cutoffDifferential i t (hζ.differentiable (by simp) x)
  exact hx.trans (by rw [hD.fderiv, det_cutoffDifferential, det_fderiv_movedCapChart ha hLip hζ i ht])

theorem movedShift_ae (hQ : Q ⊆ K) (ha : ContDiff ℝ ∞ a) (hζ : ContDiff ℝ ∞ ζ)
    (hρ : ContDiff ℝ ∞ ρ) (hLip : LipschitzWith L ζ) (i : Fin 3) (ht : ‖t‖₊ * L < 1)
    (hCoeff : t ∈ cutoffParameters i (cutoffRowOnCap K hζ)) :
    movedShift (K := K) Q ha hζ hρ i t =ᵐ[volume.restrict Q] fun x =>
      |(fderiv ℝ (movedCapChart ha hLip i ht : Cartesian → Cartesian) x).det| *
        ρ (movedCapChart ha hLip i ht x) := by
  filter_upwards [continuousToLinfty_ae_of_subset hQ
    (determinantOnCap i (cutoffRowOnCap K hζ) t * shiftOnCap (K := K) ha hζ hρ i t)] with x hx
  obtain ⟨hxK, hx⟩ := hx
  have hW := determinantOnCap_eq_abs_det i (cutoffRowOnCap K hζ) hCoeff ⟨x, hxK⟩
  rw [jacobianOnCap_eq_fderiv i hζ] at hW
  have hD := hasFDerivAt_cutoffDifferential i t (hζ.differentiable (by simp) x)
  rw [hD.fderiv, det_cutoffDifferential, ← det_fderiv_movedCapChart ha hLip hζ i ht x] at hW
  change movedShift (K := K) Q ha hζ hρ i t x = _
  refine hx.trans ?_
  change determinantOnCap i (cutoffRowOnCap K hζ) t ⟨x, hxK⟩ *
    ρ (shear a (cutoffTranslation ζ i t x)) = _
  rw [hW, movedCapChart_apply]

end

end DropFormation.Manuscript.AppA.Lemma05MovedCapCoefficients
